//! The [`Tile`] type: the materialized data exchanged between operators, plus
//! [`validate_tile`] for dev-build structural checks.

mod memo;

use smol_str::SmolStr;
use std::collections::{HashMap, HashSet};

use bit_set::BitSet;
use std::borrow::Cow;

use super::curry_level::CurryLevel;
use super::guard::domain_prefix;
use crate::{
    ccl::{AggregateKind, TagMap},
    interpreter::{
        ColumnValue, Extent, FunctionGuard, Position, Predicate, RowIndex, TileGuard, Tiling,
        Value, tuple_field,
    },
};

/// One arm of a [`Tile::Union`]: the rows carrying its tag, ascending, and their payloads as
/// one tile standing over those rows in that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnionArm {
    pub rows: Vec<usize>,
    pub tile: Tile,
}

/// A collection's complete outermost keys, from [`Tile::complete_key_set`]: the keys its level
/// states, and the held keys whose values are complete.
pub(crate) struct CompleteKeys {
    stated: Predicate,
    held_whole: HashSet<Value>,
}

impl CompleteKeys {
    /// No key: what a value that is no collection settles.
    pub(crate) fn nothing() -> Self {
        CompleteKeys {
            stated: Predicate::False,
            held_whole: HashSet::new(),
        }
    }

    pub(crate) fn contains(&self, key: &Value) -> bool {
        self.held_whole.contains(key) || self.stated.contains(key)
    }
}

/// What a collection level states about its keys through the level beneath it
/// (`src/interpreter/design-operators.md`, "Keys that follow the level beneath").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeysFollow {
    /// A key arrives at the level only with a key beneath it, so the level states every key
    /// complete where the level beneath states every key under every path complete.
    Follows,
    /// The level can gain a key that no key beneath it brings.
    DoesNot,
    /// The tile states neither. A collection constructor states nothing, so this is every
    /// collection's state until an operator states one.
    Unstated,
}

/// The latest validated proposal of one writer. An item and the snapshot it read identify
/// an attempt within that writer. A rejection takes no position on the commit clock.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreAttempt {
    pub(crate) step: u64,
    pub(crate) item: Position,
    pub(crate) snapshot: Position,
    pub(crate) committed: bool,
}

/// Closure of one transactional store. Writes to an individual key can finish before its domain.
///
/// Neither field derives from the other: `terminal` closes the commit-time domain and
/// `closed_keys` closes each key's write set. A store whose every key is closed still decides
/// further ticks, each carrying every key's value forward.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreClosure {
    /// Once the store closes, no further commit can land. The last writer may
    /// finish without advancing the watermark.
    pub(crate) terminal: bool,
    /// A seeded key closes once every writer that could write it has finished.
    /// Its final reader can then return while other keys still receive writes.
    pub(crate) closed_keys: Vec<Value>,
}

/// Store producers usually close every row together. Projected rows from different deliveries
/// can have different closure, even when they share the same changelog columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreClosures {
    Uniform(StoreClosure),
    PerRow(Vec<StoreClosure>),
}

impl StoreClosures {
    pub(crate) fn uniform(terminal: bool) -> Self {
        Self::Uniform(StoreClosure {
            terminal,
            closed_keys: Vec::new(),
        })
    }

    pub(crate) fn at(&self, row: usize) -> &StoreClosure {
        match self {
            Self::Uniform(end) => end,
            Self::PerRow(ends) => &ends[row],
        }
    }

    pub(crate) fn terminal(&self) -> bool {
        match self {
            Self::Uniform(end) => end.terminal,
            Self::PerRow(ends) => ends.iter().all(|end| end.terminal),
        }
    }

    fn from_rows(rows: Vec<StoreClosure>) -> Self {
        match rows.first() {
            None => Self::uniform(false),
            Some(first) if rows.iter().all(|end| end == first) => Self::Uniform(first.clone()),
            _ => Self::PerRow(rows),
        }
    }

    pub(super) fn close_rows(&mut self, rows: &[bool]) {
        if rows.contains(&true) && !self.terminal() {
            *self = Self::from_rows(
                rows.iter()
                    .enumerate()
                    .map(|(i, closed)| {
                        let mut end = self.at(i).clone();
                        end.terminal |= closed;
                        end
                    })
                    .collect(),
            );
        }
    }

    fn select(&self, rows: &[usize]) -> Self {
        if rows.is_empty() {
            return Self::uniform(false);
        }
        match self {
            Self::Uniform(_) => self.clone(),
            Self::PerRow(ends) => Self::from_rows(rows.iter().map(|&i| ends[i].clone()).collect()),
        }
    }

    fn merge(&mut self, other: Self, left_rows: usize, right_rows: usize, whole: bool) {
        if whole {
            let mut end = self.at(0).clone();
            let right = other.at(0);
            end.terminal |= right.terminal;
            for key in &right.closed_keys {
                if !end.closed_keys.contains(key) {
                    end.closed_keys.push(key.clone());
                }
            }
            *self = Self::Uniform(end);
        } else if right_rows > 0 && (self != &other || matches!(self, Self::PerRow(_))) {
            *self = Self::from_rows(
                (0..left_rows)
                    .map(|i| self.at(i).clone())
                    .chain((0..right_rows).map(|i| other.at(i).clone()))
                    .collect(),
            );
        }
    }
}

/// A materialized data tile produced by a [`TileProducer`](crate::interpreter::tile_operators::TileProducer).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tile {
    /// Scalar cells in enclosing-row order; an empty root column is an unknown scalar.
    Scalar(ColumnValue),
    /// A record of tiles, one per field, standing over the same rows.
    ///
    /// `absent` records absent scalar, accumulator, store, and tagged fields by row; each affected column
    /// holds the remaining cells in row order. Sibling collections may keep those rows open.
    /// A field without an `absent` entry has a cell at every row, or at none before arrival.
    /// See `src/interpreter/design-operators.md`, "The release contract".
    Record {
        fields: HashMap<SmolStr, Tile>,
        absent: HashMap<SmolStr, BitSet>,
    },
    /// A variant whose payload holds a collection: the rows it stands over partitioned among
    /// its tags, and each arm's payloads a tile over that arm's rows, so a collection payload
    /// stays a level rather than a materialized cell. A variant with no level in any payload is
    /// a [`Tile::Union`] column. See `src/interpreter/design-operators.md`, "A variant's
    /// payload stays a tile".
    Union(TagMap<UnionArm>),
    /// One collection level, grouped by enclosing row in compressed sparse row form.
    /// There is one enclosing row at the root and one per parent key inside a codomain.
    /// The recursive codomain permits records between collection levels.
    /// See `src/interpreter/design-operators.md`, "Tile".
    DataFunction {
        /// One nondecreasing domain offset per enclosing row; `[0]` at the root.
        /// Equal adjacent offsets denote an empty group, not a deleted enclosing key.
        /// An aggregate over an empty group yields its identity.
        row_starts: Vec<RowIndex>,
        /// Every row's keys, run together. Unique within a row and otherwise in the order
        /// they were delivered, which is what [`valid_over`] checks and all a lookup
        /// inside a row assumes.
        domain: Box<Tile>,
        /// The values, a tile over `domain` — so a fold may leave an [`Self::Aggregation`] here.
        codomain: Box<Tile>,
        /// The region of `domain` whose values are complete: no new element will be seen under
        /// them, at any depth. Covering every key says the key set itself is closed, which is
        /// what makes [`Tile::is_terminal`] read this as one flag.
        domain_predicate: Predicate,
        /// Logically removed keys. 1 = removed; empty means every key is present. `domain` is
        /// preserved so `to_guard` can report every key ever seen, enabling complete source
        /// releasing.
        deleted: BitSet,
        /// Whether this level gains no key once the level beneath is complete under every path.
        /// A cut keeps it, and a merge unites the sides' statements ([`merged_follow`]).
        keys_follow_beneath: KeysFollow,
    },
    /// A Tile representing the state of a scalar aggregation.
    Aggregation {
        /// The type of aggregate
        kind: AggregateKind,
        /// The accumulator state of the specific aggregate, one value per row. A tile
        /// rather than a column because a fold may yield an *element*: `Sole` holds
        /// whatever shape the element has, levels included.
        accumulator: Box<Tile>,
        /// Boolean representing whether the aggregate is complete
        terminal: Vec<bool>,
    },
    /// A **transactional store**: a right-continuous step function
    /// `Txn ⇒ {key: value}` over the commit-time domain, materialized as one
    /// **changelog per key**, with a change at each tick that wrote the key.
    ///
    /// This is not a [`Tile::DataFunction`] and must not be treated as one:
    /// in a collection a key absent from a changelog is
    /// **unknown**, whereas here it is **decided-absent — the value holds from
    /// the latest earlier change** (step interpolation). The value at an
    /// arbitrary commit time is obtained by *folding* the changelog
    /// ([`store_value_at`](crate::interpreter::commit_operator::store_value_at) /
    /// [`store_snapshot_at`](crate::interpreter::commit_operator::store_snapshot_at)),
    /// never by indexing a position directly, and the current value of a *live*
    /// store is
    /// [`store_current`](crate::interpreter::commit_operator::store_current) —
    /// which, unlike `ExtractFinal`, is defined without the stream ever
    /// terminating. Encoding the step semantics in a distinct variant keeps
    /// ordinary-function operations (direct indexing, `ExtractFinal`) from
    /// silently misreading a store. See `src/ccl/design/mutability.md`.
    Store {
        /// One changelog per store key: a [`Tile::Record`] whose fields are the key
        /// space, each field a [`Tile::DataFunction`] with one run per store row — the
        /// positions at which that key was written in that row, ascending. Each change is
        /// one scalar cell. A collection-valued key can hold replacements and entry edits.
        /// A write set spanning several keys lands at one position in each changelog.
        /// The key's value at a position is the fold over its changelog through that
        /// position.
        state: Box<Tile>,
        /// The store's value before any change — one entry per key, the codomain
        /// record over one row. It is the base of the step function, not a point of
        /// its domain: a changelog is keyed by the positions writes land at, and
        /// there is no position below the first, so the base is held beside the
        /// changelog rather than inside it. Every fold that finds no change at or
        /// below the position it asks about resolves here
        /// ([`store_value_at`](crate::interpreter::commit_operator::store_value_at)).
        ///
        /// A key the seed omits (a collection-valued one, whose log starts empty) has
        /// no value until its first change.
        seed: Box<Tile>,
        /// The store's **domain**: the positions it has decided, ascending. This is the
        /// set the per-key changelogs are sparse against — a position here that a key's
        /// changelog omits is decided-absent for that key, its value holding from the
        /// latest earlier change or from `seed`.
        ///
        /// A reader that must present one row per position (an accumulator co-iterated
        /// with another source) takes them from here. `frontier` bounds this set but
        /// cannot enumerate it, and a domain whose positions are not a dense integer
        /// range — a map's keys — cannot be enumerated from its type at all.
        ///
        /// A collection, so that it carries one run per row the way every other
        /// vectorized field does: a nested recurrence is a store per enclosing row, and
        /// each row decided its own positions. Its values are [`ColumnValue::Units`] —
        /// the positions are the *keys*, and a set is a collection holding nothing.
        ///
        /// Reclaimed with the changelogs by the engine's release-driven GC, so a
        /// long-lived loop does not retain it; `frontier` is what survives.
        ///
        /// It and each changelog state as complete, under each row's own path, the
        /// positions at or below that row's watermark, and everything once the store is
        /// terminal. A row's positions restart, so a statement naming positions alone would
        /// say one row's watermark of every row.
        decided: Box<Tile>,
        /// Each row's **frontier**: a collection over the store's rows whose run holds that
        /// row's watermark `w` — every position `≤ w` is decided — or nothing for a row
        /// decided through none. [`row_frontier`] reads one row's as `at_or_below(w)`.
        ///
        /// The watermark counts trailing carries (positions past the latest change), because
        /// a store is a right-continuous step function over its whole decided prefix, not a
        /// list of change events. It is not the highest of `decided`: a reclaim trims the
        /// domain and leaves the frontier, and a store resuming its predecessor's run is
        /// decided through positions it never ran.
        ///
        /// Per row, the way `seed` and `decided` are, because the rows of a nested store
        /// are different stores that got to different places. Projecting one row out is then
        /// the ordinary row retain, with no watermark to recover. Closing the domain is the
        /// separate `terminal` axis, so a closed store keeps its watermarks.
        ///
        /// A watermark moves as its row decides, so the collection states nothing complete
        /// until the store is terminal. It grows by join rather than by adding keys.
        frontier: Box<Tile>,
        /// Domain closure and the keys whose writers are finished, for each store row.
        closures: StoreClosures,
        /// The latest validated attempt per writer of a flat transaction store.
        attempts: Vec<Option<StoreAttempt>>,
    },
}

/// The region a tile makes releasable, where its held keys form a prefix the checks of
/// [`Tile::held_prefix`] accept.
enum HeldPrefix {
    /// Everything beneath the tile's row: the statement calls every key complete.
    Whole,
    /// The staircase through `path` ([`domain_prefix`]), and per `(level, keys)` in `above` the
    /// keys that level's statement calls complete beneath `path[..level]`, where they reach
    /// above `path[level]` and are no prefix the staircase's end could name.
    Staircase {
        path: Vec<Value>,
        above: Vec<(usize, Predicate)>,
    },
}

impl HeldPrefix {
    /// The guard, over the levels of a tile whose levels' domains are `levels`, outermost first.
    fn guard(self, levels: &[&Extent]) -> TileGuard {
        match self {
            HeldPrefix::Whole => TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
            HeldPrefix::Staircase { path, above } if above.is_empty() => {
                domain_prefix(path, levels)
            }
            HeldPrefix::Staircase { path, above } => {
                let arms: Vec<TileGuard> = above
                    .into_iter()
                    .map(|(level, keys)| {
                        let beneath = Predicate::qualified(
                            Predicate::exactly_in(&path[..level], levels),
                            keys,
                        );
                        CurryLevel::new(level)
                            .wrap_guard(TileGuard::Function(FunctionGuard::Domain(beneath)))
                    })
                    .collect();
                TileGuard::flatten_or(
                    std::iter::once(domain_prefix(path, levels))
                        .chain(arms)
                        .collect(),
                )
            }
        }
    }
}

impl Tile {
    /// Move this tile out, leaving an allocation-free placeholder.
    pub(crate) fn take(&mut self) -> Tile {
        std::mem::replace(self, Tile::Scalar(ColumnValue::Units(0)))
    }

    /// Whether every logical row can be read as a materialized value.
    pub(crate) fn is_complete_column(&self) -> bool {
        match self {
            Tile::Scalar(_) => true,
            Tile::Record { fields, absent } => {
                let rows = self.rows();
                absent.is_empty()
                    && fields
                        .values()
                        .all(|field| field.rows() == rows && field.is_complete_column())
            }
            Tile::Union(arms) => arms
                .values()
                .all(|arm| arm.rows.len() == arm.tile.rows() && arm.tile.is_complete_column()),
            _ => false,
        }
    }

    /// Whether every held key has a value that the guard can name by its key alone.
    /// A keyed accumulator or store is released as one slot. A materialized value
    /// needs all its cells, including record fields that have yet to arrive.
    fn whole_at_every_key(&self, keys: usize) -> bool {
        match self {
            Tile::Aggregation { .. } | Tile::Store { .. } => true,
            _ => self.is_complete_column() && self.rows() == keys,
        }
    }

    /// This tile with each row's keys in key order, each key's rows beneath moving with it, in
    /// every collection reached through collections, records and variant arms. Keys with no order
    /// between them keep their order, and an aggregation or a store is left as it is. A
    /// collection's key order states nothing, and with more than one worker a collection's rows
    /// arrive in the order their morsels land.
    pub fn in_key_order(&self) -> Tile {
        let mut tile = self.clone();
        match &mut tile {
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                deleted,
                ..
            } => {
                let keys = domain.len();
                let mut order = Vec::with_capacity(keys);
                for (row, &start) in row_starts.iter().enumerate() {
                    let end = row_starts.get(row + 1).copied().unwrap_or(keys);
                    let mut run: Vec<usize> = (start..end).collect();
                    run.sort_by(|&a, &b| {
                        domain
                            .index_at(a)
                            .partial_cmp(&domain.index_at(b))
                            .unwrap_or(std::cmp::Ordering::Equal)
                    });
                    order.extend(run);
                }
                let mut moved_to = vec![0; keys];
                for (new, &old) in order.iter().enumerate() {
                    moved_to[old] = new;
                }
                *deleted = deleted.iter().map(|old| moved_to[old]).collect();
                **domain = domain.select_indices(order.iter().copied(), keys);
                **codomain = codomain.select_rows(&order).in_key_order();
            }
            Tile::Record { fields, .. } => {
                for field in fields.values_mut() {
                    *field = field.in_key_order();
                }
            }
            Tile::Union(arms) => {
                for (_, arm) in arms.iter_mut() {
                    arm.tile = arm.tile.in_key_order();
                }
            }
            _ => {}
        }
        tile
    }

    /// Helper to create a tuple tile, i.e. a Record tile where all fields are from `tuple_field`
    pub fn tuple(tiles: Vec<Tile>) -> Tile {
        Tile::record(
            tiles
                .into_iter()
                .enumerate()
                .map(|(i, t)| (tuple_field(i), t))
                .collect(),
        )
    }

    /// A record holding a cell of every field at every row it stands over.
    pub fn record(fields: HashMap<SmolStr, Tile>) -> Tile {
        Tile::Record {
            fields,
            absent: HashMap::new(),
        }
    }

    /// Whether this tile carries no data.
    ///
    /// There is no single *length* of a tile to compare against zero: a record's fields are
    /// columns of one entry per row under a codomain but independent collections in a
    /// product value, and a store counts decided positions rather than stored ones. Empty,
    /// though, means the same everywhere — nothing has arrived.
    pub fn is_empty(&self) -> bool {
        match self {
            Tile::Scalar(cv) => cv.is_empty(),
            // A product value is empty when every component is; a struct-of-arrays record
            // fills its fields together, so either reading agrees there.
            Tile::Record { fields: m, .. } => m.values().all(Tile::is_empty),
            // A row's tag is data, so a union holds something as soon as it has a row.
            Tile::Union(arms) => union_rows(arms) == 0,
            // A collection holds something as soon as one key is live. A key is data: a
            // consumer that broadcasts over the keys, or releases them, has an answer
            // before any value lands. Values that hold nothing is the level below being
            // empty, which is that level's own answer and not this one's — a full release
            // of what a nested collection holds leaves its keys standing, and they are
            // still what it knows.
            Tile::DataFunction {
                domain, deleted, ..
            } => domain.len() == deleted.len(),
            Tile::Aggregation { accumulator, .. } => accumulator.is_empty(),
            // A `Store` is a right-continuous *step function* over its decided prefix, not a
            // list of change events: a position absent from a key's changelog but at or below
            // a row's watermark is *decided*, its value holding from the latest earlier
            // change. So it is empty when no row has a watermark.
            Tile::Store { frontier, .. } => frontier.level_width() == 0,
        }
    }

    /// Check whether this tile could have been produced by `tiling`.
    pub fn check_from(&self, tiling: &Tiling) -> bool {
        self.check_from_over(tiling, &[])
    }

    /// [`check_from`](Self::check_from) for a tile standing beneath collection levels over
    /// `levels`, outermost first: what each level's statement names is a path through them.
    fn check_from_over(&self, tiling: &Tiling, levels: &[&Extent]) -> bool {
        match (self, tiling) {
            (cv @ Tile::Scalar(_), Tiling::Scalar(extent)) => cv.is_compatible_with_extent(extent),
            // A record's fields stand at the record's own level.
            (
                Tile::Record {
                    fields: tile_fields,
                    absent,
                },
                Tiling::Record(tiling_fields),
            ) => {
                absent.iter().all(|(name, rows)| {
                    !rows.is_empty() && tile_fields.get(name).is_some_and(Tile::is_row_field)
                }) && tile_fields.len() == tiling_fields.len()
                    && tile_fields.iter().all(|(k, t)| {
                        tiling_fields
                            .get(k)
                            .is_some_and(|s| t.check_from_over(s, levels))
                    })
            }
            // A union's arms stand at the union's own level, over the rows carrying them.
            (Tile::Union(arms), Tiling::Union(tilings)) => arms.iter().all(|(tag, arm)| {
                tilings
                    .get(tag)
                    .is_some_and(|t| arm.tile.check_from_over(t, levels))
            }),
            (
                Tile::DataFunction {
                    domain: key_column,
                    codomain: value_tile,
                    domain_predicate,
                    ..
                },
                Tiling::DataFunction { domain, codomain },
            ) => {
                let levels = [levels, std::slice::from_ref(&domain)].concat();
                key_column.is_compatible_with_extent(domain)
                    && domain_predicate.is_applicable_over(&levels)
                    && value_tile.check_from_over(codomain, &levels)
            }
            (
                Tile::Aggregation {
                    kind, accumulator, ..
                },
                Tiling::Aggregation {
                    kind: tiled,
                    accumulator: accumulator_tiling,
                },
            ) => kind == tiled && accumulator.check_from_over(accumulator_tiling, levels),
            // The state is a changelog per key, which is what the tiling's own
            // `store_state` spells out; checking against that checks each key's change
            // ticks against the commit domain and its values against that key's tiling.
            (
                Tile::Store {
                    state,
                    seed,
                    decided,
                    frontier,
                    ..
                },
                tiling @ Tiling::Store { domain, codomain },
            ) => {
                let positions = Tiling::data_function(
                    domain.clone(),
                    Tiling::cells(Extent::Base(crate::ccl::BaseType::Unit)),
                );
                // The parts are collections over the store's own rows, so each states its
                // completeness under the levels the store stands beneath.
                state.check_from_over(&tiling.store_state(), levels)
                    && seed.check_from_over(codomain, levels)
                    && decided.check_from_over(&positions, levels)
                    && frontier.check_from_over(&positions, levels)
            }
            _ => false,
        }
    }

    /// Whether the whole value is complete. `tiling` is the tile's own.
    pub fn is_terminal(&self, tiling: &Tiling) -> bool {
        match self {
            cv @ Tile::Scalar(_) => !cv.is_empty(),
            Tile::Record { fields: m, .. } => m
                .iter()
                .all(|(name, field)| field.is_terminal(tiling.field(name))),
            // Every row has its tag, and each arm's payloads are whole.
            Tile::Union(arms) => {
                union_rows(arms) > 0
                    && arms
                        .iter()
                        .filter(|(_, arm)| !arm.rows.is_empty())
                        .all(|(tag, arm)| arm.tile.is_terminal(tiling.arm(tag)))
            }
            Tile::DataFunction { row_starts, .. } => {
                if row_starts.is_empty() {
                    return self.level_statement().is_true();
                }
                let paths = vec![Vec::new(); row_starts.len()];
                self.rows_complete(&paths, tiling)
                    .into_iter()
                    .all(|whole| whole)
            }
            Tile::Aggregation { terminal, .. } => terminal.as_slice() == [true],
            // A store is terminal once its domain is closed (no more writes will commit),
            // the only state in which a settled read of it resolves. Terminality is its own
            // flag, and each row's watermark in `frontier` stands either way.
            Tile::Store { closures, .. } => closures.terminal(),
        }
    }

    /// Merge the contents of `other` into `self`: extend a value with a part of it that
    /// arrived later. The two must not both hold one position.
    ///
    /// A collection merges by key. A key both sides hold is one key whose group is the two
    /// groups merged, so a collection delivered a part at a time re-states the key it adds
    /// to. A key matches only where what it holds can grow ([`Self::holds_a_level`]). Under a
    /// scalar a repeated key is one position delivered twice, and the two stay apart for
    /// [`validate_tile`] to report, since matching them would lose one of the values
    /// silently. At the top level the parts are keys of the outermost collection; beneath it
    /// they are rows, because a key of the level above is a row of the level below.
    ///
    /// `tiling` is the tiling both tiles are of.
    pub fn merge(&mut self, mut other: Tile, tiling: &Tiling) {
        other.state_held_complete(tiling);
        self.merge_stated_part(other);
    }

    /// Merge a delivery whose complete collection-valued paths have already been recorded.
    fn merge_stated_part(&mut self, other: Tile) {
        self.merge_part(other, true);
        self.drop_covered_completion();
    }

    /// Place values beneath the existing keys and record the complete collection-valued
    /// paths they supply. Those statements survive a later release of the placed values.
    /// `tiling` is the tile's own once the values are placed.
    pub(crate) fn replace_values_at(&mut self, level: CurryLevel, values: Tile, tiling: &Tiling) {
        *self.values_at_mut(level) = values;
        self.state_held_complete(tiling);
    }

    /// Preserve completion derived from held collections before their contents can be released.
    /// `tiling` is the tile's own.
    pub(crate) fn state_held_complete(&mut self, tiling: &Tiling) {
        #[cfg(debug_assertions)]
        let before = self.chain_statements();
        self.state_held_complete_under(&[Vec::new()], &Predicate::False, tiling, &[]);
        #[cfg(debug_assertions)]
        {
            for (level, (before, after)) in before.iter().zip(self.chain_statements()).enumerate() {
                debug_assert!(
                    after.subsumes(before),
                    "stating held complete paths keeps what level {level} stated: {before:?} \
                     is not within {after:?}"
                );
            }
            debug_assert_eq!(
                self.unstated_complete_paths(tiling),
                None,
                "stating held complete paths leaves none unstated: {self:?}"
            );
        }
    }

    /// Fields and variant arms keep the enclosing key paths, packed down to the rows
    /// they hold. Only a collection adds a key to the path. `tiling` is this tile's own, and
    /// `levels` the domains the paths run through, outermost first.
    fn state_held_complete_under(
        &mut self,
        rows: &[Vec<Value>],
        inherited: &Predicate,
        tiling: &Tiling,
        levels: &[&Extent],
    ) {
        match self {
            Tile::Record { fields, absent } => {
                for (name, field) in fields {
                    if !field.holds_a_level() {
                        continue;
                    }
                    field.state_held_complete_under(
                        &pack(rows, absent.get(name)),
                        inherited,
                        tiling.field(name),
                        levels,
                    );
                }
            }
            Tile::Union(arms) => {
                for (tag, arm) in arms.iter_mut() {
                    if !arm.tile.holds_a_level() {
                        continue;
                    }
                    let paths = paths_of(&arm.tile, rows, &arm.rows);
                    arm.tile
                        .state_held_complete_under(&paths, inherited, tiling.arm(tag), levels);
                }
            }
            Tile::DataFunction {
                domain, codomain, ..
            } if !domain.is_empty() && codomain.holds_a_level() => {
                let stated = inherited.union(&self.level_statement());
                if stated.is_true() {
                    return;
                }
                let (key_extent, values) = tiling.level();
                let paths = self.key_paths(rows);
                let unstated = self.unstated_complete_keys(&paths, &stated, tiling);
                let whole = if unstated.contains(&true) {
                    self.paths_predicate_under(rows, Some(&unstated), key_extent, levels)
                } else {
                    Predicate::False
                };
                let Tile::DataFunction {
                    domain_predicate,
                    codomain,
                    ..
                } = self
                else {
                    unreachable!()
                };
                if !whole.is_false() {
                    *domain_predicate = domain_predicate.union(&whole);
                }
                codomain.state_held_complete_under(
                    &paths,
                    &stated.union(&whole).descend(1),
                    values,
                    &[levels, &[key_extent]].concat(),
                );
            }
            _ => {}
        }
    }

    /// Each level's own statement down the outermost chain of collections, outermost first.
    #[cfg(debug_assertions)]
    fn chain_statements(&self) -> Vec<Predicate> {
        let mut statements = Vec::new();
        let mut node = self;
        while let Tile::DataFunction {
            domain_predicate,
            codomain,
            ..
        } = node
        {
            statements.push(domain_predicate.clone());
            node = codomain;
        }
        statements
    }

    /// The first level on the outer chain with unstated complete collection-valued paths.
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn unstated_complete_paths(
        &self,
        tiling: &Tiling,
    ) -> Option<(CurryLevel, Vec<Vec<Value>>)> {
        let mut level = CurryLevel::OUTERMOST;
        while let node @ Tile::DataFunction {
            domain, codomain, ..
        } = self.values_at(level)
        {
            if domain.is_empty() || !codomain.holds_a_level() {
                break;
            }
            let stated = self.completion_at(level);
            if stated.is_true() {
                break;
            }
            let paths = self.paths_at(level);
            let unstated = node.unstated_complete_keys(&paths, &stated, tiling.values_at(level));
            if unstated.contains(&true) {
                let paths = paths
                    .into_iter()
                    .zip(unstated)
                    .filter_map(|(path, unstated)| unstated.then_some(path))
                    .collect();
                return Some((level, paths));
            }
            level = CurryLevel::new(level.index() + 1);
        }
        None
    }

    /// Only live keys can supply evidence beyond the enclosing and local statements. `tiling` is
    /// this collection's own.
    fn unstated_complete_keys(
        &self,
        paths: &[Vec<Value>],
        stated: &Predicate,
        tiling: &Tiling,
    ) -> Vec<bool> {
        let Tile::DataFunction {
            codomain, deleted, ..
        } = self
        else {
            unreachable!()
        };
        codomain
            .rows_complete(paths, tiling.level().1)
            .into_iter()
            .enumerate()
            .map(|(key, complete)| {
                complete && !deleted.contains(key) && !stated.contains_path(&paths[key])
            })
            .collect()
    }

    /// Drop the completion a level above already states.
    ///
    /// A merge unions each level's completion, and a statement naming an enclosing path
    /// the drive has left behind is never subsumed by the newer one beside it — they name
    /// different paths. It is redundant all the same: a level calling a path complete
    /// says so of everything beneath it, which is the closure the whole statement rests
    /// on. Without this the union keeps one statement per position ever run, and the
    /// predicate is copied whole on every pull, so the cost of a pull grows with how far
    /// the drive has got.
    ///
    /// What survives is bounded by the drive rather than by its length: at most one row
    /// of each level is open, every closed one is covered by its parent, so each level
    /// keeps the statement for its open row and the tile keeps one per level.
    fn drop_covered_completion(&mut self) {
        // Only a statement naming an enclosing path can be covered by one above it, and most
        // tiles state none, so they answer here without copying a predicate. A record stands
        // over the same rows, so a collection in one of its fields is a level at the record's
        // depth, as `map_level_predicates` reads it.
        fn states_a_qualified(tile: &Tile) -> bool {
            match tile {
                Tile::DataFunction {
                    codomain,
                    domain_predicate,
                    ..
                } => domain_predicate.qualifies() || states_a_qualified(codomain),
                Tile::Record { fields, .. } => fields.values().any(states_a_qualified),
                Tile::Union(arms) => arms.values().any(|arm| states_a_qualified(&arm.tile)),
                _ => false,
            }
        }
        if !states_a_qualified(self) {
            return;
        }
        fn walk(tile: &mut Tile, above: &mut Vec<Predicate>) {
            match tile {
                Tile::DataFunction {
                    codomain,
                    domain_predicate,
                    ..
                } => {
                    if let Some(kept) = domain_predicate.without_covered(above) {
                        *domain_predicate = kept;
                    }
                    above.push(domain_predicate.clone());
                    walk(codomain, above);
                    above.pop();
                }
                Tile::Record { fields, .. } => {
                    fields.values_mut().for_each(|field| walk(field, above))
                }
                Tile::Union(arms) => arms
                    .iter_mut()
                    .for_each(|(_, arm)| walk(&mut arm.tile, above)),
                _ => {}
            }
        }
        walk(self, &mut Vec::new());
    }

    /// Append `other`'s rows after this tile's, rather than merging both into one row.
    ///
    /// The distinction [`Self::merge`] makes at the top level and carries down: a whole
    /// value's two halves describe the same one row, so its keys run together, while rows
    /// under a collection follow one another and a run shifts past the keys already there.
    /// An operator that concatenates collections — rather than reconciling two views of one
    /// — wants this.
    pub fn merge_rows(&mut self, other: Tile) {
        self.merge_part(other, false);
    }

    /// Append `other`'s keys after this collection's, in place, matching none of them.
    ///
    /// For a whole value the keys join its one row's run. Otherwise `other`'s rows follow
    /// this tile's, each run shifted past the keys already here.
    fn append_keys(&mut self, other: Tile, whole: bool) {
        let (s_through_flag, o_through_flag) =
            (self.stated_through_flag(), other.stated_through_flag());
        let (
            Tile::DataFunction {
                row_starts: s_starts,
                domain: s_domain,
                codomain: s_codomain,
                domain_predicate: s_pred,
                deleted: s_deleted,
                keys_follow_beneath: s_follow,
            },
            Tile::DataFunction {
                row_starts: o_starts,
                domain: o_domain,
                codomain: o_codomain,
                domain_predicate: o_pred,
                deleted: o_deleted,
                keys_follow_beneath: o_follow,
            },
        ) = (&mut *self, other)
        else {
            panic!("append_keys appends one collection to another")
        };
        let follow = merged_follow(*s_follow, s_domain.len(), o_follow, o_domain.len());
        let shift = s_domain.len();
        if whole {
            assert_eq!(
                s_starts.len(),
                1,
                "a whole collection is its one row's group"
            );
            assert_eq!(
                o_starts.len(),
                1,
                "a whole collection is its one row's group"
            );
        } else {
            s_starts.extend(o_starts.into_iter().map(|start| start + shift));
        }
        s_domain.append_column(*o_domain);
        s_codomain.merge_part(*o_codomain, false);
        // The rule `merged_column` states for a merge that matches keys: a side that brings
        // rows and no column, beside one that brings both, leaves a column that is neither
        // empty nor one value per row, and there is no answer for the rows it lacks.
        assert!(
            columns_whole_or_absent(s_codomain, s_domain.len()),
            "merging a side that carries no column with one that does leaves a column that is \
             neither empty nor one value per row over {} rows: {s_codomain:?}",
            s_domain.len(),
        );
        *s_pred = match follow {
            KeysFollow::Follows => s_pred.union(&o_pred),
            _ => s_through_flag
                .unwrap_or_else(|| s_pred.clone())
                .union(&o_through_flag.unwrap_or(o_pred)),
        };
        *s_follow = follow;
        s_deleted.extend(o_deleted.iter().map(|i| i + shift));
    }

    fn has_absent_fields(&self) -> bool {
        match self {
            Tile::Record { fields, absent } => {
                !absent.is_empty() || fields.values().any(Tile::has_absent_fields)
            }
            Tile::DataFunction { codomain, .. } => codomain.has_absent_fields(),
            Tile::Union(arms) => arms.values().any(|arm| arm.tile.has_absent_fields()),
            _ => false,
        }
    }

    /// These fields have one independently removable value per enclosing record row.
    pub(super) fn is_row_field(&self) -> bool {
        matches!(
            self,
            Tile::Scalar(_) | Tile::Aggregation { .. } | Tile::Store { .. } | Tile::Union(_)
        )
    }

    fn has_record_state(&self) -> bool {
        match self {
            Tile::Record { fields, .. } => fields.values().any(|field| {
                matches!(field, Tile::Aggregation { .. } | Tile::Store { .. })
                    || field.has_record_state()
            }),
            Tile::DataFunction { codomain, .. } => codomain.has_record_state(),
            Tile::Union(arms) => arms.values().any(|arm| arm.tile.has_record_state()),
            _ => false,
        }
    }

    /// A memo copies a state-bearing record field only when that snapshot is complete.
    /// Until then the producer owns the accumulator or the live transaction store.
    pub(crate) fn retain_finished_state_fields(&mut self) {
        fn walk(tile: &mut Tile, paths: &[Vec<Value>], closed: &Predicate, keyed: bool) {
            match tile {
                Tile::DataFunction { .. } => {
                    let children = tile.key_paths(paths);
                    let complete = closed.descend(1).union(&tile.level_statement());
                    let Tile::DataFunction { codomain, .. } = tile else {
                        unreachable!()
                    };
                    walk(codomain, &children, &complete, true);
                }
                Tile::Union(arms) => {
                    for (_, arm) in arms.iter_mut() {
                        let arm_paths = arm
                            .rows
                            .iter()
                            .map(|&r| paths[r].clone())
                            .collect::<Vec<_>>();
                        walk(&mut arm.tile, &arm_paths, closed, keyed);
                    }
                }
                Tile::Record { fields, absent } => {
                    for (name, field) in fields {
                        if keyed && matches!(field, Tile::Aggregation { .. } | Tile::Store { .. }) {
                            if field.rows() == 0 {
                                continue;
                            }
                            let missing = absent.entry(name.clone()).or_default();
                            let mut i = 0;
                            let keep: Vec<_> = paths
                                .iter()
                                .enumerate()
                                .map(|(r, path)| {
                                    if missing.contains(r) {
                                        return false;
                                    }
                                    let ready =
                                        field.finished_field_at(i) || closed.contains_path(path);
                                    i += 1;
                                    ready
                                })
                                .collect();
                            field.retain_field_rows(missing, &keep);
                            if missing.is_empty() {
                                absent.remove(name);
                            }
                        } else if field.has_record_state() {
                            walk(field, &pack(paths, absent.get(name)), closed, keyed);
                        }
                    }
                }
                _ => {}
            }
        }
        if self.has_record_state() {
            walk(self, &[Vec::new()], &Predicate::False, false);
        }
    }

    fn finished_field_at(&self, row: usize) -> bool {
        match self {
            Self::Scalar(_) => true,
            Self::Aggregation { terminal, .. } => terminal[row],
            Self::Store { closures, .. } => closures.at(row).terminal,
            _ => unreachable!("only packed row fields have a completion flag"),
        }
    }

    /// Apply a logical row mask to a packed record field, keeping the mapping for later
    /// gathers, releases, and merges. An unfilled column still carries no physical rows.
    pub(super) fn retain_field_rows(
        &mut self,
        missing: &mut BitSet,
        selected: &[bool],
    ) -> Vec<bool> {
        let present = self.rows() != 0;
        let mut keep = Vec::with_capacity(self.rows());
        let mut held = vec![false; selected.len()];
        for (row, &selected) in selected.iter().enumerate() {
            if missing.contains(row) {
                continue;
            }
            if present {
                keep.push(selected);
                held[row] = selected;
            }
            if !selected {
                missing.insert(row);
            }
        }
        if !present && !missing.is_empty() {
            missing.extend(0..selected.len());
        }
        if keep.contains(&false) {
            self.retain_rows(&keep);
        }
        held
    }

    /// Complementary fragments of a record can grow under the same key.
    fn matches_keys_with(&self, other: &Tile) -> bool {
        self.holds_a_level()
            || self.has_record_state()
            || self.has_absent_fields()
            || other.has_absent_fields()
    }

    /// `merge`, knowing whether this tile is the whole value or sits under one.
    fn merge_part(&mut self, other: Tile, whole: bool) {
        if let (
            Tile::DataFunction { codomain, .. },
            Tile::DataFunction {
                codomain: incoming, ..
            },
        ) = (&*self, &other)
        {
            // Where no key can match, the merge is a concatenation, done in place so a
            // collection delivered a part at a time costs the part and not what is already
            // held. Rows under a collection never match, and a whole value's keys match only
            // where what they hold can grow.
            if !whole || !codomain.matches_keys_with(incoming) {
                self.append_keys(other, whole);
                debug_assert!(
                    !whole || validate_tile(self),
                    "Invalid tile after merge: {self:?}"
                );
                return;
            }
            // One row, and both describe it.
            assert_eq!(self.rows(), 1, "a whole collection is its one row's group");
            assert_eq!(other.rows(), 1, "a whole collection is its one row's group");
            // The whole value stands at one row, whose path is empty — the convention
            // every other path walk here takes.
            *self = merged_rows(
                self,
                &other,
                &[RowSource::Both(0, 0)],
                &[true],
                &[Vec::new()],
            );
            debug_assert!(validate_tile(self), "Invalid tile after merge: {self:?}");
            return;
        }
        match (&mut *self, other) {
            // Append: handles both "unknown → known" (empty + non-empty) and the vectorized
            // case where a scalar holds one value per row.
            (s @ Tile::Scalar(_), o @ Tile::Scalar(_)) => s.append_column(o),
            (
                Tile::Aggregation {
                    kind: s_kind,
                    accumulator: s_acc,
                    terminal: s_term,
                },
                Tile::Aggregation {
                    kind: o_kind,
                    accumulator: o_acc,
                    terminal: o_term,
                },
            ) => {
                assert_eq!(*s_kind, o_kind);
                // A whole aggregation is one row, and `other` is a later contribution to it,
                // folded in by the aggregate's own law. Under a collection the two sides are
                // different rows, each its own accumulator, so they follow one another.
                if whole {
                    s_kind.accumulate(s_acc, &o_acc, 0, o_acc.rows());
                    assert_eq!(
                        s_term.len(),
                        o_term.len(),
                        "both contributions cover the same aggregate rows"
                    );
                    for (terminal, incoming) in s_term.iter_mut().zip(o_term) {
                        *terminal |= incoming;
                    }
                } else {
                    s_acc.merge_part(*o_acc, false);
                    s_term.extend(o_term);
                }
            }
            // A record's fields are whole exactly when the record is: a record of whole
            // values merges field by whole field, and one sitting under a collection merges
            // each field the way that collection's rows merge.
            (
                Tile::Record {
                    fields: s_fields,
                    absent: s_absent,
                },
                Tile::Record {
                    fields: ref mut o_fields,
                    absent: ref mut o_absent,
                },
            ) => {
                assert_eq!(s_fields.len(), o_fields.len());
                // Under a collection the other side's rows follow these, so a field it holds
                // no cell of at a row holds none at that row moved down by this side's count.
                if !whole && (!s_absent.is_empty() || !o_absent.is_empty()) {
                    let (s_rows, o_rows) = (
                        record_rows(s_fields, s_absent),
                        record_rows(o_fields, o_absent),
                    );
                    for (name, field) in s_fields.iter() {
                        let o_field = &o_fields[name];
                        let absent = appended_absence(
                            (field, s_absent.get(name), s_rows),
                            (o_field, o_absent.get(name), o_rows),
                        );
                        match absent {
                            Some(rows) => {
                                s_absent.insert(name.clone(), rows);
                            }
                            None => {
                                s_absent.remove(name);
                            }
                        }
                    }
                }
                s_fields.iter_mut().for_each(|(f, t)| {
                    t.merge_part(
                        o_fields
                            .remove(f)
                            .unwrap_or_else(|| panic!("Record missing field {f}")),
                        whole,
                    )
                })
            }
            // A union's rows are partitioned among its tags. A whole value is one row, whose
            // two arrivals carry the one tag, so the arm's payloads merge whole. Under a
            // collection the other side's rows follow these, each in the arm of its own tag.
            (Tile::Union(s_arms), Tile::Union(o_arms)) => {
                let shift = union_rows(s_arms);
                if whole && shift == 0 {
                    // Nothing had arrived, so the other side is the whole value so far.
                    *s_arms = o_arms;
                } else if whole && union_rows(&o_arms) == 0 {
                } else if whole {
                    let (tag, o_arm) = o_arms
                        .into_iter()
                        .find(|(_, arm)| !arm.rows.is_empty())
                        .expect("a union with a row has an arm holding it");
                    let s_arm = s_arms.get_mut(&tag).filter(|arm| !arm.rows.is_empty());
                    let Some(s_arm) = s_arm else {
                        panic!(
                            "two arrivals of one value carry different tags: `{tag}` beside \
                             {s_arms:?}"
                        )
                    };
                    s_arm.tile.merge_part(o_arm.tile, true);
                } else {
                    for (tag, o_arm) in o_arms {
                        let s_arm = s_arms.get_or_insert_with(tag.clone(), || UnionArm {
                            rows: Vec::new(),
                            tile: o_arm.tile.select_rows(&[]),
                        });
                        s_arm.rows.extend(o_arm.rows.iter().map(|r| r + shift));
                        s_arm.tile.merge_part(o_arm.tile, false);
                    }
                }
            }
            // Change-append: `other`'s new positions are strictly greater than any already
            // present (a changelog only grows forward), so appending preserves the ascending
            // order the fold relies on. A store's changelogs hold one row per store, so they
            // merge the way the store itself does: a whole store's two arrivals describe its
            // one row, and a store under a collection level is one row per enclosing row,
            // whose logs follow one another. A whole store's frontier advances to the later
            // of the two watermarks, and stores under a collection follow one another row by
            // row. The `terminal` flag ORs, since either side declaring the domain closed
            // closes it, and `closed_keys` unions for the same reason: closure is monotone,
            // so a key either side reports closed stays closed. A store releases by physically
            // dropping a decided prefix (see `remove_guarded`), never by logical tombstoning,
            // which is why it carries no `deleted`.
            (
                Tile::Store {
                    state: s_state,
                    seed: s_seed,
                    decided: s_decided,
                    frontier: s_frontier,
                    closures: s_closures,
                    attempts: s_attempts,
                },
                Tile::Store {
                    state: o_state,
                    seed: o_seed,
                    decided: o_decided,
                    frontier: o_frontier,
                    closures: o_closures,
                    attempts: o_attempts,
                },
            ) => {
                s_closures.merge(o_closures, s_frontier.rows(), o_frontier.rows(), whole);
                if !o_attempts.is_empty() {
                    s_attempts.resize_with(s_attempts.len().max(o_attempts.len()), || None);
                    for (left, right) in s_attempts.iter_mut().zip(o_attempts) {
                        if right.as_ref().is_some_and(|candidate| {
                            left.as_ref()
                                .is_none_or(|current| candidate.step >= current.step)
                        }) {
                            *left = right;
                        }
                    }
                }
                s_state.merge_part(*o_state, whole);
                // The domain grows forward with the changelogs, so it appends the same
                // way they do: a store gains positions as keys of its own run, and the
                // rows it gains are the enclosing level's, which is what `whole` says.
                s_decided.merge_part(*o_decided, whole);
                // Each seed arrives once per key. A later snapshot can supply another key
                // without changing the commit clock or any seed already present.
                if !whole {
                    s_seed.merge_part(*o_seed, false);
                } else if s_seed.is_empty() {
                    *s_seed = o_seed;
                } else if !o_seed.is_empty() {
                    let (
                        Tile::Record { fields: held, .. },
                        Tile::Record {
                            fields: incoming, ..
                        },
                    ) = (&mut **s_seed, *o_seed)
                    else {
                        unreachable!("store seeds form a record of columns")
                    };
                    for (key, column) in incoming {
                        let seed = held.get_mut(&key).expect("a store has a fixed key space");
                        if seed.is_empty() {
                            *seed = column;
                        } else {
                            assert!(
                                column.is_empty() || *seed == column,
                                "a store's seed for {key} stays fixed after it arrives"
                            );
                        }
                    }
                }
                // A whole store's two halves describe its one row, which has got as far as
                // the later of them. Rows under a collection follow one another, as the
                // domain's do.
                if whole {
                    let later = |f: &Tile| row_watermark(f, 0);
                    if later(&o_frontier) > later(s_frontier) {
                        *s_frontier = o_frontier;
                    }
                } else {
                    s_frontier.merge_part(*o_frontier, false);
                }
            }
            (s, o) => panic!("Incompatible tiles {s:?} and {o:?}"),
        };
        debug_assert!(
            !whole || validate_tile(self),
            "Invalid tile after merge: {self:?}"
        );
    }

    /// Keep the rows `mask` names, dropping the rest — a filter along the *row* axis.
    ///
    /// The mask is over this tile's own rows, so a scalar keeps the entries it names, a
    /// record keeps them in every field, and a collection keeps those rows' whole groups.
    pub fn retain_rows(&mut self, mask: &[bool]) {
        match self {
            // A column that carries no row has nothing to filter, and a mask over the rows
            // names nothing in it. A record's fields stand over the same rows without being
            // filled together: a store's tap carries no value forward, and a scalar beside a
            // growing collection may not have arrived, so either is empty at rows the
            // others hold.
            cv @ Tile::Scalar(_) if cv.is_empty() => {}
            Tile::Aggregation { terminal, .. } if terminal.is_empty() => {}
            cv @ Tile::Scalar(_) => cv.retain(mask),
            Tile::Record { fields, absent } if absent.is_empty() => {
                fields.values_mut().for_each(|t| t.retain_rows(mask))
            }
            // Each arm keeps the rows the mask names among its own, renumbered among those kept.
            Tile::Union(arms) => {
                let renumbered = kept_row_numbers(mask);
                for (_, arm) in arms.iter_mut() {
                    let arm_mask: Vec<bool> = arm.rows.iter().map(|&r| mask[r]).collect();
                    arm.rows = arm.rows.iter().filter_map(|&r| renumbered[r]).collect();
                    arm.tile.retain_rows(&arm_mask);
                }
            }
            // A record with absent cells keeps its rows by gathering them, and a store is
            // vectorized over its rows the same way ([`Tile::select_rows`]).
            Tile::Record { .. } | Tile::Store { .. } => {
                let kept: Vec<usize> = mask
                    .iter()
                    .enumerate()
                    .filter_map(|(row, keep)| keep.then_some(row))
                    .collect();
                *self = self.select_rows(&kept);
            }
            // A kept row brings its whole run of keys, so keeping a row is gathering it:
            // one group per survivor, in order, which is what [`Tile::regroup_rows`] does.
            Tile::DataFunction { .. } => {
                let kept: Vec<Vec<usize>> = mask
                    .iter()
                    .enumerate()
                    .filter(|(_, keep)| **keep)
                    .map(|(row, _)| vec![row])
                    .collect();
                *self = self.regroup_rows(&kept);
            }
            // An aggregation is flat columns over the same rows, so it filters position-wise
            // like a scalar does.
            Tile::Aggregation {
                accumulator,
                terminal,
                ..
            } => {
                accumulator.retain_rows(mask);
                crate::interpreter::types::retain_vec(terminal, mask);
            }
        }
    }

    /// This tile's rows in the order `rows` names them, each as many times as it appears.
    ///
    /// A gather rather than a filter: [`Tile::retain_rows`] is the case where every row goes to a
    /// row of its own or to none, and this is what an operator uses when it rebuilds a
    /// collection by looking rows up.
    pub fn select_rows(&self, rows: &[usize]) -> Tile {
        match self {
            // An empty column has no rows to gather. A record whose fields all hold
            // scalars fills them together, but one holding a level does not: the scalar
            // beside a collection that already has rows may still be unfilled.
            value @ (Tile::Scalar(_) | Tile::Union(_)) if value.rows() == 0 => value.clone(),
            Tile::Aggregation { terminal, .. } if terminal.is_empty() => self.clone(),
            cv @ Tile::Scalar(_) => cv.select_indices(rows.iter().copied(), rows.len()),
            Tile::Record { fields, absent } => {
                let total = record_rows(fields, absent);
                let mut out_absent = HashMap::new();
                let fields = fields
                    .iter()
                    .map(|(name, field)| {
                        let Some(missing) = absent.get(name) else {
                            return (name.clone(), field.select_rows(rows));
                        };
                        // A single record check after a field release only needs the
                        // number of missing cells before this row, not a full offset table.
                        if let &[row] = rows {
                            if missing.contains(row) {
                                out_absent.insert(name.clone(), BitSet::from_iter([0]));
                                return (name.clone(), field.select_rows(&[]));
                            }
                            let at = row - missing.iter().take_while(|&r| r < row).count();
                            return (name.clone(), field.select_rows(&[at]));
                        }
                        let at = cell_positions(total, missing);
                        let picked: Vec<usize> = rows.iter().filter_map(|&r| at[r]).collect();
                        let gone: BitSet =
                            (0..rows.len()).filter(|&i| at[rows[i]].is_none()).collect();
                        if !gone.is_empty() {
                            out_absent.insert(name.clone(), gone);
                        }
                        (name.clone(), field.select_rows(&picked))
                    })
                    .collect();
                Tile::Record {
                    fields,
                    absent: out_absent,
                }
            }
            Tile::DataFunction { .. } => {
                self.regroup_rows(&rows.iter().map(|r| vec![*r]).collect::<Vec<_>>())
            }
            // Each picked row lands in its own arm, which gathers the slots of its picks.
            Tile::Union(arms) => {
                let slots = union_slots(arms);
                let mut picked: Vec<(Vec<usize>, Vec<usize>)> =
                    vec![Default::default(); arms.len()];
                for (out, &row) in rows.iter().enumerate() {
                    let (arm, slot) = slots[row];
                    picked[arm].0.push(out);
                    picked[arm].1.push(slot);
                }
                Tile::Union(TagMap::from_arms(
                    arms.iter()
                        .zip(picked)
                        .map(|((tag, arm), (out_rows, arm_slots))| {
                            (
                                tag.clone(),
                                UnionArm {
                                    rows: out_rows,
                                    tile: arm.tile.select_rows(&arm_slots),
                                },
                            )
                        })
                        .collect(),
                ))
            }
            Tile::Aggregation {
                kind,
                accumulator,
                terminal,
            } => Tile::Aggregation {
                kind: *kind,
                accumulator: Box::new(accumulator.select_rows(rows)),
                terminal: rows.iter().map(|&row| terminal[row]).collect(),
            },
            // A store is vectorized over rows like anything else — one changelog, seed,
            // decided set and frontier per row — so gathering rows gathers each of them.
            // Each row keeps its own terminal flag and closed keys.
            Tile::Store {
                state,
                seed,
                decided,
                frontier,
                closures,
                attempts,
            } => Tile::Store {
                state: Box::new(state.select_rows(rows)),
                seed: Box::new(seed.select_rows(rows)),
                decided: Box::new(decided.select_rows(rows)),
                frontier: Box::new(frontier.select_rows(rows)),
                closures: closures.select(rows),
                attempts: if rows.is_empty() {
                    Vec::new()
                } else {
                    attempts.clone()
                },
            },
        }
    }

    /// This collection re-grouped: one row per group, holding the runs of the rows that
    /// group names, in the order it names them.
    ///
    /// A row may land in several groups, or in none. That is what a lookup does — it reads
    /// a key's group once per row that asks for it — and what collapsing a family of groups
    /// into one does, which is the whole of applying a keyed collection at a single key.
    pub fn regroup_rows(&self, groups: &[Vec<usize>]) -> Tile {
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            deleted,
            keys_follow_beneath,
            ..
        } = self
        else {
            panic!("regroup_rows is a collection's: {self:?}")
        };
        let mut starts = Vec::with_capacity(groups.len());
        let mut picked: Vec<usize> = Vec::new();
        for group in groups {
            starts.push(picked.len());
            for &row in group {
                let (from, to) = self.row_run(row);
                picked.extend(from..to);
            }
        }
        let mut moved = BitSet::new();
        for (to, from) in picked.iter().enumerate() {
            if deleted.contains(*from) {
                moved.insert(to);
            }
        }
        let regrouped = Tile::DataFunction {
            row_starts: starts,
            domain: Box::new(domain.select_indices(picked.iter().copied(), picked.len())),
            codomain: Box::new(codomain.select_rows(&picked)),
            domain_predicate: domain_predicate.clone(),
            deleted: moved,
            keys_follow_beneath: *keys_follow_beneath,
        };
        debug_assert!(
            valid_over(&regrouped, level_offsets_of(&regrouped).len()),
            "Invalid collection: {regrouped:?}"
        );
        regrouped
    }

    /// Keep the keys of `level` that `keep` names, as [`Self::retain_keys`] does, where some
    /// of those left out are **withheld** rather than dropped: `withheld` holds their paths.
    ///
    /// A withheld key arrives later beneath the same row, so no level may call complete a
    /// prefix of its path, and each level down to `level` stops stating the prefix that
    /// reaches it. Completeness closes downward, so the rows above a withheld key are
    /// incomplete too. A key `keep` leaves out and `withheld` does not name is dropped for
    /// good.
    ///
    /// A child can state completion even when the tile holds no parent row. Withholding
    /// a key removes completion for its descendants at every level beneath `level`, so
    /// [`Self::to_guard`] leaves those values live.
    ///
    /// `tiling` is the tile's own, whose levels' domains the paths run through.
    pub(crate) fn withhold(
        &mut self,
        level: CurryLevel,
        keep: &[bool],
        withheld: &[&[Value]],
        tiling: &Tiling,
    ) {
        let levels = tiling.level_domains();
        let regions: Vec<Predicate> = (0..=level.index())
            .map(|depth| {
                Predicate::union_all(
                    withheld
                        .iter()
                        .map(|path| Predicate::exactly_in(&path[..=depth], &levels))
                        .collect(),
                )
            })
            .collect();
        self.unstate_down(&regions);
        self.values_at_mut(level).retain_keys(keep);
    }

    /// Reopens the paths in `regions`, one predicate per level from the outermost.
    /// Each intermediate level passes inherited completion to its children before it
    /// reopens, so siblings outside the next region stay complete. The last region
    /// reopens its entire subtree, including statements beneath keys the tile omits.
    ///
    /// # Panics
    ///
    /// When some `values_at(d)` is no collection.
    pub(crate) fn unstate_down(&mut self, regions: &[Predicate]) {
        // A region skipped at one depth pushes nothing down, so a deeper region beneath it would
        // stay stated by the level above.
        debug_assert!(
            regions
                .windows(2)
                .all(|pair| !pair[0].is_false() || pair[1].is_false()),
            "unstate_down takes regions that are not false above a region that is not: {regions:?}"
        );
        for (depth, region) in regions.iter().enumerate() {
            if region.is_false() {
                continue;
            }
            let level = CurryLevel::new(depth);
            let stated = self.values_at(level).level_statement();
            let Tile::DataFunction {
                domain_predicate,
                keys_follow_beneath,
                codomain,
                ..
            } = self.values_at_mut(level)
            else {
                unreachable!("a reopened path names a collection at {level}")
            };
            *domain_predicate = stated.minus(region);
            *keys_follow_beneath = KeysFollow::DoesNot;
            if depth + 1 == regions.len() {
                codomain.state_derived();
                codomain.map_level_predicates(&mut |below, child| {
                    child.minus(&region.descend(below + 1))
                });
            } else {
                let covered = stated.intersect(region);
                if !covered.is_false()
                    && let Tile::DataFunction {
                        domain_predicate, ..
                    } = codomain.as_mut()
                {
                    *domain_predicate = domain_predicate.union(&covered.descend(1));
                }
            }
        }
    }

    /// `self` with the collection at `level` stating `follows` of its keys, for a test that
    /// builds the tile an operator answers.
    ///
    /// # Panics
    ///
    /// When `values_at(level)` is no collection.
    #[cfg(test)]
    pub(crate) fn with_keys_follow(mut self, level: CurryLevel, follows: KeysFollow) -> Tile {
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = self.values_at_mut(level)
        else {
            panic!("with_keys_follow sets a collection's flag at {level:?}")
        };
        *keys_follow_beneath = follows;
        self
    }

    /// Keep the keys `mask` names, dropping the rest — a filter along the *key* axis,
    /// which is within each row rather than across rows ([`Self::retain_rows`]).
    ///
    /// The mask is over this collection's keys, which is what a predicate over its elements
    /// produces. A key goes with the value under it, as a row goes with its group; what
    /// differs is the axis, so rows keep their identity and only their groups shrink.
    pub fn retain_keys(&mut self, mask: &[bool]) {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            deleted,
            ..
        } = self
        else {
            panic!("retain_keys is a collection's: {self:?}")
        };
        let starts = row_starts.to_vec();
        let mut new_starts = Vec::with_capacity(starts.len());
        let mut kept = 0usize;
        for row in 0..starts.len() {
            new_starts.push(kept);
            let (from, to) = level_run(&starts, row, domain.len());
            kept += (from..to).filter(|&k| mask[k]).count();
        }
        let survivors: Vec<usize> = (0..domain.len()).filter(|&k| mask[k]).collect();
        let mut moved = BitSet::new();
        for (to, from) in survivors.iter().enumerate() {
            if deleted.contains(*from) {
                moved.insert(to);
            }
        }
        **domain = domain.select_indices(survivors.iter().copied(), survivors.len());
        *deleted = moved;
        *row_starts = new_starts;
        codomain.retain_rows(mask);
    }

    /// Mark the keys `mask` does **not** name deleted, and state them complete in
    /// `domain_predicate`: a rejected key holds no element, now or in a later answer, so it is
    /// absent. This and [`remove_guarded`](Self::remove_guarded) are the only operations that
    /// originate a deleted key in an answer; every other operator carries a deleted key with its
    /// statement or withheld region (`src/interpreter/design-operators.md`, "A deleted row is
    /// stated complete or withheld").
    ///
    /// Physical arrays are untouched, so `to_guard` still reports every key that was ever
    /// present. [`compact`](Self::compact) drops the keys.
    ///
    /// The statement keeps the collection's completeness once [`compact`](Self::compact) removes
    /// the keys. [`is_terminal`](Self::is_terminal) counts a held key with a whole value toward
    /// closing the collection, and a marked key is held until `compact` removes it. Over a scalar
    /// codomain the statement states complete what [`to_guard`](Self::to_guard) already releases,
    /// since a held plain value is complete.
    ///
    /// The statement names bare keys, so the collection is a root one: it has one row.
    ///
    /// # Panics
    ///
    /// When the tile is no collection.
    pub fn reject_keys(&mut self, mask: &[bool], tiling: &Tiling) {
        let Tile::DataFunction {
            row_starts,
            domain,
            domain_predicate,
            ..
        } = self
        else {
            panic!("reject_keys is a collection's: {self:?}")
        };
        debug_assert_eq!(
            row_starts.len(),
            1,
            "rejected keys are stated absent by bare key, so the collection is a root one"
        );
        let rejected: Vec<usize> = (0..domain.len()).filter(|&k| !mask[k]).collect();
        if !rejected.is_empty() {
            let keys = Predicate::from_column_value_in(
                &domain.select_indices(rejected.iter().copied(), rejected.len()),
                tiling.level().0,
            );
            *domain_predicate = domain_predicate.union(&keys);
        }
        let Tile::DataFunction { deleted, .. } = self else {
            unreachable!("a rejecting tile is a collection")
        };
        deleted.extend(rejected);
    }

    /// Physically remove every logically-deleted key and clear `deleted`, at **every**
    /// level.
    ///
    /// After this the whole value is compact: every key of every level is live. A removed
    /// key takes its whole group with it, which a filter over the level below cannot say.
    ///
    /// Every level, because a release names the level it is about. Releasing a flat
    /// collection's keys names the top, and releasing what a nested one holds under a row
    /// names the level below. Compacting only the top leaves an inner key present but
    /// deleted, and the next delivery of that key lands beside it rather than replacing
    /// it — a row holding one key twice, which no collection admits ([`valid_over`]).
    pub fn compact(&mut self) {
        match self {
            Tile::DataFunction {
                domain, deleted, ..
            } => {
                if !deleted.is_empty() {
                    let removed = std::mem::take(deleted);
                    let keep: Vec<bool> = (0..domain.len()).map(|k| !removed.contains(k)).collect();
                    self.retain_keys(&keep);
                }
                let Tile::DataFunction { codomain, .. } = self else {
                    unreachable!("retaining keys leaves a collection a collection")
                };
                codomain.compact();
            }
            Tile::Record { fields, .. } => fields.values_mut().for_each(Tile::compact),
            Tile::Union(arms) => arms.iter_mut().for_each(|(_, arm)| arm.tile.compact()),
            // A fold holds an element, and `Sole`'s is whatever shape the element has, so
            // an accumulator can carry levels with released keys of their own. Compacting
            // it keeps the row count: a collection's rows are its `row_starts`, which
            // dropping keys rebuilds at the same length, so `accumulator.rows()` still
            // matches `terminal`.
            Tile::Aggregation { accumulator, .. } => accumulator.compact(),
            Tile::Scalar(_) | Tile::Store { .. } => {}
        }
    }

    /// Removes all data in this tile that is specified by the guard.
    /// TODO: the index_at calls here aren't very efficient; we should optmize this by applying the
    /// predicates in a more columnar way.
    ///
    /// `tiling` is the tile's own.
    pub fn remove_guarded(&mut self, guard: TileGuard, tiling: &Tiling) {
        if !guard.is_empty() {
            self.state_held_complete(tiling);
            self.remove_guarded_stated(guard, tiling);
        }
    }

    /// Memo records collection-valued completion on append, before any reader can
    /// observe the row. Releasing it needs no further pass over the cache. `tiling` is the
    /// tile's own, which the debug check of that record reads.
    #[cfg_attr(
        not(debug_assertions),
        expect(unused_variables, reason = "only the debug check reads `tiling`")
    )]
    pub(crate) fn remove_guarded_stated(&mut self, guard: TileGuard, tiling: &Tiling) {
        #[cfg(debug_assertions)]
        debug_assert_eq!(
            self.unstated_complete_paths(tiling),
            None,
            "release requires every complete collection-valued path to be stated before its values are removed"
        );
        // Canonicalize a guard naming everything beneath a key to release the key too.
        self.remove_guarded_under(TileGuard::flatten_or(vec![guard]), &[Vec::new()], false);
    }

    /// [`remove_guarded`](Self::remove_guarded) with the path reaching each of this tile's
    /// rows, outermost key first.
    ///
    /// A guard that names an enclosing path is read against the whole path, so the walk
    /// carries it down: a key value alone repeats once per row of the level above, and
    /// under a standing level that is several nodes rather than one. The paths are built
    /// only where the guard names one, so an ordinary release walks the keys as before.
    ///
    /// `under_a_level` says whether a collection level stands above this tile. A keyless
    /// field under one is released at the named rows of its record.
    fn remove_guarded_under(
        &mut self,
        guard: TileGuard,
        row_paths: &[Vec<Value>],
        under_a_level: bool,
    ) {
        let key_paths =
            (self.is_data_function() && guard.names_a_path()).then(|| self.key_paths(row_paths));
        match (&mut *self, guard) {
            // If the guard is empty, do nothing.
            (_, g) if g.is_empty() => {}
            // A leaf directly under a collection shares its key's lifetime. A leaf in
            // a record is handled by the record arm, which owns its packed-row mapping.
            (Tile::Scalar(_), TileGuard::Scalar(_))
            | (Tile::Aggregation { .. }, TileGuard::Aggregation(_))
                if under_a_level => {}
            // With no level above, a universal guard clears the value.
            (cv @ Tile::Scalar(_), TileGuard::Scalar(pred)) if pred.is_true() => {
                *cv = cv.select_indices(std::iter::empty(), 0);
            }
            (
                Tile::Aggregation {
                    accumulator,
                    terminal,
                    ..
                },
                TileGuard::Aggregation(pred),
            ) if pred.is_true() => {
                **accumulator = accumulator.select_rows(&[]);
                terminal.clear();
            }
            // Record: recurse per field.
            (Tile::Record { fields, absent }, TileGuard::Record(mut guards)) => {
                let total = record_rows(fields, absent);
                for (k, t) in fields.iter_mut() {
                    let Some(g) = guards.remove(k) else {
                        continue;
                    };
                    // Releasing an entire store field retires that row's snapshot. Releasing
                    // individual commit ticks still follows the engine's version-reclamation rules.
                    if under_a_level
                        && t.is_row_field()
                        && let Some(named) = g.field_rows()
                    {
                        if !named.is_false() && t.rows() > 0 {
                            let keep: Vec<_> = (0..total)
                                .map(|row| {
                                    !named.is_true() && !named.contains_path(&row_paths[row])
                                })
                                .collect();
                            if keep.contains(&false) {
                                t.retain_field_rows(absent.entry(k.clone()).or_default(), &keep);
                            }
                        }
                        continue;
                    }
                    if under_a_level && matches!(t, Tile::Union(_)) {
                        // An entire tagged field can be given back while its sibling still
                        // holds this row. Preserve the physical-to-logical mapping for
                        // any narrower arm releases that follow.
                        let named = super::guard::whole_rows(&g);
                        if !named.is_false() && t.rows() != 0 {
                            let keep = (0..total)
                                .map(|r| !named.is_true() && !named.contains_path(&row_paths[r]))
                                .collect::<Vec<_>>();
                            if keep.contains(&false) {
                                t.retain_field_rows(absent.entry(k.clone()).or_default(), &keep);
                            }
                        }
                        let paths = pack(row_paths, absent.get(k));
                        t.remove_guarded_under(g, &paths, under_a_level);
                        continue;
                    }
                    t.remove_guarded_under(g, row_paths, under_a_level);
                }
            }
            // A union releases each arm's region among the rows carrying it. With no level
            // above, a guard naming an arm whole clears it: a row cannot keep its tag without
            // its payload, and the whole value is that row.
            (Tile::Union(arms), TileGuard::Union(guards)) => {
                for (tag, arm) in arms.iter_mut() {
                    let Some(g) = guards.get(tag).cloned() else {
                        continue;
                    };
                    if !under_a_level && g.is_universal() {
                        arm.rows.clear();
                        arm.tile = arm.tile.select_rows(&[]);
                        continue;
                    }
                    let paths: Vec<Vec<Value>> = match row_paths {
                        [] => Vec::new(),
                        _ => arm.rows.iter().map(|&r| row_path(row_paths, r)).collect(),
                    };
                    arm.tile.remove_guarded_under(g, &paths, under_a_level);
                }
            }
            // Or: apply each arm in sequence.  Each arm removes the elements
            // it describes; together they remove the union of all arms.
            (tile, TileGuard::Or(arms)) => {
                for arm in arms {
                    tile.remove_guarded_under(arm, row_paths, under_a_level);
                }
            }
            // **A guard nests as deeply as the value does.** `Domain(p)` names this
            // collection's own keys; a `Codomain` wrapper steps into its values, where the
            // guard is read against whatever sits there. The named key is marked here and
            // [`Tile::compact`] takes its group with it — marking the keys beneath instead
            // would make a released group indistinguishable from one a filter emptied.
            (
                Tile::DataFunction {
                    domain, deleted, ..
                },
                TileGuard::Function(FunctionGuard::Domain(pred)),
            ) => match &key_paths {
                Some(paths) => {
                    for (key, path) in paths.iter().enumerate() {
                        if pred.contains_path(path) {
                            deleted.insert(key);
                        }
                    }
                }
                None => {
                    for key in 0..domain.len() {
                        if pred.contains(&domain.index_at(key)) {
                            deleted.insert(key);
                        }
                    }
                }
            },
            (
                Tile::DataFunction { codomain, .. },
                TileGuard::Function(FunctionGuard::Codomain(inner)),
            ) => codomain.remove_guarded_under(*inner, key_paths.as_deref().unwrap_or(&[]), true),
            // A store release names positions the consumer no longer reads at, which is not
            // the same as deleting them: under step interpolation a released position's
            // value may hold forward past the release, so a fold at a later position can
            // still need a change inside the released region. Which changes those are is the
            // engine's question — `gc_released_prefix` reclaims the source and keeps them —
            // and the per-consumer `FanOut` view reaching here is a per-pull clone the
            // consumer folds whole, so removal is a no-op. This is the release-path face of
            // the function overload the `Store` variant exists to avoid: "release position
            // t" is not "delete position t".
            (Tile::Store { .. }, TileGuard::Function(FunctionGuard::Domain(_))) => {}
            (s, g) => panic!("Incompatible tile and guard in remove_guarded: {s:?} and {g:?}"),
        }
    }

    /// Whether a plain value stands anywhere in this tile: a scalar cell, under any level.
    ///
    /// Keys alone are not counted, since a group grows by key, and neither are an
    /// aggregation's accumulator or a store, whose repeats combine rather than restate.
    #[cfg(debug_assertions)]
    pub(crate) fn holds_a_plain_value(&self) -> bool {
        match self {
            cv @ Tile::Scalar(_) => !cv.is_empty(),
            Tile::Record { fields, .. } => fields.values().any(Tile::holds_a_plain_value),
            Tile::Union(arms) => arms.values().any(|arm| arm.tile.holds_a_plain_value()),
            Tile::DataFunction { codomain, .. } => codomain.holds_a_plain_value(),
            Tile::Aggregation { .. } | Tile::Store { .. } => false,
        }
    }

    /// Whether this tile holds anything the guard names.
    pub fn contains_guarded(&self, guard: &TileGuard) -> bool {
        let mut probe = self.clone();
        probe.remove_guarded_under(
            TileGuard::flatten_or(vec![guard.clone()]),
            &[Vec::new()],
            false,
        );
        if probe == *self {
            return false;
        }
        // Marking a child beneath a deleted parent changes the physical tile, but
        // the parent already hides that entire group from the reader.
        let mut live = self.clone();
        live.compact();
        probe.compact();
        probe != live
    }

    /// Creates a TileGuard representing the contents of this Tile.
    ///
    /// For Scalar: universal if the scalar is known and empty otherwise.
    /// For Aggregation: universal if terminal and empty otherwise.
    /// For DataFunction: `Domain` over the keys whose groups are whole, plus
    /// `Codomain(...)` over what the values hold under the keys that are not.
    ///
    /// Important note around logical deletes: we don't release eagerly when logically
    /// deleting keys via `deleted`, so `to_guard` includes logically-deleted keys when
    /// constructing the guards. Doing it this way significantly reduces the fragmentation of
    /// the obsolete guards, which lets them use smaller representations.
    ///
    /// `tiling` is the tile's own: each level's keys are named as a region of its domain.
    pub fn to_guard(&self, tiling: &Tiling) -> TileGuard {
        #[cfg(test)]
        memo::check_cache_snapshot(self);
        // A guard names what the consumer may **release**: every key whose value is
        // complete, by its path, and within an open key whatever of it has keys of its own.
        // A record names completed fields under their own enclosing paths.
        let guard = self.to_guard_impl(&[Vec::new()], tiling, &[]);
        // Every statement the tile carries is releasable, whether or not a held row reaches it.
        debug_assert!(
            guard.subsumes(&self.statements_guard(0)),
            "the guard {guard:?} of {self:?} does not name every statement the tile carries: \
             {:?}",
            self.statements_guard(0)
        );
        guard
    }

    /// `to_guard`, with the path reaching each of this tile's rows — what a completion
    /// statement naming an enclosing path is read against. `tiling` is this tile's own, and
    /// `levels` the domains the paths run through, outermost first.
    fn to_guard_impl(
        &self,
        row_paths: &[Vec<Value>],
        tiling: &Tiling,
        levels: &[&Extent],
    ) -> TileGuard {
        match self {
            cv @ Tile::Scalar(_) => TileGuard::Scalar(TileGuard::leaf(!cv.is_empty())),
            Tile::Aggregation { terminal, .. } => {
                TileGuard::Aggregation(TileGuard::leaf(terminal.as_slice() == [true]))
            }
            Tile::Record { fields: m, .. } => TileGuard::Record(
                m.iter()
                    .map(|(k, t)| {
                        (
                            k.clone(),
                            t.to_guard_impl(row_paths, tiling.field(k), levels),
                        )
                    })
                    .collect(),
            ),
            // Each arm names what it holds, and the rows other tags carry whole: a row's tag
            // is fixed, so an arm will never hold anything there, and naming those rows is what
            // lets a row whose own arm is whole be released by its key ([`TileGuard::flatten_or`]).
            // The union stands under the one row `to_guard` reads, so an arm holds that row or
            // none, and one holding none names nothing of its own.
            Tile::Union(arms) => {
                let slots = union_slots(arms);
                TileGuard::Union(arms.map(|tag, arm| {
                    let own: Vec<Vec<Value>> =
                        arm.rows.iter().map(|&r| row_path(row_paths, r)).collect();
                    let elsewhere: Vec<Vec<Value>> = (0..slots.len())
                        .filter(|r| arm.rows.binary_search(r).is_err())
                        .map(|r| row_path(row_paths, r))
                        .collect();
                    let held = match own.is_empty() {
                        true => empty_guard_of(&arm.tile),
                        false => arm.tile.to_guard_impl(&own, tiling.arm(tag), levels),
                    };
                    held.union(&whole_beneath(&arm.tile, &elsewhere, levels))
                }))
            }
            // **A key is released once what it holds is complete.** A scalar under a key is
            // complete as soon as it is there, so every key present is releasable. A
            // collection under a key may still grow, and only `domain_predicate` says which
            // keys it will not; what an open key holds is named one step in, which is where
            // a `Codomain` guard reads. A collection in a record's field is a level under the
            // key like any other ([`Tile::holds_a_level`]).
            Tile::DataFunction {
                domain, codomain, ..
            } => {
                let complete = self.level_statement();
                let domain_predicate = &complete;
                if domain_predicate.is_true() {
                    return TileGuard::Function(FunctionGuard::Domain(Predicate::True));
                }
                let (key_extent, values) = tiling.level();
                let beneath_levels = [levels, &[key_extent]].concat();
                if codomain.whole_at_every_key(domain.len()) {
                    // The guard is the held keys' points joined with the statement. A held key
                    // the statement already covers adds nothing, and for record keys the union
                    // compares the points pairwise, so naming every covered key is quadratic.
                    // A point names its key under every enclosing path, and `contains` reads a
                    // key alone, so only the statement's unqualified arms are read here. A key
                    // only qualified arms cover keeps its point, which the union subsumes.
                    let unqualified = domain_predicate.unqualified_arms();
                    let held = match unqualified.is_false() {
                        true => Predicate::from_column_value_in(domain, key_extent),
                        false => {
                            let uncovered: Vec<usize> = (0..domain.len())
                                .filter(|&key| !unqualified.contains(&domain.index_at(key)))
                                .collect();
                            match uncovered.len() {
                                0 => Predicate::False,
                                all if all == domain.len() => {
                                    Predicate::from_column_value_in(domain, key_extent)
                                }
                                some => Predicate::from_column_value_in(
                                    &domain.select_indices(uncovered.into_iter(), some),
                                    key_extent,
                                ),
                            }
                        }
                    };
                    return TileGuard::Function(FunctionGuard::Domain(
                        held.union(domain_predicate),
                    ));
                }
                if !codomain.holds_a_level() || codomain.has_record_state() {
                    return TileGuard::flatten_or(vec![
                        codomain.stated_by_path(1),
                        TileGuard::Function(FunctionGuard::Domain(complete)),
                        TileGuard::Function(FunctionGuard::Codomain(Box::new(
                            codomain.held_guard(
                                &self.key_paths(row_paths),
                                values,
                                &beneath_levels,
                            ),
                        ))),
                    ]);
                }
                // The region the statement makes releasable, where the held keys form a prefix
                // ([`HeldPrefix`]). That is what a sequential drive delivers, and its guard does
                // not grow with the run. The arms below name the held keys path by path, and at
                // nested levels only the keys held.
                debug_assert_eq!(
                    row_paths.len(),
                    1,
                    "to_guard reads a tile's guard under one row: it starts at the root and \
                     descends only through record fields and the union arm holding that row"
                );
                let beneath = codomain.stated_by_path(1);
                if !codomain.has_record_state()
                    && !codomain.has_absent_fields()
                    && let Some(held) = self.held_prefix(&row_paths[0], tiling)
                {
                    return TileGuard::flatten_or(vec![
                        held.guard(&tiling.level_domains()),
                        beneath,
                    ]);
                }
                // The codomain arm names what the **open** keys hold. A key the predicate
                // calls whole is released by its own key, and a codomain guard is read
                // against every row of the values it wraps — so naming a whole group's
                // keys would release the same key value under a sibling still growing.
                let key_paths = domain_predicate
                    .qualifies()
                    .then(|| self.key_paths(row_paths));
                let open = (0..domain.len())
                    .map(|key| match &key_paths {
                        Some(paths) => !domain_predicate.contains_path(&paths[key]),
                        None => !domain_predicate.contains(&domain.index_at(key)),
                    })
                    .collect::<Vec<bool>>();
                if !open.contains(&true) {
                    return TileGuard::flatten_or(vec![
                        TileGuard::Function(FunctionGuard::Domain(domain_predicate.clone())),
                        beneath,
                    ]);
                }
                let mut open_values = (**codomain).clone();
                open_values.retain_rows(&open);
                let open_paths: Vec<Vec<Value>> = key_paths
                    .unwrap_or_else(|| self.key_paths(row_paths))
                    .into_iter()
                    .enumerate()
                    .filter(|(key, _)| open[*key])
                    .map(|(_, path)| path)
                    .collect();
                TileGuard::flatten_or(vec![
                    TileGuard::Function(FunctionGuard::Domain(domain_predicate.clone())),
                    TileGuard::Function(FunctionGuard::Codomain(Box::new(open_values.held_guard(
                        &open_paths,
                        values,
                        &beneath_levels,
                    )))),
                    beneath,
                ])
            }
            // The store's guard is over its commit-time domain (the change ticks), like a
            // collection's — consumers release a prefix of it. A tick naming any key is a
            // change of the store, so the ticks are the union over the key changelogs.
            Tile::Store {
                decided, closures, ..
            } => {
                if closures.terminal() {
                    TileGuard::Function(FunctionGuard::Domain(Predicate::True))
                } else {
                    let Tiling::Store { domain: ticks, .. } = tiling else {
                        panic!("a store's tiling is a store's, got {tiling}")
                    };
                    TileGuard::Function(FunctionGuard::Domain(
                        self.store_keys()
                            .filter_map(|key| self.store_changelog(key))
                            .map(|(written, _)| Predicate::from_column_value_in(written, ticks))
                            .collect::<Predicate>()
                            .union(&decided.completion_at(CurryLevel::OUTERMOST)),
                    ))
                }
            }
        }
    }

    /// The decided positions of an induction store and the enclosing rows it has completed.
    /// Each engine states its position prefix under its own row path.
    pub(crate) fn induction_completion(&self) -> TileGuard {
        match self {
            Tile::DataFunction { codomain, .. } => {
                let rows = TileGuard::Function(FunctionGuard::Domain(self.level_statement()));
                let positions = TileGuard::Function(FunctionGuard::Codomain(Box::new(
                    codomain.induction_completion(),
                )));
                TileGuard::flatten_or(vec![rows, positions])
            }
            Tile::Store {
                decided, closures, ..
            } => {
                let positions = if closures.terminal() {
                    Predicate::True
                } else {
                    decided.level_statement()
                };
                TileGuard::Function(FunctionGuard::Domain(positions))
            }
            _ => unreachable!("an induction store holds one store per enclosing row"),
        }
    }

    /// Every position at which this store records a write, ascending and deduplicated: the
    /// union of its keys' changelogs. A position is a change of the store when any one key's
    /// changelog carries it, so a carry-forward read emits a position at each.
    pub fn store_change_positions(&self) -> Vec<Position> {
        let mut positions = std::collections::BTreeSet::new();
        for key in self.store_keys() {
            if let Some((written, _)) = self.store_changelog(key) {
                positions.extend((0..written.len()).map(|i| Position::new(written.index_at(i))));
            }
        }
        positions.into_iter().collect()
    }

    /// A collection over one row — the whole value — with dev-build-only validation.
    pub fn data_function(
        domain: Tile,
        codomain: Box<Tile>,
        domain_predicate: Predicate,
        deleted: BitSet,
    ) -> Tile {
        Tile::grouped(vec![0], domain, codomain, domain_predicate, deleted)
    }

    /// A collection grouped under `row_starts`, with dev-build-only validation.
    pub fn grouped(
        row_starts: Vec<RowIndex>,
        domain: Tile,
        codomain: Box<Tile>,
        domain_predicate: Predicate,
        deleted: BitSet,
    ) -> Tile {
        let result = Tile::DataFunction {
            row_starts,
            domain: Box::new(domain),
            codomain,
            domain_predicate,
            deleted,
            keys_follow_beneath: KeysFollow::Unstated,
        };
        debug_assert!(
            valid_over(&result, level_offsets_of(&result).len()),
            "Invalid collection: {result:?}"
        );
        result
    }

    /// The tile sitting under this collection chain — what an operator transforms when it
    /// changes a collection's values and nothing else.
    ///
    /// A record ends the chain and is itself the answer ([`Self::holds_a_level`]).
    ///
    /// The runtime counterpart of what
    /// [`change_tiling_result`](crate::interpreter::tile_operators::change_tiling_result)
    /// does to a tiling. A tile that is not a collection is its own deepest values.
    pub fn deepest_values(&self) -> &Tile {
        match self {
            Tile::DataFunction { codomain, .. } => codomain.deepest_values(),
            other => other,
        }
    }

    /// The tile at `level`, preserving any deeper levels inside its values.
    /// Returns `self` at [`CurryLevel::OUTERMOST`]; panics if the collection chain is shorter.
    pub fn values_at(&self, level: CurryLevel) -> &Tile {
        match (level.index(), self) {
            (0, _) => self,
            (_, Tile::DataFunction { codomain, .. }) => codomain.values_at(level.in_codomain()),
            (_, other) => panic!("no {level} in {other:?}"),
        }
    }

    /// [`Self::values_at`], to write through.
    pub fn values_at_mut(&mut self, level: CurryLevel) -> &mut Tile {
        if level == CurryLevel::OUTERMOST {
            return self;
        }
        let Tile::DataFunction { codomain, .. } = self else {
            panic!("no {level} in {self:?}")
        };
        codomain.values_at_mut(level.in_codomain())
    }

    /// Rebuild a collection level from one replacement group per enclosing row.
    /// `group` receives the enclosing row's flat key index and returns a collection with
    /// predicates relative to its own root. The result qualifies them by that row's path.
    /// Only this level's `row_starts` change; higher key counts and row starts are preserved.
    ///
    /// `empty_level` must have the output level's shape and zero rows; it is used when there
    /// are no enclosing rows. At the outermost level, the result is `group(0)`.
    /// An operation that keeps the keys writes [`values_at_mut`](Self::values_at_mut) instead.
    /// See `src/interpreter/design-operators.md`, "Curry levels".
    ///
    /// `tiling` gives the domains of the levels above `level`, as in
    /// [`regroup_paths`](Self::regroup_paths).
    pub fn regroup_beneath(
        &self,
        level: CurryLevel,
        empty_level: Tile,
        group: &mut dyn FnMut(usize) -> Tile,
        tiling: &Tiling,
    ) -> Tile {
        self.regroup_paths(level, empty_level, &mut |row, _| group(row), tiling)
    }

    /// Transform each input group in its own coordinates. The callback also receives its
    /// enclosing path, empty for the single, borrowed outermost group. A nested group
    /// inherits completion from its ancestors before the callback sees it.
    ///
    /// `tiling` gives the domains of the levels above `level`, as in
    /// [`regroup_paths`](Self::regroup_paths).
    pub(crate) fn map_groups(
        &self,
        level: CurryLevel,
        empty_level: Tile,
        map: &mut dyn FnMut(&[Value], Cow<'_, Tile>) -> Tile,
        tiling: &Tiling,
    ) -> Tile {
        let Some(enclosing) = level.enclosing() else {
            return map(&[], Cow::Borrowed(self));
        };
        let groups = self.values_at(level);
        let complete = self.completion_at(enclosing);
        self.regroup_paths(
            level,
            empty_level,
            &mut |row, path| {
                let group = groups.group_under(row, path, complete.contains_path(path));
                map(path, Cow::Owned(group))
            },
            tiling,
        )
    }

    /// Rebuild groups with their existing row index and enclosing path. Multi-input
    /// consumers use the path to look up corresponding groups in their other inputs.
    ///
    /// The enclosing paths run through the levels above `level`, whose domains `tiling` gives:
    /// the tile's own tiling, or any whose levels above `level` are the same.
    pub(crate) fn regroup_paths(
        &self,
        level: CurryLevel,
        empty_level: Tile,
        group: &mut dyn FnMut(usize, &[Value]) -> Tile,
        tiling: &Tiling,
    ) -> Tile {
        let Some(enclosing) = level.enclosing() else {
            return group(0, &[]);
        };
        let levels = tiling.level_domains();
        let paths = self.paths_at(enclosing);
        let mut starts = Vec::with_capacity(paths.len());
        let mut merged: Option<Tile> = None;
        for (row, path) in paths.iter().enumerate() {
            starts.push(merged.as_ref().map_or(0, Tile::level_width));
            let mut built = group(row, path);
            built.map_level_predicates(&mut |depth, pred| pred.beneath(path, &levels, depth));
            // Each group is one row of the rebuilt level; sibling groups can reuse keys.
            match &mut merged {
                None => merged = Some(built),
                Some(acc) => acc.merge_rows(built),
            }
        }
        let Tile::DataFunction {
            domain: rebuilt_keys,
            codomain,
            domain_predicate,
            deleted,
            ..
        } = merged.unwrap_or(empty_level)
        else {
            panic!("a regrouped level is a collection")
        };
        let mut out = self.clone();
        *out.values_at_mut(level) =
            Tile::grouped(starts, *rebuilt_keys, codomain, domain_predicate, deleted);
        out
    }

    /// [`Self::regroup_beneath`] with the zero-row tile derived from `out.values_at(level)`.
    /// The empty case uses the rebuilt collection's shape, not its codomain's shape.
    pub fn per_group(
        &self,
        out: &Tiling,
        level: CurryLevel,
        group: &mut dyn FnMut(usize) -> Tile,
    ) -> Tile {
        // The rebuilt tile keeps the levels above `level`, so `out` gives their domains.
        self.regroup_beneath(level, out.values_at(level).empty_at_no_rows(), group, out)
    }

    /// Extract an enclosing row's group at `level`, with predicates relative to the group.
    /// Returns `None` if that enclosing row is absent. At the outermost level, borrows the
    /// whole tile as the single group. Completeness inherited from an enclosing level
    /// becomes explicit in the extracted group.
    /// See `src/interpreter/design-operators.md`, "Restating a moved group".
    pub fn group_at(&self, level: CurryLevel, row: usize) -> Option<Cow<'_, Tile>> {
        // Borrowed at the outermost level: the whole tile *is* the one group, and this sits
        // on the nested read's per-pull path, where cloning it would copy the store every
        // lap.
        let Some(enclosing) = level.enclosing() else {
            return Some(Cow::Borrowed(self));
        };
        let Tile::DataFunction {
            domain, codomain, ..
        } = self.values_at(enclosing)
        else {
            return None;
        };
        if domain.len() <= row {
            return None;
        }
        let path = self.path_to(enclosing, row);
        let complete = self.completion_at(enclosing).contains_path(&path);
        Some(Cow::Owned(codomain.group_under(row, &path, complete)))
    }

    /// Extract one row from this codomain and restate its level predicates relative to
    /// the parent path. A complete parent closes every level in its group.
    pub(crate) fn group_under(&self, row: usize, parent: &[Value], parent_complete: bool) -> Tile {
        let mut group = self.select_rows(&[row]);
        group.map_level_predicates(&mut |depth, pred| {
            if parent_complete {
                Predicate::True
            } else {
                pred.within(parent, depth)
            }
        });
        group
    }

    /// The key path of key `index` of `level`, outermost key first: the path
    /// [`paths_at`](Self::paths_at) gives it, read up the levels above it alone. A key stands
    /// in the row of the level above whose run holds it.
    fn path_to(&self, level: CurryLevel, mut index: usize) -> Vec<Value> {
        let mut path = Vec::with_capacity(level.index() + 1);
        for depth in (0..=level.index()).rev() {
            let Tile::DataFunction {
                row_starts, domain, ..
            } = self.values_at(CurryLevel::new(depth))
            else {
                panic!("{level} of {self:?} has no level at depth {depth}")
            };
            path.push(domain.index_at(index));
            index = row_starts.partition_point(|&start| start <= index) - 1;
        }
        path.reverse();
        path
    }

    /// This tile with its outermost statement closed over `tiling`, as [`TileGuard::closed_over`]
    /// closes a guard. Completion of every nested value and every absent outer key states the
    /// whole collection complete. Statements under all tags of a union close the same way.
    pub fn closed_over(mut self, tiling: &Tiling) -> Tile {
        if self.is_data_function()
            && !self.is_terminal(tiling)
            && self.to_guard(tiling).closed_over(tiling).is_universal()
        {
            if let Tile::DataFunction {
                domain_predicate, ..
            } = &mut self
            {
                *domain_predicate = Predicate::True;
            }
            return self;
        }
        if let Tile::DataFunction {
            domain_predicate, ..
        } = &mut self
            && matches!(domain_predicate, Predicate::Union { .. })
            && let TileGuard::Function(FunctionGuard::Domain(closed)) =
                TileGuard::Function(FunctionGuard::Domain(domain_predicate.clone()))
                    .closed_over(tiling)
        {
            *domain_predicate = closed;
        }
        self
    }

    /// Whole outer keys: those stated complete, and held keys whose values are complete.
    /// A statement beneath the keys can finish a held row without asserting that an
    /// enclosing key which has not arrived will never arrive. `tiling` is the tile's own.
    pub(crate) fn complete_keys(&self, tiling: &Tiling) -> Predicate {
        let Tile::DataFunction { row_starts, .. } = self else {
            panic!("complete_keys reads a collection")
        };
        debug_assert_eq!(
            row_starts.len(),
            1,
            "complete_keys reads a root collection: one row, the whole value"
        );
        self.complete_paths_at(CurryLevel::OUTERMOST, tiling)
    }

    /// The paths at `level` whose subtrees are complete: the paths the levels down to `level`
    /// state ([`Self::completion_at`]), and the held paths whose values are complete
    /// ([`Self::held_values_complete_at`]). A held path's value can be complete although no
    /// statement names the path, as when its parts arrived in separate deliveries
    /// (`src/interpreter/design-operators.md`, "The completeness contract").
    ///
    /// # Panics
    ///
    /// When the tile has no collection at `level`.
    pub(crate) fn complete_paths_at(&self, level: CurryLevel, tiling: &Tiling) -> Predicate {
        let stated = self.completion_at(level);
        if stated.is_true() {
            return stated;
        }
        let complete = self.held_values_complete_at(level, tiling);
        stated.union(&self.paths_predicate_where(level, Some(&complete), tiling))
    }

    /// One flag per key of `level`: whether it holds a complete value. A deleted key has
    /// no held value, even before compaction. A statement need not name these paths.
    ///
    /// # Panics
    ///
    /// When the tile has no collection at `level`.
    ///
    /// `tiling` is the tile's own.
    fn held_values_complete_at(&self, level: CurryLevel, tiling: &Tiling) -> Vec<bool> {
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = self.values_at(level)
        else {
            panic!("held_values_complete_at reads a collection at {level}: {self:?}");
        };
        // Only a statement of a level beneath reads a path.
        let paths = match codomain.holds_a_level() {
            true => self.paths_at(level),
            false => vec![Vec::new(); domain.len()],
        };
        let mut complete = codomain.rows_complete(&paths, tiling.values_at(level).level().1);
        for row in deleted.iter() {
            complete[row] = false;
        }
        complete
    }

    /// A finite batch alone cannot cover all integers or strings. Unit and Bool
    /// columns can cover their domains without any statement.
    fn needs_membership_statement(&self) -> bool {
        matches!(
            self,
            Tile::Scalar(ColumnValue::Ints(_) | ColumnValue::UInts(_) | ColumnValue::Strings(_))
        )
    }

    /// Whether the value in each row of this tile is complete, where `paths` holds the path that
    /// reaches each row. A scalar is complete once held, an accumulator once terminal, and a
    /// store once its domain is closed. A record is complete once every field has arrived and is
    /// complete, and a variant row once its arm's value is. A collection is complete once its
    /// key membership is settled and every key it holds is complete: its level states every key
    /// beneath the row's path, apart from held keys whose values are complete.
    ///
    /// A statement at a deeper level does not settle a collection's membership. The collection
    /// can still gain a key whose group is empty, unless its keys follow the level beneath
    /// ([`Self::level_statement`]).
    ///
    /// `tiling` is this tile's own.
    fn rows_complete(&self, paths: &[Vec<Value>], tiling: &Tiling) -> Vec<bool> {
        let rows = paths.len();
        match self {
            Tile::Scalar(_) => vec![self.rows() == rows; rows],
            Tile::Aggregation { terminal, .. } => match terminal.len() == rows {
                true => terminal.clone(),
                false => vec![false; rows],
            },
            Tile::Store { closures, .. } => match self.rows() == rows {
                true => (0..rows).map(|row| closures.at(row).terminal).collect(),
                false => vec![false; rows],
            },
            Tile::Record { fields, absent } => {
                let mut complete = vec![true; rows];
                for (name, field) in fields {
                    // A field missing at some rows packs the rows it holds.
                    let field_tiling = tiling.field(name);
                    let Some(missing) = absent.get(name).filter(|missing| !missing.is_empty())
                    else {
                        let ready = field.rows_complete(paths, field_tiling);
                        complete.iter_mut().zip(ready).for_each(|(c, r)| *c &= r);
                        continue;
                    };
                    let present: Vec<usize> = (0..rows).filter(|r| !missing.contains(*r)).collect();
                    let ready =
                        field.rows_complete(&paths_of(field, paths, &present), field_tiling);
                    let mut held = vec![false; rows];
                    for (&row, ready) in present.iter().zip(ready) {
                        held[row] = ready;
                    }
                    complete.iter_mut().zip(held).for_each(|(c, h)| *c &= h);
                }
                complete
            }
            Tile::Union(arms) => {
                let mut complete = vec![false; rows];
                for (tag, arm) in arms.iter() {
                    let ready = arm
                        .tile
                        .rows_complete(&paths_of(&arm.tile, paths, &arm.rows), tiling.arm(tag));
                    for (&row, ready) in arm.rows.iter().zip(ready) {
                        complete[row] = ready;
                    }
                }
                complete
            }
            Tile::DataFunction {
                domain, codomain, ..
            } => {
                let stated = self.level_statement();
                if stated.is_true() {
                    return vec![true; rows];
                }
                let (key_extent, values) = tiling.level();
                let mut keys_complete: Option<Vec<bool>> = None;
                (0..rows)
                    .map(|row| {
                        let here = stated.within(&paths[row], 0);
                        if here.is_true() {
                            return true;
                        }
                        if here.is_false() && domain.needs_membership_statement() {
                            return false;
                        }
                        let keys_complete = keys_complete.get_or_insert_with(|| {
                            let key_paths = match codomain.holds_a_level() {
                                true => self.key_paths(paths),
                                false => vec![Vec::new(); domain.len()],
                            };
                            codomain.rows_complete(&key_paths, values)
                        });
                        let (start, end) = self.row_run(row);
                        let held: Vec<usize> = (start..end).filter(|&k| keys_complete[k]).collect();
                        let held = Predicate::from_column_value_in(
                            &domain.select_indices(held.iter().copied(), held.len()),
                            key_extent,
                        );
                        here.union(&held).is_true()
                    })
                    .collect()
            }
        }
    }

    /// [`Self::complete_keys`] as a membership test over single keys. Building that predicate
    /// unions one point per held key and intersects two such unions, which is quadratic in the
    /// held keys for record keys, and worse; this answers each key with a hash lookup.
    pub(crate) fn complete_key_set(&self, tiling: &Tiling) -> CompleteKeys {
        let Tile::DataFunction { domain, .. } = self else {
            panic!("complete_key_set reads a collection")
        };
        let complete = self.held_values_complete_at(CurryLevel::OUTERMOST, tiling);
        CompleteKeys {
            stated: self.level_statement(),
            held_whole: (0..domain.len())
                .filter(|&row| complete[row])
                .map(|row| domain.index_at(row))
                .collect(),
        }
    }

    /// State that the keys of the level whose values `values_at(level)` are do not follow the
    /// level beneath (`KeysFollow::DoesNot`), writing what it states through the flag into its
    /// `domain_predicate` first: an operator that replaces those values leaves that level's keys
    /// following nothing it now holds. It is called before
    /// the values are replaced, since the statement is read from them. At level 0 the values are
    /// the whole tile, which no level stands above.
    pub(crate) fn unfollow_values_at(&mut self, level: CurryLevel) {
        let Some(above) = level.index().checked_sub(1) else {
            return;
        };
        let above = CurryLevel::new(above);
        if !matches!(self.values_at(above), Tile::DataFunction { .. }) {
            return;
        }
        // What the level states through the flag stays stated: only the values beneath it
        // change, not which of its keys are complete.
        let stated = self.values_at(above).level_statement();
        if let Tile::DataFunction {
            domain_predicate,
            keys_follow_beneath,
            ..
        } = self.values_at_mut(above)
        {
            *domain_predicate = stated;
            *keys_follow_beneath = KeysFollow::DoesNot;
        }
    }

    /// What this collection level states complete where its keys follow the level beneath, `None`
    /// where they do not, in which case its `domain_predicate` is its statement. A merge whose
    /// level does not follow writes a following side's statement into the merged predicate with
    /// this ([`merged_follow`]), so the merge unites the sides' statements whether a side spells
    /// its statement in the flag or in its predicate.
    fn stated_through_flag(&self) -> Option<Predicate> {
        matches!(
            self,
            Tile::DataFunction {
                keys_follow_beneath: KeysFollow::Follows,
                ..
            }
        )
        .then(|| self.level_statement())
    }

    /// The keys this collection level states complete: its `domain_predicate`, and every key
    /// where the level's keys follow the level beneath (`keys_follow_beneath`) and the level
    /// beneath states every key under every path complete
    /// (`src/interpreter/design-operators.md`, "Keys that follow the level beneath").
    ///
    /// # Panics
    ///
    /// When the tile is no collection.
    pub(crate) fn level_statement(&self) -> Predicate {
        let Tile::DataFunction {
            codomain,
            domain_predicate,
            keys_follow_beneath,
            ..
        } = self
        else {
            panic!("level_statement reads a collection: {self:?}")
        };
        let beneath_whole = *keys_follow_beneath == KeysFollow::Follows
            && matches!(&**codomain, Tile::DataFunction { .. })
            && codomain.level_statement().is_true();
        match beneath_whole {
            true => Predicate::True,
            false => domain_predicate.clone(),
        }
    }

    /// Write each collection level's [`level_statement`](Self::level_statement) into its
    /// `domain_predicate`, beneath first, in every field of a record and every arm of a variant: a
    /// cut narrows statements to the region it keeps, which would leave a level beneath that no
    /// longer states every path, and the level above would lose what it stated through the flag.
    pub(crate) fn state_derived(&mut self) {
        match self {
            Tile::DataFunction { codomain, .. } => {
                codomain.state_derived();
                let stated = self.level_statement();
                if let Tile::DataFunction {
                    domain_predicate, ..
                } = self
                {
                    *domain_predicate = stated;
                }
            }
            Tile::Record { fields, .. } => fields.values_mut().for_each(Tile::state_derived),
            Tile::Union(arms) => {
                for (_, arm) in arms.iter_mut() {
                    arm.tile.state_derived();
                }
            }
            _ => {}
        }
    }

    /// Which paths through `level` are complete, over whole paths: those `level` calls
    /// complete, and every path beneath a key some level above it calls complete.
    ///
    /// Completeness is downward-closed (`src/interpreter/design-operators.md`, "Curry
    /// levels"), so what `level` states on its own is not all that is complete there: a
    /// producer may say it once, at the outermost level that settles.
    pub(crate) fn completion_at(&self, level: CurryLevel) -> Predicate {
        self.completions_through(level, |_| {})
    }

    /// Visit each ancestor's completion in depth order and return the selected level's
    /// completion. Each statement is moved to its consumer after its child inherits it.
    pub(crate) fn completions_through(
        &self,
        level: CurryLevel,
        mut ancestor: impl FnMut(Predicate),
    ) -> Predicate {
        let mut node = self;
        let mut complete = node.level_statement();
        for _ in 0..level.index() {
            let Tile::DataFunction { codomain, .. } = node else {
                panic!("{level} of {self:?} has no level there")
            };
            node = codomain;
            let next = complete.descend(1).union(&node.level_statement());
            ancestor(complete);
            complete = next;
        }
        complete
    }

    /// Qualify what this one-row collection's codomain states by the keys it holds.
    ///
    /// A codomain built as a column over this tile's keys ([`crate::interpreter::tile_operators`]'s
    /// `stored_value_tile`, say) states its groups' completeness without knowing the
    /// keys its rows stand under, so an unqualified statement there reads as one about
    /// every key. Qualifying it by the keys held ([`Predicate::qualified_by`]) says what the
    /// column meant.
    ///
    /// `tiling` is the tile's own.
    pub(crate) fn qualify_codomain_by_keys(&mut self, tiling: &Tiling) {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = self
        else {
            return;
        };
        debug_assert_eq!(
            row_starts.len(),
            1,
            "qualifying by keys reads them as whole paths, so the collection is one row with no \
             level above: {self:?}"
        );
        codomain.qualify_under_rows(&std::cell::LazyCell::new(|| {
            Predicate::from_column_value_in(domain, tiling.level().0)
        }));
    }

    /// Restate nested completion under the rows that supplied this column. Several
    /// columns from the same read can share the rows. A flat value or an empty
    /// statement never forces their construction.
    pub(crate) fn qualify_under_rows(
        &mut self,
        rows: &std::cell::LazyCell<Predicate, impl FnOnce() -> Predicate>,
    ) {
        self.map_level_predicates(&mut |depth, stated| {
            if stated.is_false() {
                Predicate::False
            } else {
                stated.qualified_by(rows, depth)
            }
        });
    }

    /// Replace every collection level's `domain_predicate` along this chain, outermost
    /// first, with `f(depth, predicate)`: what an operator does when it restates a collection
    /// over different paths ([`Predicate::within`], [`Predicate::beneath`]).
    pub(crate) fn map_level_predicates(
        &mut self,
        f: &mut dyn FnMut(usize, &Predicate) -> Predicate,
    ) {
        fn walk(tile: &mut Tile, depth: usize, f: &mut dyn FnMut(usize, &Predicate) -> Predicate) {
            match tile {
                Tile::DataFunction {
                    codomain,
                    domain_predicate,
                    ..
                } => {
                    *domain_predicate = f(depth, domain_predicate);
                    walk(codomain, depth + 1, f);
                }
                // A record of tiles stands over the same rows, so a collection in one of its
                // fields is a level at the same depth as the record.
                Tile::Record { fields, .. } => {
                    for field in fields.values_mut() {
                        walk(field, depth, f);
                    }
                }
                // A union's arms stand over its rows as a record's fields do.
                Tile::Union(arms) => {
                    for (_, arm) in arms.iter_mut() {
                        walk(&mut arm.tile, depth, f);
                    }
                }
                _ => {}
            }
        }
        walk(self, 0, f);
    }

    /// How many keys this level holds in total, across every row of it.
    fn level_width(&self) -> usize {
        match self {
            Tile::DataFunction { domain, .. } => domain.len(),
            _ => 0,
        }
    }

    /// [`Self::deepest_values`], to write through.
    pub fn deepest_values_mut(&mut self) -> &mut Tile {
        match self {
            Tile::DataFunction { codomain, .. } => codomain.deepest_values_mut(),
            other => other,
        }
    }

    /// The depth of this chain's innermost collection: the last before its elements.
    ///
    /// `None` where there is no collection at all. [`Self::values_at`] takes this depth and
    /// [`Self::row_paths_at`] the key path of every row that level stands over, which is
    /// how an operator acting on a chain's elements finds its work.
    ///
    /// A record ends the chain ([`Self::holds_a_level`]).
    pub fn innermost_depth(&self) -> Option<usize> {
        let Tile::DataFunction { codomain, .. } = self else {
            return None;
        };
        Some(codomain.innermost_depth().map_or(0, |below| below + 1))
    }

    /// The innermost collection of this chain ([`Self::innermost_depth`]), to write through.
    pub fn innermost_level_mut(&mut self) -> Option<&mut Tile> {
        let depth = self.innermost_depth()?;
        Some(self.values_at_mut(CurryLevel::new(depth)))
    }

    /// The key path of every row at `depth`, outermost key first.
    ///
    /// Depth 0 is the whole value: one row, whose path is empty. Each level down extends
    /// its row's path by that level's key, so the rows at `depth` are the keys at
    /// `depth - 1` and an element's path names it uniquely.
    pub fn row_paths_at(&self, depth: usize) -> Vec<Vec<Value>> {
        let mut paths = vec![Vec::new()];
        let mut node = self;
        for _ in 0..depth {
            paths = node.key_paths(&paths);
            let Tile::DataFunction { codomain, .. } = node else {
                panic!("no level {depth} in {self:?}")
            };
            node = codomain;
        }
        paths
    }

    /// Each level's `(row_starts, domain)`, outermost first: the chain's skeleton, without
    /// the values under it. Two collections carrying the same data over the same keys agree
    /// here whatever their predicates say.
    ///
    /// A record ends the chain ([`Self::holds_a_level`]), so a caller comparing skeletons
    /// compares the levels the two tiles share above their values.
    pub fn key_levels(&self) -> Vec<(&[RowIndex], &Tile)> {
        let mut levels = Vec::new();
        let mut node = self;
        while let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = node
        {
            levels.push((row_starts.as_slice(), domain.as_ref()));
            node = codomain;
        }
        levels
    }

    /// How many values this tile holds: every key of every level and every cell beneath
    /// them, a record's fields each counted, and a store's changelog entries, decided
    /// positions, seeds and frontier.
    pub fn cell_count(&self) -> usize {
        match self {
            Tile::Scalar(cv) => cv.len(),
            Tile::Record { fields, .. } => fields.values().map(Tile::cell_count).sum(),
            Tile::Union(arms) => arms.values().map(|arm| arm.tile.cell_count()).sum(),
            Tile::DataFunction {
                domain, codomain, ..
            } => domain.len() + codomain.cell_count(),
            Tile::Aggregation { accumulator, .. } => accumulator.cell_count(),
            Tile::Store {
                state,
                seed,
                decided,
                frontier,
                ..
            } => {
                state.cell_count()
                    + seed.cell_count()
                    + decided.cell_count()
                    + frontier.cell_count()
            }
        }
    }

    /// The rows this tile stands over, as it carries them.
    pub fn rows(&self) -> usize {
        match self {
            Tile::Scalar(cv) => cv.len(),
            Tile::Record { fields, absent } => record_rows(fields, absent),
            Tile::Union(arms) => union_rows(arms),
            Tile::DataFunction { row_starts, .. } => row_starts.len(),
            Tile::Aggregation { accumulator, .. } => accumulator.rows(),
            Tile::Store { frontier, .. } => frontier.rows(),
        }
    }

    /// A store key's changelog: the commit ticks that wrote it, ascending, against the
    /// values written there. `None` for a key outside its key space.
    ///
    /// This and [`Self::store_keys`] are the only way into a store's state, so the record
    /// of collections it is encoded as stays this module's business — a reader folds the
    /// changelog ([`store_value_at`](crate::interpreter::commit_operator::store_value_at)
    /// and its neighbours) rather than indexing a tick.
    pub fn store_changelog(&self, key: &str) -> Option<(&Tile, &Tile)> {
        match self.store_state().get(key)? {
            Tile::DataFunction {
                domain, codomain, ..
            } => Some((domain, codomain)),
            other => unreachable!("a store key's changelog is a collection; got {other:?}"),
        }
    }

    /// A store key's seed — its value before any change — as the one-entry column it
    /// is held in. `None` for a tile that is not a store, for a key outside its key
    /// space, and for a key the seed omits (whose value is unknown until its first
    /// change).
    pub fn store_seed(&self, key: &str) -> Option<&Tile> {
        let Tile::Store { seed, .. } = self else {
            return None;
        };
        let Tile::Record { fields: keys, .. } = &**seed else {
            unreachable!("a store's seed is a per-key record; got {seed:?}")
        };
        let column = keys.get(key)?;
        debug_assert!(
            column.is_complete_column(),
            "a store seed holds materialized cells"
        );
        (!column.is_empty()).then_some(column)
    }

    /// A store's key space — the mutable variables and reply taps it holds, which is
    /// static and so complete whether or not a key has been written.
    pub fn store_keys(&self) -> impl Iterator<Item = &SmolStr> {
        self.store_state().keys()
    }

    /// The per-key changelogs of a store.
    fn store_state(&self) -> &HashMap<SmolStr, Tile> {
        let Tile::Store { state, .. } = self else {
            panic!("a store's state is read off a store: {self:?}")
        };
        match &**state {
            Tile::Record { fields: keys, .. } => keys,
            other => {
                unreachable!("a store's state is a record of per-key changelogs; got {other:?}")
            }
        }
    }

    /// The arm of this union carrying `row`, with the row's slot in that arm's tile; `None` for
    /// a tile that is not a union, or a row it does not stand over.
    pub fn union_arm_at(&self, row: usize) -> Option<(&crate::ccl::FieldKey, &UnionArm, usize)> {
        let Tile::Union(arms) = self else {
            return None;
        };
        arms.iter().find_map(|(tag, arm)| {
            arm.rows
                .binary_search(&row)
                .ok()
                .map(|slot| (tag, arm, slot))
        })
    }

    /// Whether this tile is the keyed-data representation, the test an operator makes when
    /// it walks a chain of levels.
    pub fn is_data_function(&self) -> bool {
        matches!(self, Tile::DataFunction { .. })
    }

    /// Whether this is a plain value, a scalar or a record of plain values, that holds its cells
    /// at each of `rows` rows. A plain value's cells are final once held. A column that has not
    /// arrived is empty ([`validate_tile`]), so a scalar or a record field with an empty column
    /// holds no cell yet. A field whose cells at some rows were released (`absent`) holds a cell
    /// at each of the others. An aggregation and a store carry a completeness of their own, and a
    /// collection holds a level. A variant tile holds a collection in some payload
    /// ([`Tile::Union`]), so it is no plain value.
    fn holds_plain_values(&self, rows: usize) -> bool {
        match self {
            cv @ Tile::Scalar(_) => rows == 0 || !cv.is_empty(),
            Tile::Record { fields, absent } => fields.iter().all(|(name, field)| {
                let released = absent.get(name).map_or(0, BitSet::len);
                field.holds_plain_values(rows.saturating_sub(released))
            }),
            Tile::DataFunction { .. }
            | Tile::Union(_)
            | Tile::Aggregation { .. }
            | Tile::Store { .. } => false,
        }
    }

    /// Whether a level sits here, or inside a record here.
    ///
    /// A [`Self::Record`] is one sub-tile per field over the *same* rows, so it introduces
    /// no dimension of its own and a collection inside one is a level of whatever holds the
    /// record. A [`Self::Aggregation`] and a [`Self::Store`] carry their own completeness,
    /// so what they hold is answered by their own guard rather than by descending into it.
    ///
    /// Two questions about a codomain read alike and differ at a record. Whether the chain
    /// continues is [`Self::is_data_function`], which a record answers no to: the record is the
    /// element the chain ends at, so `MapAggregate` over `𝐾 ⤇ 𝐽 ⤇ {a: Int, b: (𝐿 ⤇ Int)}`
    /// folds `𝐽`'s records and `𝐿` sits inside the element it folds. Whether what this holds
    /// can still grow is this one, and a record answers yes for its fields. Guards, the
    /// merge's key matching, and an operator putting a value into a column ask this one, a
    /// column having nowhere to put a level. The chain walks ([`Self::deepest_values`],
    /// [`Self::innermost_depth`], [`Self::key_levels`]) ask the first.
    pub fn holds_a_level(&self) -> bool {
        match self {
            Tile::DataFunction { .. } => true,
            Tile::Record { fields, .. } => fields.values().any(Tile::holds_a_level),
            Tile::Union(arms) => arms.values().any(|arm| arm.tile.holds_a_level()),
            Tile::Scalar(_) | Tile::Aggregation { .. } | Tile::Store { .. } => false,
        }
    }

    /// The key path of every key of this collection, each extending its row's path.
    ///
    /// `row_paths` holds one path per row, so the result — one path per key — is the
    /// `row_paths` of whatever collection sits in `codomain`. A key repeats across its
    /// siblings' groups, so below the top level only the whole path identifies an element.
    pub fn key_paths(&self, row_paths: &[Vec<Value>]) -> Vec<Vec<Value>> {
        let Tile::DataFunction { domain, .. } = self else {
            panic!("key_paths is a collection's: {self:?}")
        };
        let mut paths = Vec::with_capacity(domain.len());
        for (row, path) in row_paths.iter().enumerate() {
            let (start, end) = self.row_run(row);
            paths.extend((start..end).map(|key| {
                let mut extended = path.clone();
                extended.push(domain.index_at(key));
                extended
            }));
        }
        paths
    }

    /// The flat index of each row of the level beneath `enclosing`, by the path reaching it.
    ///
    /// How a row of one tile is found in another holding the same levels. Two operands
    /// pulled from their own branches need not hold the same rows, nor hold them at the
    /// same positions, so a row index read off one names an unrelated row of the other.
    pub fn rows_by_path(&self, enclosing: CurryLevel) -> HashMap<Vec<Value>, usize> {
        self.paths_at(enclosing)
            .into_iter()
            .enumerate()
            .map(|(row, path)| (path, row))
            .collect()
    }

    /// The key path of every key of `level`, each extending its row's path.
    ///
    /// [`key_paths`](Self::key_paths) applied down the chain from the outermost level. A
    /// key repeats across its siblings' groups, so beneath a standing level only the whole
    /// path names an element — which is what two collections have to agree on before
    /// anything pairs them row for row.
    pub fn paths_at(&self, level: CurryLevel) -> Vec<Vec<Value>> {
        self.row_paths_at(level.index() + 1)
    }

    /// The predicate admitting exactly the nodes of `level`: the union of [`Predicate::exactly_in`]
    /// over [`paths_at`](Self::paths_at).
    ///
    /// The nodes of a level are, for each row of the level above, that row's path qualifying the
    /// row's run of keys. It builds one arm per row from the row's slice of the domain column,
    /// where the union of [`Predicate::exactly_in`] builds one per key. At the outermost level
    /// there is one row with the empty path, and the predicate is the one over the whole domain
    /// column.
    ///
    /// `tiling` is the tile's own.
    pub fn paths_predicate(&self, level: CurryLevel, tiling: &Tiling) -> Predicate {
        self.paths_predicate_where(level, None, tiling)
    }

    /// [`Self::paths_predicate`] over the keys of `level` that `keep` selects, one flag per key,
    /// or over every key where `keep` is `None`.
    fn paths_predicate_where(
        &self,
        level: CurryLevel,
        keep: Option<&[bool]>,
        tiling: &Tiling,
    ) -> Predicate {
        let levels = tiling.level_domains();
        self.values_at(level).paths_predicate_under(
            &self.row_paths_at(level.index()),
            keep,
            levels[level.index()],
            &levels[..level.index()],
        )
    }

    /// The paths of this collection's keys that `keep` selects, its rows reached by `row_paths`
    /// through levels whose domains are `levels`. `key_extent` is this collection's key extent.
    fn paths_predicate_under(
        &self,
        row_paths: &[Vec<Value>],
        keep: Option<&[bool]>,
        key_extent: &Extent,
        levels: &[&Extent],
    ) -> Predicate {
        let Tile::DataFunction { domain, .. } = self else {
            panic!("paths_predicate is a collection's: {self:?}")
        };
        Predicate::union_all(
            row_paths
                .iter()
                .enumerate()
                .filter_map(|(row, path)| {
                    let (start, end) = self.row_run(row);
                    let keys = match keep {
                        None if (start, end) == (0, domain.len()) => {
                            Predicate::from_column_value_in(domain, key_extent)
                        }
                        None => Predicate::from_column_value_in(
                            &domain.select_indices(start..end, end - start),
                            key_extent,
                        ),
                        Some(keep) => {
                            let kept: Vec<usize> = (start..end).filter(|&k| keep[k]).collect();
                            if kept.is_empty() {
                                return None;
                            }
                            Predicate::from_column_value_in(
                                &domain.select_indices(kept.iter().copied(), kept.len()),
                                key_extent,
                            )
                        }
                    };
                    Some(Predicate::qualified(
                        Predicate::exactly_in(path, levels),
                        keys,
                    ))
                })
                .collect(),
        )
    }

    /// Keep only the keys whose path `keep` admits, at every level down to and including
    /// `level`.
    ///
    /// Top-down, because a key the level above dropped takes its whole group with it: each
    /// level's mask is read against the survivors of the one above, and a prefix of a kept
    /// path is itself kept.
    pub fn retain_paths(&mut self, level: CurryLevel, keep: &dyn Fn(&[Value]) -> bool) {
        self.retain_paths_under(level.index(), vec![Vec::new()], keep);
    }

    pub(super) fn retain_paths_under(
        &mut self,
        depth: usize,
        row_paths: Vec<Vec<Value>>,
        keep: &dyn Fn(&[Value]) -> bool,
    ) {
        let paths = self.key_paths(&row_paths);
        let mask: Vec<bool> = paths.iter().map(|p| keep(p)).collect();
        self.retain_keys(&mask);
        if depth == 0 {
            return;
        }
        let survivors: Vec<Vec<Value>> = paths
            .into_iter()
            .zip(mask.iter())
            .filter(|(_, kept)| **kept)
            .map(|(path, _)| path)
            .collect();
        let Tile::DataFunction { codomain, .. } = self else {
            unreachable!("retain_keys leaves the collection it filtered")
        };
        codomain.retain_paths_under(depth - 1, survivors, keep);
    }

    /// A level appended beneath level `at`, in place of the values `at` holds, for groups
    /// that may still gain keys: `level` builds it from those values, as in
    /// [`append_level`](Self::append_level), and level `at`'s `domain_predicate` is left as the
    /// caller stated it. The new level states `stated`, the keys the caller knows its groups
    /// will gain no more of, over the paths from level `at`. A later tile adding to a group
    /// re-states its key, which [`Tile::merge`] merges into the group.
    ///
    /// Beneath a stated level rather than the innermost one, because the values there may be
    /// collections of their own: pairing a row whose value is a collection puts the new level
    /// between the row and that collection.
    ///
    /// # Panics
    ///
    /// When `level` builds a level that names complete keys or has removed any: what the level
    /// states is `stated`.
    pub fn append_open_level_beneath(
        mut self,
        at: CurryLevel,
        stated: Predicate,
        level: impl FnOnce(Tile) -> Tile,
    ) -> Tile {
        let slot = self.values_at_mut(CurryLevel::new(at.index() + 1));
        let mut built = level(std::mem::replace(slot, Tile::record(HashMap::new())));
        let Tile::DataFunction {
            domain_predicate,
            deleted,
            ..
        } = &mut built
        else {
            panic!("an appended level is a collection: {built:?}")
        };
        assert!(
            domain_predicate.is_false() && deleted.is_empty(),
            "an appended level is built naming no complete keys and having removed nothing: \
             {domain_predicate:?}, {deleted:?}"
        );
        *domain_predicate = stated;
        *slot = built;
        self
    }

    /// This collection with `level` appended below its innermost one.
    ///
    /// `level` builds that level out of the values the tile arrives with, which is the data
    /// the new level is made of: a pairing repeats each row's value across the group it
    /// opens, and a column of collection values holds each row's own keys. The values are
    /// replaced rather than kept, because the arriving ones carry an entry per key of what
    /// is now the level above and the new ones carry an entry per key of the level below.
    ///
    /// An operator that appends a level is closed under its own output — a collection is
    /// the base case and each append gives another — which is what lets correlated
    /// comprehensions nest to any depth.
    ///
    /// **Every group the level names is whole**, so the **innermost** level's
    /// `domain_predicate` gains each key present: the new level sits beneath it, so each key
    /// is final together with the group opened under it, unioned with the region the arriving
    /// tile already called final. A caller whose groups may still gain keys appends with
    /// [`append_open_level_beneath`](Self::append_open_level_beneath) instead, which states what
    /// the caller states.
    /// The levels above keep their own predicates: a row of one of them is complete once the
    /// level beneath it will gain no more keys, which appending says nothing about.
    ///
    /// `tiling` is the arriving tile's own.
    pub fn append_level(mut self, level: impl FnOnce(Tile) -> Tile, tiling: &Tiling) -> Tile {
        assert!(
            self.is_data_function(),
            "append_level expects a collection tile, got {self:?}"
        );
        // The keys present are complete, the level appended beneath each arriving whole.
        // Beneath standing levels a key is named by its path: a key value alone would say
        // the same under every enclosing row, including rows this tile has not reached.
        let depth = self
            .innermost_depth()
            .unwrap_or_else(|| unreachable!("a collection chain has an innermost level"));
        let present = self.paths_predicate(CurryLevel::new(depth), tiling);
        let Some(Tile::DataFunction {
            domain_predicate, ..
        }) = self.innermost_level_mut()
        else {
            unreachable!("a collection chain has an innermost level")
        };
        *domain_predicate = domain_predicate.union(&present);
        let slot = self.deepest_values_mut();
        let built = level(std::mem::replace(slot, Tile::record(HashMap::new())));
        // The appended level states nothing complete and has removed nothing: terminality
        // rides the outermost `domain_predicate` updated above, and a level that has just
        // been built cannot have had a key taken from it.
        assert!(
            matches!(
                &built,
                Tile::DataFunction { domain_predicate: Predicate::False, deleted, .. }
                    if deleted.is_empty()
            ),
            "an appended level names no complete keys and has removed nothing: {built:?}"
        );
        *slot = built;
        self
    }

    /// The guard naming what this tile holds, standing over rows at `row_paths`, and the keys
    /// each level states complete under each of those rows.
    ///
    /// What [`Self::to_guard`] answers for a whole tile includes its `domain_predicate`: a key
    /// the producer states complete is releasable even before it arrives, and one it states
    /// absent never arrives. A [`FunctionGuard::Codomain`] arm is read against every row of the
    /// values it wraps, so a key it names bare would be released under every row, including a
    /// row that has not received it yet. Every key is named here by its whole path: a held key,
    /// and a key the row's own statement calls complete ([`stated_keys`](Self::stated_keys)).
    ///
    /// `tiling` is this tile's own, and `levels` the domains the paths run through, outermost
    /// first.
    fn held_guard(
        &self,
        row_paths: &[Vec<Value>],
        tiling: &Tiling,
        levels: &[&Extent],
    ) -> TileGuard {
        match self {
            // Field releases name their enclosing paths. A packed field contributes only
            // the rows where its value is present and independently complete.
            Tile::Record { fields, absent } => TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        let field_tiling = tiling.field(name);
                        let held = match field {
                            Tile::Union(_) => field.held_guard(
                                &pack(row_paths, absent.get(name)),
                                field_tiling,
                                levels,
                            ),
                            _ if field.holds_a_level() => {
                                field.held_guard(row_paths, field_tiling, levels)
                            }
                            Tile::Record { .. } => {
                                field.held_guard(row_paths, field_tiling, levels)
                            }
                            _ if field.is_row_field() && field.rows() != 0 => {
                                let at = cell_positions(
                                    row_paths.len(),
                                    &absent.get(name).cloned().unwrap_or_default(),
                                );
                                let paths = Predicate::union_all(
                                    at.iter()
                                        .enumerate()
                                        .filter_map(|(row, physical)| {
                                            let i = (*physical)?;
                                            field.finished_field_at(i).then(|| {
                                                Predicate::exactly_in(&row_paths[row], levels)
                                            })
                                        })
                                        .collect(),
                                );
                                let selected = Predicate::qualified(paths, Predicate::True);
                                match field {
                                    Tile::Scalar(_) => TileGuard::Scalar(selected),
                                    Tile::Aggregation { .. } => TileGuard::Aggregation(selected),
                                    Tile::Store { .. } => {
                                        TileGuard::Function(FunctionGuard::Domain(selected))
                                    }
                                    _ => unreachable!(),
                                }
                            }
                            _ => empty_guard_of(field),
                        };
                        (name.clone(), held)
                    })
                    .collect(),
            ),
            // Each arm names what it holds at its own rows, as a record's field does, and the
            // rows other tags carry whole, which it will never hold anything at
            // ([`Tile::to_guard`]).
            Tile::Union(arms) => {
                let slots = union_slots(arms);
                TileGuard::Union(arms.map(|tag, arm| {
                    let own: Vec<Vec<Value>> =
                        arm.rows.iter().map(|&r| row_path(row_paths, r)).collect();
                    let elsewhere: Vec<Vec<Value>> = (0..slots.len())
                        .filter(|r| arm.rows.binary_search(r).is_err())
                        .map(|r| row_path(row_paths, r))
                        .collect();
                    let arm_tiling = tiling.arm(tag);
                    let held = match &arm.tile {
                        tile if tile.holds_a_level() => tile.held_guard(&own, arm_tiling, levels),
                        Tile::Record { .. } => arm.tile.held_guard(&own, arm_tiling, levels),
                        cells @ Tile::Scalar(_) if !cells.is_empty() => {
                            TileGuard::Scalar(Predicate::qualified(
                                Predicate::union_all(
                                    own.iter()
                                        .map(|path| Predicate::exactly_in(path, levels))
                                        .collect(),
                                ),
                                Predicate::True,
                            ))
                        }
                        other => empty_guard_of(other),
                    };
                    held.union(&whole_beneath(&arm.tile, &elsewhere, levels))
                }))
            }
            // A key whose value is a **scalar** is held whole as soon as it is there, so
            // every key present is named. A key whose value still holds a level may be
            // growing, and only this level's `domain_predicate` says which will not. A key it
            // calls complete is named by its whole path, which releases that key and
            // everything under it at the row holding it and nowhere else. An open key is
            // not named: claiming it whole would release a key still filling, and the row
            // that later fills it would never get to deliver. What an open key holds is
            // named one step in.
            Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } => {
                let (key_extent, values) = tiling.level();
                if codomain.whole_at_every_key(domain.len()) {
                    return TileGuard::Function(FunctionGuard::Domain(
                        self.unstated_held_keys(row_paths, key_extent, levels)
                            .union(&self.stated_keys(row_paths, levels)),
                    ));
                }
                let beneath_levels = [levels, &[key_extent]].concat();
                let key_paths = self.key_paths(row_paths);
                let complete = (0..key_paths.len())
                    .map(|key| domain_predicate.contains_path(&key_paths[key]))
                    .collect::<Vec<bool>>();
                let complete_keys = key_paths
                    .iter()
                    .enumerate()
                    .filter(|(key, _)| complete[*key])
                    .map(|(_, path)| Predicate::exactly_in(path, &beneath_levels));
                let whole = std::iter::once(self.stated_keys(row_paths, levels))
                    .chain(complete_keys)
                    .collect();
                let mut open_values = (**codomain).clone();
                open_values.retain_rows(
                    &(0..key_paths.len())
                        .map(|key| !complete[key])
                        .collect::<Vec<bool>>(),
                );
                let open_paths: Vec<Vec<Value>> = key_paths
                    .into_iter()
                    .enumerate()
                    .filter(|(key, _)| !complete[*key])
                    .map(|(_, path)| path)
                    .collect();
                TileGuard::flatten_or(vec![
                    TileGuard::Function(FunctionGuard::Domain(whole)),
                    TileGuard::Function(FunctionGuard::Codomain(Box::new(open_values.held_guard(
                        &open_paths,
                        values,
                        &beneath_levels,
                    )))),
                ])
            }
            other => other.to_guard(tiling),
        }
    }

    /// The statements of this tile, the codomain of a collection whose keys stand one level above
    /// `level`, as a codomain guard at that collection's position ([`statements_guard`]). It
    /// reaches the rows the tile holds no key of, which the guard of the held keys does not name
    /// (`src/interpreter/design-operators.md`, "The release contract"). `to_guard` names it once,
    /// at the root, so it covers every level.
    ///
    /// [`statements_guard`]: Self::statements_guard
    fn stated_by_path(&self, level: usize) -> TileGuard {
        let stated = self.statements_guard(level);
        match stated.is_empty() {
            true => TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
            false => TileGuard::Function(FunctionGuard::Codomain(Box::new(stated))),
        }
    }

    /// Every statement this tile carries, as a guard at its own position, where it stands at
    /// `level` of the tile: a collection's [`level_statement`](Self::level_statement), and beneath
    /// it its codomain's, at every depth and in every field of a record. A part qualified by whole
    /// paths states keys complete under the rows it names and no other; a part unqualified at a
    /// level above states them under every row there, those not yet delivered included, so the
    /// guard names it there too.
    pub(crate) fn statements_guard(&self, level: usize) -> TileGuard {
        match self {
            Tile::DataFunction { codomain, .. } => {
                let complete = self.level_statement();
                debug_assert!(
                    super::projection::qualifying_levels(&complete) <= level,
                    "a statement at level {level} names a path through at most {level} levels \
                     above: {complete:?}"
                );
                let own = TileGuard::Function(FunctionGuard::Domain(complete));
                let beneath = codomain.statements_guard(level + 1);
                match beneath.is_empty() {
                    true => own,
                    false => TileGuard::flatten_or(vec![
                        own,
                        TileGuard::Function(FunctionGuard::Codomain(Box::new(beneath))),
                    ]),
                }
            }
            Tile::Record { fields, .. } => TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| (name.clone(), field.statements_guard(level)))
                    .collect(),
            ),
            other => empty_guard_of(other),
        }
    }

    /// The keys this collection's `domain_predicate` calls complete under the rows at
    /// `row_paths`, each beneath the path of its row ([`Predicate::within`]). Such a key is whole
    /// where it is held and never arrives where it is not, so it is releasable at that row and
    /// no other.
    ///
    /// Rows stated alike are named together, as
    /// [`unstated_held_keys`](Self::unstated_held_keys) names rows holding alike.
    fn stated_keys(&self, row_paths: &[Vec<Value>], levels: &[&Extent]) -> Predicate {
        let Tile::DataFunction { .. } = self else {
            panic!("stated_keys is a collection's: {self:?}")
        };
        let complete = self.level_statement();
        let domain_predicate = &complete;
        let mut groups: Vec<(Predicate, Vec<usize>)> = Vec::new();
        for (row, path) in row_paths.iter().enumerate() {
            let stated = domain_predicate.within(path, 0);
            if stated.is_false() {
                continue;
            }
            match groups.iter_mut().find(|(alike, _)| *alike == stated) {
                Some((_, rows)) => rows.push(row),
                None => groups.push((stated, vec![row])),
            }
        }
        Predicate::union_all(
            groups
                .into_iter()
                .map(|(stated, rows)| {
                    let rows = Predicate::union_all(
                        rows.iter()
                            .map(|&row| Predicate::exactly_in(&row_paths[row], levels))
                            .collect(),
                    );
                    Predicate::qualified(rows, stated)
                })
                .collect(),
        )
    }

    /// State complete each key the innermost collection level holds where its values are plain
    /// and their cells are held ([`Tile::holds_plain_values`]). Under the release contract a
    /// plain value is complete once held. An operator whose rows read only such a value calls it
    /// where its input's row statement also covers values it does not read, as a field selector
    /// over a record whose other field still grows (`src/interpreter/design-operators.md`, "The
    /// completeness contract"). It states nothing where the values beneath the innermost level
    /// are not plain, as a record holding a level, an aggregation or a store. It also states
    /// nothing where a column of those values has not arrived: a key stated complete gains nothing
    /// further, so its missing cell would never arrive.
    ///
    /// A tile valid before the call is valid after it ([`validate_tile`]).
    pub(crate) fn state_held_values_complete(&mut self, tiling: &Tiling) {
        let was_valid = cfg!(debug_assertions) && validate_tile(self);
        self.state_held_values_under(&[Vec::new()], tiling, &[]);
        debug_assert!(
            !was_valid || validate_tile(self),
            "stating held plain values complete keeps a valid tile valid: every key it states \
             holds its cells, {self:?}"
        );
    }

    /// As above, retaining the enclosing paths of a collection in a record field.
    fn state_held_values_under(
        &mut self,
        row_paths: &[Vec<Value>],
        tiling: &Tiling,
        levels: &[&Extent],
    ) {
        let Tile::DataFunction {
            domain, codomain, ..
        } = &*self
        else {
            return;
        };
        let (key_extent, values) = tiling.level();
        if matches!(**codomain, Tile::DataFunction { .. }) {
            let paths = self.key_paths(row_paths);
            if let Tile::DataFunction { codomain, .. } = self {
                codomain.state_held_values_under(&paths, values, &[levels, &[key_extent]].concat());
            }
            return;
        }
        if !codomain.holds_plain_values(domain.len()) {
            return;
        }
        let held = self.unstated_held_keys(row_paths, key_extent, levels);
        if let Tile::DataFunction {
            domain_predicate, ..
        } = self
        {
            *domain_predicate = domain_predicate.union(&held);
        }
    }

    /// The held keys outside this collection's completion statement, qualified by their rows.
    ///
    /// Rows holding the same keys are named together, in the order the first of them
    /// appears, so a column whose rows hold alike costs one arm however many rows it has
    /// and the region is spelled the same way each time.
    ///
    /// `domain` is this collection's key extent, and `levels` the domains the paths run through,
    /// outermost first.
    fn unstated_held_keys(
        &self,
        row_paths: &[Vec<Value>],
        domain: &Extent,
        levels: &[&Extent],
    ) -> Predicate {
        self.unstated_held_keys_by(
            row_paths.len(),
            |stated, row| stated.within(&row_paths[row], 0),
            |rows| {
                Predicate::union_all(
                    rows.iter()
                        .map(|&i| Predicate::exactly_in(&row_paths[i], levels))
                        .collect(),
                )
            },
            domain,
        )
    }

    /// [`unstated_held_keys`](Self::unstated_held_keys), reading each row's completion with
    /// `complete_at` and naming a group of rows with `selected_rows`. `key_extent` is this
    /// collection's key extent.
    fn unstated_held_keys_by(
        &self,
        row_count: usize,
        complete_at: impl Fn(&Predicate, usize) -> Predicate,
        selected_rows: impl Fn(&[usize]) -> Predicate,
        key_extent: &Extent,
    ) -> Predicate {
        let Tile::DataFunction { domain, .. } = self else {
            panic!("unstated_held_keys is a collection's: {self:?}")
        };
        let stated = self.level_statement();
        let mut group_of: HashMap<Vec<Value>, usize> = HashMap::new();
        let mut groups: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
        for row in 0..row_count {
            let complete = complete_at(&stated, row);
            if complete.is_true() {
                continue;
            }
            let (start, end) = self.row_run(row);
            // stated_keys supplies completed members. Only the remainder needs a held-key
            // region, so a broad statement never expands into one qualified region per group.
            let indices: Vec<usize> = (start..end)
                .filter(|&key| complete.is_false() || !complete.contains(&domain.index_at(key)))
                .collect();
            if !indices.is_empty() {
                let keys = indices.iter().map(|&key| domain.index_at(key)).collect();
                let group = *group_of.entry(keys).or_insert_with(|| {
                    groups.push((indices, Vec::new()));
                    groups.len() - 1
                });
                groups[group].1.push(row);
            }
        }
        Predicate::union_all(
            groups
                .into_iter()
                .map(|(indices, rows)| {
                    let keys = Predicate::from_column_value_in(
                        &domain.select_indices(indices.iter().copied(), indices.len()),
                        key_extent,
                    );
                    let rows = selected_rows(&rows);
                    Predicate::qualified(rows, keys)
                })
                .collect(),
        )
    }

    /// The region this tile makes releasable, where it is a prefix ([`HeldPrefix`]), and `None`
    /// where it is not. `row_path` is the path reaching the tile's one row.
    ///
    /// A sequential drive delivers a prefix: the keys before the last are complete, and the
    /// last holds a run of its own. That is checkable rather than assumed. Every key before
    /// the last must be one the statement calls complete, and every key below the last must be
    /// held or called complete. The statement may also call keys above the last key held
    /// complete, which never arrive and so are releasable too: a statement that is itself a
    /// prefix moves the staircase's end to its greatest key, and any other one is an arm of its
    /// own beside the staircase. The staircase ends at the last key held where its value has no
    /// level, the statement calls it whole, or its group's statement calls every key complete,
    /// and otherwise continues into its group.
    ///
    /// `tiling` is this tile's own: the prefix's bounds are regions of its levels' domains.
    fn held_prefix(&self, row_path: &[Value], tiling: &Tiling) -> Option<HeldPrefix> {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            ..
        } = self
        else {
            return None;
        };
        debug_assert_eq!(
            row_starts.len(),
            1,
            "a held prefix reads one row: the root, or the one group retain_rows keeps"
        );
        // The row is a collection of its own, so its keys are read against the part of the
        // statement about it.
        let statement = match domain_predicate.qualifies() {
            true => Cow::Owned(domain_predicate.within(row_path, 0)),
            false => Cow::Borrowed(domain_predicate),
        };
        if statement.is_true() {
            return Some(HeldPrefix::Whole);
        }
        if !codomain.holds_a_level() && !codomain.whole_at_every_key(domain.len()) {
            return None;
        }
        // Every key the tile ever held counts, `deleted` included — the contract
        // [`to_guard`](Self::to_guard) reads by, a released key having been delivered and
        // so named. Skipping them would shorten the path and re-deliver what a consumer
        // already took.
        let last_index = domain.len().checked_sub(1)?;
        // Every key before the last has to be held whole, or what is held is no prefix. A scalar
        // under a key is whole as soon as it is there, and only a level needs the statement to say
        // so, the same rule `to_guard` states and reads keys by.
        if codomain.holds_a_level()
            && !(0..last_index).all(|i| statement.contains(&domain.index_at(i)))
        {
            return None;
        }
        let last_key = domain.index_at(last_index);
        let (key_extent, values) = tiling.level();
        // A prefix of a union domain names every tag of the domain (`Predicate::at_or_below_in`),
        // and a tile holds only the tags of the keys it has, so there is none to give.
        if matches!(last_key, Value::Union { .. }) {
            return None;
        }
        // The prefix names the row's keys by value, at or below the last key, while the last key
        // is last in storage order. A merge appends the keys each delivery brings, so the two
        // orders can differ, and a held key above the last key would be held and not named.
        let below = Predicate::below_in(last_key.clone(), key_extent);
        if (0..domain.len()).any(|i| {
            let key = domain.index_at(i);
            key != last_key && !below.contains(&key)
        }) {
            return None;
        }
        // The prefix names every key below the last key, held or not, so each one the row does
        // not hold has to be one that never arrives: the statement calls it complete. A held key
        // whose value is a scalar is whole already, so holding it is enough.
        let settled = match codomain.holds_a_level() {
            true => statement.subsumes(&below),
            false => statement
                .union(&Predicate::from_column_value_in(domain, key_extent))
                .subsumes(&below),
        };
        if !settled {
            return None;
        }
        // Keys the statement calls complete above the last key are releasable too. A statement
        // that is itself a prefix ends the staircase at its greatest key, which covers every key
        // held; any other one stays an arm of its own.
        let reaches_above =
            !Predicate::at_or_below_in(last_key.clone(), key_extent).subsumes(&statement);
        if reaches_above && let Some(top) = statement.as_at_or_below() {
            return Some(HeldPrefix::Staircase {
                path: vec![top],
                above: Vec::new(),
            });
        }
        // A last key the statement calls whole is released by its own key: the prefix of its
        // group would name less than the statement makes releasable.
        let mut held = if !codomain.holds_a_level() || statement.contains(&last_key) {
            HeldPrefix::Staircase {
                path: vec![last_key],
                above: Vec::new(),
            }
        } else {
            let mut group = (**codomain).clone();
            group.retain_rows(
                &(0..domain.len())
                    .map(|i| i == last_index)
                    .collect::<Vec<bool>>(),
            );
            let mut last_key_path = row_path.to_vec();
            last_key_path.push(last_key.clone());
            match group.held_prefix(&last_key_path, values)? {
                HeldPrefix::Whole => HeldPrefix::Staircase {
                    path: vec![last_key],
                    above: Vec::new(),
                },
                HeldPrefix::Staircase { mut path, above } => {
                    path.insert(0, last_key);
                    HeldPrefix::Staircase {
                        path,
                        above: above
                            .into_iter()
                            .map(|(level, keys)| (level + 1, keys))
                            .collect(),
                    }
                }
            }
        };
        if reaches_above && let HeldPrefix::Staircase { above, .. } = &mut held {
            above.push((0, statement.into_owned()));
        }
        Some(held)
    }

    /// The half-open run of `domain` belonging to row `row`.
    pub fn row_run(&self, row: usize) -> (usize, usize) {
        let Tile::DataFunction {
            row_starts, domain, ..
        } = self
        else {
            panic!("row_run is a collection's: {self:?}")
        };
        level_run(row_starts, row, domain.len())
    }

    /// Every row's half-open run of `domain`, in row order: [`Self::row_run`] for each row.
    pub fn row_runs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let Tile::DataFunction {
            row_starts, domain, ..
        } = self
        else {
            panic!("row_runs is a collection's: {self:?}")
        };
        let offsets = row_starts;
        (0..offsets.len()).map(move |row| level_run(offsets, row, domain.len()))
    }

    /// A guard naming exactly the rows [`compact`](Self::compact) removes from this tile, at
    /// every level, or `None` when it removes none.
    ///
    /// An operator that compacts its input and emits what is left releases this to the input,
    /// since no consumer of its output sees those rows, so no consumer's guard can name them.
    /// A row deleted beneath the top level is named by its key path, so the guard leaves the
    /// same key under its siblings alone.
    ///
    /// # Panics
    ///
    /// When the tile stands over several rows and removes one: its rows' paths lie above it,
    /// so no guard it can build names a key under one row and not the others. Also when an
    /// aggregate's accumulator holds a deleted row, which its own guard has no spelling for.
    ///
    /// `tiling` is the tile's own.
    pub fn deleted_keys_guard(&self, tiling: &Tiling) -> Option<TileGuard> {
        if !self.holds_deleted_rows() {
            return None;
        }
        assert_eq!(
            self.rows(),
            1,
            "compacting drops a deleted row of a tile under several enclosing rows, and a \
             `Domain` guard would release that key under every row, so it cannot be released: \
             {self:?}"
        );
        self.deleted_guard_under(&[Vec::new()], tiling, &[])
    }

    /// [`Self::deleted_keys_guard`] for a tile whose rows are reached by `row_paths`, through
    /// levels whose domains are `levels`, outermost first. `tiling` is this tile's own.
    fn deleted_guard_under(
        &self,
        row_paths: &[Vec<Value>],
        tiling: &Tiling,
        levels: &[&Extent],
    ) -> Option<TileGuard> {
        match self {
            Tile::DataFunction {
                domain,
                codomain,
                deleted,
                ..
            } => {
                let (key_extent, values) = tiling.level();
                let beneath_levels = [levels, &[key_extent]].concat();
                let paths = self.key_paths(row_paths);
                let mut arms = Vec::new();
                if !deleted.is_empty() {
                    // At the top level a key is its own path, so the keys spell the region.
                    let here = if row_paths.iter().all(Vec::is_empty) {
                        let dropped: Vec<usize> = deleted.iter().collect();
                        Predicate::from_column_value_in(
                            &domain.select_indices(dropped.iter().copied(), dropped.len()),
                            key_extent,
                        )
                    } else {
                        Predicate::union_all(
                            deleted
                                .iter()
                                .map(|k| Predicate::exactly_in(&paths[k], &beneath_levels))
                                .collect(),
                        )
                    };
                    arms.push(TileGuard::Function(FunctionGuard::Domain(here)));
                }
                if let Some(inner) = codomain.deleted_guard_under(&paths, values, &beneath_levels) {
                    arms.push(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                        inner,
                    ))));
                }
                (!arms.is_empty()).then(|| TileGuard::flatten_or(arms))
            }
            Tile::Record { fields, absent } => {
                let named: HashMap<&SmolStr, TileGuard> = fields
                    .iter()
                    .filter_map(|(name, field)| {
                        let guard = field.deleted_guard_under(
                            &pack(row_paths, absent.get(name)),
                            tiling.field(name),
                            levels,
                        );
                        Some((name, guard?))
                    })
                    .collect();
                (!named.is_empty()).then(|| {
                    TileGuard::Record(
                        fields
                            .iter()
                            .map(|(name, field)| {
                                let guard = named
                                    .get(name)
                                    .cloned()
                                    .unwrap_or_else(|| empty_guard_of(field));
                                (name.clone(), guard)
                            })
                            .collect(),
                    )
                })
            }
            Tile::Union(arms) => {
                let named: Vec<Option<TileGuard>> = arms
                    .iter()
                    .map(|(tag, arm)| {
                        let paths: Vec<Vec<Value>> =
                            arm.rows.iter().map(|&r| row_path(row_paths, r)).collect();
                        arm.tile
                            .deleted_guard_under(&paths, tiling.arm(tag), levels)
                    })
                    .collect();
                named.iter().any(Option::is_some).then(|| {
                    TileGuard::Union(TagMap::from_arms(
                        arms.iter()
                            .zip(named)
                            .map(|((tag, arm), guard)| {
                                (
                                    tag.clone(),
                                    guard.unwrap_or_else(|| empty_guard_of(&arm.tile)),
                                )
                            })
                            .collect(),
                    ))
                })
            }
            Tile::Aggregation { accumulator, .. } => {
                assert!(
                    !accumulator.holds_deleted_rows(),
                    "compacting drops a row deleted inside an aggregate's accumulator, which \
                     the aggregate's guard has no spelling for: {self:?}"
                );
                None
            }
            Tile::Scalar(_) | Tile::Store { .. } => None,
        }
    }

    /// The keys of `level` this tile marks deleted that the level's statement calls complete and
    /// `released` does not cover, as a predicate over the level's paths: bare keys at the
    /// outermost level, and below it one [`Predicate::exactly_in`] per key. Such a key was rejected
    /// rather than released: the statement calls it complete while [`compact`](Self::compact)
    /// removes it, so this tile states the key absent.
    ///
    /// At the outermost level the keys are read as a column, as [`reject_keys`](Self::reject_keys)
    /// states them, and `released` is read through its whole keys
    /// ([`TileGuard::whole_keys`]). Below it only the deleted keys' paths are built.
    ///
    /// `tiling` is the tile's own.
    pub(crate) fn rejected_at(
        &self,
        level: CurryLevel,
        released: &TileGuard,
        tiling: &Tiling,
    ) -> Predicate {
        let levels = tiling.level_domains();
        let node = self.values_at(level);
        let Tile::DataFunction {
            domain, deleted, ..
        } = node
        else {
            panic!("rejected_at reads a collection: {self:?}")
        };
        if deleted.is_empty() {
            return Predicate::False;
        }
        let stated = node.level_statement();
        if level == CurryLevel::OUTERMOST {
            let keys = Predicate::from_column_value_in(
                &domain.select_indices(deleted.iter(), deleted.len()),
                levels[0],
            );
            return keys.intersect(&stated).minus(&released.whole_keys());
        }
        let rows = self.row_paths_at(level.index());
        let mut row = 0;
        Predicate::union_all(
            deleted
                .iter()
                .filter_map(|key| {
                    while node.row_run(row).1 <= key {
                        row += 1;
                    }
                    let mut path = rows[row].clone();
                    path.push(domain.index_at(key));
                    (stated.contains_path(&path) && !released.covers_path(&path))
                        .then(|| Predicate::exactly_in(&path, &levels))
                })
                .collect(),
        )
    }

    /// Whether any collection in this tile, at any level, marks a row deleted.
    pub(crate) fn holds_deleted_rows(&self) -> bool {
        match self {
            Tile::DataFunction {
                codomain, deleted, ..
            } => !deleted.is_empty() || codomain.holds_deleted_rows(),
            Tile::Record { fields, .. } => fields.values().any(Tile::holds_deleted_rows),
            Tile::Union(arms) => arms.values().any(|arm| arm.tile.holds_deleted_rows()),
            Tile::Aggregation { accumulator, .. } => accumulator.holds_deleted_rows(),
            Tile::Scalar(_) | Tile::Store { .. } => false,
        }
    }

    /// [`live_keys`] of a collection, or `None` for any other tile.
    pub fn live_keys(&self) -> Option<impl Iterator<Item = (usize, Value)> + '_> {
        match self {
            Tile::DataFunction {
                domain, deleted, ..
            } => Some(live_keys(domain, deleted)),
            _ => None,
        }
    }
}

/// A collection's keys that neither a filter nor a release has removed, as `(column index,
/// key)` in column order, from its `domain` and `deleted` fields.
///
/// A `Restrict`, a keyed merge and a release ([`Tile::remove_guarded`]) mark a row deleted
/// rather than dropping it, so the domain column still holds its extent's keys and a reader of
/// the collection's values reads these. A raw read of `domain` is for what a deleted key is
/// still owed: its release (`to_guard`), and the position a loop driver releases through.
pub fn live_keys<'a>(
    domain: &'a Tile,
    deleted: &'a BitSet,
) -> impl Iterator<Item = (usize, Value)> + 'a {
    (0..domain.len())
        .filter(|i| !deleted.contains(*i))
        .map(|i| (i, domain.index_at(i)))
}

/// A collection's own `row_starts`, for the validation a constructor does.
fn level_offsets_of(tile: &Tile) -> &[RowIndex] {
    let Tile::DataFunction { row_starts, .. } = tile else {
        unreachable!("only a collection is constructed this way")
    };
    row_starts
}

/// The half-open run of level-below indices belonging to element `i`.
///
/// The last element runs to the end of the level, which is why the level's length is
/// needed: the offsets column stores starts only.
fn level_run(offsets: &[RowIndex], i: usize, below_len: usize) -> (usize, usize) {
    let start = offsets[i];
    let end = if i + 1 < offsets.len() {
        offsets[i + 1]
    } else {
        below_len
    };
    (start, end)
}

/// A chain of collections from flat level columns, outermost first.
///
/// `starts[k]` groups `levels[k + 1]` under `levels[k]`, so this is the nesting a flat CSR
/// level list describes. Building one is what an operator does when it has the columns in
/// hand rather than a tile to descend.
pub fn nest_levels(
    levels: Vec<Tile>,
    starts: Vec<Vec<RowIndex>>,
    innermost: Tile,
    domain_predicate: Predicate,
) -> Tile {
    assert_eq!(
        starts.len() + 1,
        levels.len(),
        "one starts column between each adjacent pair of levels"
    );
    let mut built = innermost;
    for (level, keys) in levels.into_iter().enumerate().rev() {
        built = if level == 0 {
            Tile::data_function(
                keys,
                Box::new(built),
                domain_predicate.clone(),
                BitSet::new(),
            )
        } else {
            Tile::grouped(
                starts[level - 1].clone(),
                keys,
                Box::new(built),
                Predicate::False,
                BitSet::new(),
            )
        };
    }
    built
}

/// A store's frontier over its rows, from each row's watermark: a run holding the one
/// position that row is decided through, or nothing for a row decided through none.
///
/// `complete` is the collection's statement. A row's watermark moves as the store decides,
/// so its key is final only once the store can decide nothing more: `True` for a terminal
/// store and `False` otherwise. The frontier grows by join rather than by adding keys,
/// which `completeness_violation` checks on its own.
pub(crate) fn store_frontier_rows(
    watermarks: impl IntoIterator<Item = Option<Value>>,
    domain: &Extent,
    complete: Predicate,
) -> Tile {
    let mut starts = Vec::new();
    let mut positions = Vec::new();
    for watermark in watermarks {
        starts.push(positions.len());
        positions.extend(watermark);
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

/// Row `row`'s watermark, or `None` for a row decided through nothing.
pub(crate) fn row_watermark(frontier: &Tile, row: usize) -> Option<Value> {
    let Tile::DataFunction { domain, .. } = frontier else {
        unreachable!("a store's frontier is a collection over its rows, got {frontier:?}")
    };
    let (start, end) = frontier.row_run(row);
    debug_assert!(
        end - start <= 1,
        "a row is decided through one watermark, got {frontier:?}"
    );
    (end > start).then(|| domain.index_at(start))
}

/// Row `row`'s frontier: everything of the store's domain `domain` at or below its watermark,
/// `False` for a row decided through nothing.
pub fn row_frontier(frontier: &Tile, row: usize, domain: &Extent) -> Predicate {
    row_watermark(frontier, row).map_or(Predicate::False, |watermark| {
        Predicate::at_or_below_in(watermark, domain)
    })
}

/// Positions as the one-row collection a [`Tile::Store`] holds its decided set and its
/// frontier in, for fixtures that build a store by hand.
#[cfg(test)]
pub(crate) fn one_row_decided(positions: Tile) -> Tile {
    let len = positions.len();
    Tile::data_function(
        positions,
        Box::new(Tile::Scalar(ColumnValue::Units(len))),
        Predicate::True,
        BitSet::new(),
    )
}

/// The frontier of a store's last row — the one still running, a drive being sequential —
/// or `False` for a store with no rows. `domain` is the store's domain.
pub fn running_frontier(frontier: &Tile, domain: &Extent) -> Predicate {
    match frontier.rows() {
        0 => Predicate::False,
        rows => row_frontier(frontier, rows - 1, domain),
    }
}

/// The guard naming nothing, shaped to `tile`.
///
/// What a field contributes where its release belongs to its key rather than to itself.
fn empty_guard_of(tile: &Tile) -> TileGuard {
    match tile {
        Tile::Scalar(_) => TileGuard::Scalar(Predicate::False),
        Tile::Aggregation { .. } => TileGuard::Aggregation(Predicate::False),
        Tile::Record { fields, .. } => TileGuard::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), empty_guard_of(field)))
                .collect(),
        ),
        Tile::Union(arms) => TileGuard::Union(arms.map(|_, arm| empty_guard_of(&arm.tile))),
        Tile::DataFunction { .. } | Tile::Store { .. } => {
            TileGuard::Function(FunctionGuard::Domain(Predicate::False))
        }
    }
}

/// The guard naming everything `tile`'s shape holds beneath each of `paths`, the enclosing
/// paths of rows of the level `tile` stands at, which run through levels whose domains are
/// `levels`, outermost first.
fn whole_beneath(tile: &Tile, paths: &[Vec<Value>], levels: &[&Extent]) -> TileGuard {
    let rows = Predicate::union_all(
        paths
            .iter()
            .map(|p| Predicate::exactly_in(p, levels))
            .collect(),
    );
    let whole = Predicate::qualified(rows, Predicate::True);
    match tile {
        Tile::Scalar(_) => TileGuard::Scalar(whole),
        Tile::Aggregation { .. } => TileGuard::Aggregation(whole),
        Tile::Record { fields, .. } => TileGuard::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), whole_beneath(field, paths, levels)))
                .collect(),
        ),
        Tile::Union(arms) => {
            TileGuard::Union(arms.map(|_, arm| whole_beneath(&arm.tile, paths, levels)))
        }
        Tile::DataFunction { .. } | Tile::Store { .. } => {
            TileGuard::Function(FunctionGuard::Domain(whole))
        }
    }
}

/// The rows a union stands over, which its arms partition.
fn union_rows(arms: &TagMap<UnionArm>) -> usize {
    arms.values().map(|arm| arm.rows.len()).sum()
}

/// For each row a union stands over, the position of the arm carrying it and the row's slot
/// in that arm's tile.
fn union_slots(arms: &TagMap<UnionArm>) -> Vec<(usize, usize)> {
    let mut slots = vec![(usize::MAX, usize::MAX); union_rows(arms)];
    for (position, arm) in arms.values().enumerate() {
        for (slot, &row) in arm.rows.iter().enumerate() {
            slots[row] = (position, slot);
        }
    }
    slots
}

/// For each row, its number among the rows `mask` keeps, or `None` where it is dropped.
pub(super) fn kept_row_numbers(mask: &[bool]) -> Vec<Option<usize>> {
    let mut next = 0;
    mask.iter()
        .map(|&keep| {
            keep.then(|| {
                next += 1;
                next - 1
            })
        })
        .collect()
}

/// The path reaching row `row` of a level whose rows `row_paths` reaches, the one root path
/// standing for every row where a single path is all that is known.
///
/// Empty where no path is known: a release reads paths only where its guard names one.
fn row_path(row_paths: &[Vec<Value>], row: usize) -> Vec<Value> {
    match row_paths {
        [] => Vec::new(),
        [only] => only.clone(),
        paths => paths[row].clone(),
    }
}

/// Where one row of a merge's result comes from.
///
/// A merge reconciles two views of one value, so a row of the result is a row of the left
/// view, a row of the right, or one row both of them delivered. That last case is what
/// makes a merge more than a concatenation: the two contributions join.
#[derive(Clone, Copy, Debug)]
enum RowSource {
    Left(usize),
    Right(usize),
    Both(usize, usize),
}

/// The rows a record stands over: each field's own, counting the rows a scalar field holds
/// no cell at.
fn record_rows(fields: &HashMap<SmolStr, Tile>, absent: &HashMap<SmolStr, BitSet>) -> usize {
    fields
        .iter()
        .map(|(name, field)| field.rows() + absent.get(name).map_or(0, BitSet::len))
        .max()
        .unwrap_or(0)
}

/// What a packed field holds at each of its own rows, taken from `per_row`, which holds it at
/// each record row: a field holding no cell at the record rows in `missing` keeps its cells in
/// record-row order with those rows skipped, so its own row `𝑖` is the `𝑖`-th record row outside
/// `missing`. With no `missing`, every record row holds a cell.
pub(crate) fn pack<'p, T: Clone>(per_row: &'p [T], missing: Option<&BitSet>) -> Cow<'p, [T]> {
    match missing {
        None => Cow::Borrowed(per_row),
        Some(missing) => Cow::Owned(
            per_row
                .iter()
                .enumerate()
                .filter(|(row, _)| !missing.contains(*row))
                .map(|(_, held)| held.clone())
                .collect(),
        ),
    }
}

/// For each of `rows` rows, the position of its cell in a column holding none at `missing`.
fn cell_positions(rows: usize, missing: &BitSet) -> Vec<Option<usize>> {
    let mut next = 0;
    (0..rows)
        .map(|row| {
            (!missing.contains(row)).then(|| {
                next += 1;
                next - 1
            })
        })
        .collect()
}

/// The rows a field holds no cell at once a second run of rows is appended to a first, each
/// side given as its field, the rows it holds none at, and its row count. A column that has
/// not arrived beside one that holds cells or lacks some holds none at any of its rows.
fn appended_absence(
    (s_field, s_missing, s_rows): (&Tile, Option<&BitSet>, usize),
    (o_field, o_missing, o_rows): (&Tile, Option<&BitSet>, usize),
) -> Option<BitSet> {
    let not_arrived = |field: &Tile, missing: Option<&BitSet>| {
        missing.is_none() && field.is_row_field() && field.rows() == 0
    };
    if s_missing.is_none() && o_missing.is_none() {
        return None;
    }
    let side = |field: &Tile, missing: Option<&BitSet>, rows: usize| -> BitSet {
        match not_arrived(field, missing) {
            true => (0..rows).collect(),
            false => missing.cloned().unwrap_or_default(),
        }
    };
    let mut absent = side(s_field, s_missing, s_rows);
    absent.extend(
        side(o_field, o_missing, o_rows)
            .iter()
            .map(|row| row + s_rows),
    );
    (!absent.is_empty()).then_some(absent)
}

/// The evidence a merge needs from a collection level. An unstated level with keys
/// can invalidate another input's promise that its keys follow the level beneath.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FollowEvidence {
    Follows,
    DoesNot,
    UnstatedEmpty,
    UnstatedWithKeys,
}

impl FollowEvidence {
    pub(crate) fn from_level(flag: KeysFollow, keys: usize) -> Self {
        match flag {
            KeysFollow::Follows => Self::Follows,
            KeysFollow::DoesNot => Self::DoesNot,
            KeysFollow::Unstated if keys == 0 => Self::UnstatedEmpty,
            KeysFollow::Unstated => Self::UnstatedWithKeys,
        }
    }

    pub(crate) fn union(self, other: Self) -> Self {
        use FollowEvidence::*;
        match (self, other) {
            (DoesNot, _) | (_, DoesNot) => DoesNot,
            (UnstatedEmpty, side) | (side, UnstatedEmpty) => side,
            (Follows, Follows) => Follows,
            (UnstatedWithKeys, UnstatedWithKeys) => UnstatedWithKeys,
            (Follows, UnstatedWithKeys) | (UnstatedWithKeys, Follows) => DoesNot,
        }
    }

    fn flag(self) -> KeysFollow {
        match self {
            Self::Follows => KeysFollow::Follows,
            Self::DoesNot => KeysFollow::DoesNot,
            Self::UnstatedEmpty | Self::UnstatedWithKeys => KeysFollow::Unstated,
        }
    }
}

/// What the level two merged sides make states about its keys, given each side's flag and how
/// many keys it holds there. A side that states its keys do not follow keeps the merged level from
/// following, and two that state nothing leave it unstated. Beside a side that follows, a side
/// holding keys under `KeysFollow::Unstated` holds keys of a producer that stated nothing about
/// them, so the merged level does not follow; one holding no key adds none. A merge of rows can
/// join collections of different producers, as a union's arms are. The answer does not depend on
/// the order of the sides.
fn merged_follow(
    left: KeysFollow,
    left_keys: usize,
    right: KeysFollow,
    right_keys: usize,
) -> KeysFollow {
    FollowEvidence::from_level(left, left_keys)
        .union(FollowEvidence::from_level(right, right_keys))
        .flag()
}

/// The paths of the rows `rows` selects, for a child `tile` read through
/// [`Tile::rows_complete`]: empty paths where the child holds no level, which reads none.
fn paths_of(tile: &Tile, paths: &[Vec<Value>], rows: &[usize]) -> Vec<Vec<Value>> {
    match tile.holds_a_level() {
        true => rows.iter().map(|&r| paths[r].clone()).collect(),
        false => vec![Vec::new(); rows.len()],
    }
}

/// `left` and `right` standing over the rows `order` names, each row taking its content
/// from whichever side delivered it.
///
/// A collection matches its two key runs per row and recurses into the matched groups
/// ([`Tile::merge`]), so no level of the result holds a key twice.
fn merged_rows(
    left: &Tile,
    right: &Tile,
    order: &[RowSource],
    settled: &[bool],
    row_paths: &[Vec<Value>],
) -> Tile {
    match (left, right) {
        (l @ Tile::Scalar(_), r @ Tile::Scalar(_)) => merged_column(l, r, order, settled),
        (
            Tile::Record {
                fields: l,
                absent: l_absent,
            },
            Tile::Record {
                fields: r,
                absent: r_absent,
            },
        ) => {
            assert_eq!(l.len(), r.len(), "a record merges with its own shape");
            let (l_rows, r_rows) = (record_rows(l, l_absent), record_rows(r, r_absent));
            let mut absent = HashMap::new();
            let fields = l
                .iter()
                .map(|(name, tile)| {
                    let other = r
                        .get(name)
                        .unwrap_or_else(|| panic!("Record missing field {name}"));
                    let (l_missing, r_missing) = (l_absent.get(name), r_absent.get(name));
                    if l_missing.is_none() && r_missing.is_none() {
                        return (
                            name.clone(),
                            merged_rows(tile, other, order, settled, row_paths),
                        );
                    }
                    let physical = |value: &Tile, missing: Option<&BitSet>, rows| {
                        if value.rows() == 0 {
                            vec![None; rows]
                        } else {
                            cell_positions(rows, &missing.cloned().unwrap_or_default())
                        }
                    };
                    let l = physical(tile, l_missing, l_rows);
                    let r = physical(other, r_missing, r_rows);
                    let mut sparse_order = Vec::new();
                    let mut sparse_settled = Vec::new();
                    let mut sparse_paths = Vec::new();
                    let mut missing = BitSet::new();
                    for (i, source) in order.iter().enumerate() {
                        let slots = match *source {
                            RowSource::Left(x) => (l[x], None),
                            RowSource::Right(y) => (None, r[y]),
                            RowSource::Both(x, y) => (l[x], r[y]),
                        };
                        let source = match slots {
                            (Some(x), Some(y)) => RowSource::Both(x, y),
                            (Some(x), None) => RowSource::Left(x),
                            (None, Some(y)) => RowSource::Right(y),
                            (None, None) => {
                                missing.insert(i);
                                continue;
                            }
                        };
                        sparse_order.push(source);
                        sparse_settled.push(settled[i]);
                        sparse_paths.push(row_paths[i].clone());
                    }
                    let value =
                        merged_rows(tile, other, &sparse_order, &sparse_settled, &sparse_paths);
                    if !missing.is_empty() {
                        absent.insert(name.clone(), missing);
                    }
                    (name.clone(), value)
                })
                .collect();
            Tile::Record { fields, absent }
        }
        (
            Tile::DataFunction {
                row_starts: l_starts,
                domain: l_domain,
                codomain: l_codomain,
                domain_predicate: l_pred,
                deleted: l_deleted,
                keys_follow_beneath: l_follow,
            },
            Tile::DataFunction {
                row_starts: r_starts,
                domain: r_domain,
                codomain: r_codomain,
                domain_predicate: r_pred,
                deleted: r_deleted,
                keys_follow_beneath: r_follow,
            },
        ) => {
            let l_offsets = l_starts;
            let r_offsets = r_starts;
            // One entry per key of the result, naming which side's key column holds it.
            // The rows of the level below are this level's keys, so the same list is what
            // merges them.
            let mut starts = Vec::with_capacity(order.len());
            let mut keys: Vec<RowSource> = Vec::new();
            let mut key_rows: Vec<usize> = Vec::new();
            for (row, source) in order.iter().enumerate() {
                starts.push(keys.len());
                let before = keys.len();
                match source {
                    RowSource::Left(row) => {
                        let (from, to) = level_run(l_offsets, *row, l_domain.len());
                        keys.extend((from..to).map(RowSource::Left));
                    }
                    RowSource::Right(row) => {
                        let (from, to) = level_run(r_offsets, *row, r_domain.len());
                        keys.extend((from..to).map(RowSource::Right));
                    }
                    RowSource::Both(l_row, r_row) => {
                        let (l_from, l_to) = level_run(l_offsets, *l_row, l_domain.len());
                        let (r_from, r_to) = level_run(r_offsets, *r_row, r_domain.len());
                        // A key matches only where what it holds can grow ([`Tile::merge`]).
                        if l_codomain.matches_keys_with(r_codomain) {
                            keys.extend(matched_keys(
                                l_domain,
                                l_from..l_to,
                                r_domain,
                                r_from..r_to,
                            ));
                        } else {
                            keys.extend((l_from..l_to).map(RowSource::Left));
                            keys.extend((r_from..r_to).map(RowSource::Right));
                        }
                    }
                }
                key_rows.resize(keys.len(), row);
                debug_assert!(keys.len() >= before, "a row's keys only ever extend");
            }
            // Whether the side that delivered each key called it complete. An empty column
            // under a settled key is a value that will never arrive; under an unsettled one
            // it is a value that has not arrived yet, and the two are different defects.
            //
            // Each key's path is its row's extended by the key, and a level may state its
            // completion per enclosing path ([`Predicate::Qualified`]), so the predicate is
            // read against that path rather than the key alone — the reading `to_guard`
            // and `remove_guarded` already take.
            let key_paths: Vec<Vec<Value>> =
                keys.iter()
                    .enumerate()
                    .map(|(at, key)| {
                        let value = match key {
                            RowSource::Left(i) | RowSource::Both(i, _) => l_domain.index_at(*i),
                            RowSource::Right(j) => r_domain.index_at(*j),
                        };
                        let mut path = row_paths.get(key_rows[at]).cloned().unwrap_or_else(|| {
                            panic!("a merge names the path of every row it holds")
                        });
                        path.push(value);
                        path
                    })
                    .collect();
            let follow = merged_follow(*l_follow, l_domain.len(), *r_follow, r_domain.len());
            let key_settled: Vec<bool> = keys
                .iter()
                .zip(&key_paths)
                .map(|(key, path)| match key {
                    RowSource::Left(_) | RowSource::Both(..) => l_pred.contains_path(path),
                    RowSource::Right(_) => r_pred.contains_path(path),
                })
                .collect();
            // A key a merge names sits in one of the two key columns, so picking it is a
            // gather out of the two run together. A key both sides delivered is one key,
            // and the two spellings are equal, so either serves.
            let mut combined = l_domain.clone();
            combined.append_column(*r_domain.clone());
            let offset = l_domain.len();
            let picked: Vec<usize> = keys
                .iter()
                .map(|key| match key {
                    RowSource::Left(i) | RowSource::Both(i, _) => *i,
                    RowSource::Right(j) => offset + j,
                })
                .collect();
            // A key is removed when every side that delivered it had removed it: one side
            // still holding it is a key the consumer has not taken.
            let deleted: BitSet = keys
                .iter()
                .enumerate()
                .filter(|(_, key)| match key {
                    RowSource::Left(i) => l_deleted.contains(*i),
                    RowSource::Right(j) => r_deleted.contains(*j),
                    RowSource::Both(i, j) => l_deleted.contains(*i) && r_deleted.contains(*j),
                })
                .map(|(at, _)| at)
                .collect();
            Tile::DataFunction {
                row_starts: starts,
                domain: Box::new(combined.select_indices(picked.iter().copied(), picked.len())),
                codomain: Box::new(merged_rows(
                    l_codomain,
                    r_codomain,
                    &keys,
                    &key_settled,
                    &key_paths,
                )),
                domain_predicate: match follow {
                    KeysFollow::Follows => l_pred.union(r_pred),
                    _ => left
                        .stated_through_flag()
                        .unwrap_or_else(|| l_pred.clone())
                        .union(
                            &right
                                .stated_through_flag()
                                .unwrap_or_else(|| r_pred.clone()),
                        ),
                },
                deleted,
                keys_follow_beneath: follow,
            }
        }
        // Each row of the result carries the tag of the side that delivered it, and a row both
        // delivered carries one tag on both. Each arm then merges the rows carrying its tag.
        (Tile::Union(l_arms), Tile::Union(r_arms)) => {
            let (l_slots, r_slots) = (union_slots(l_arms), union_slots(r_arms));
            let tag_at = |arms: &TagMap<UnionArm>, position: usize| {
                arms.keys()
                    .nth(position)
                    .cloned()
                    .expect("a slot names one of its union's arms")
            };
            // Per tag: the result rows carrying it, and for each its source, whether the level
            // above settled it, and its path, all within the arm.
            type ArmRows = (Vec<usize>, Vec<RowSource>, Vec<bool>, Vec<Vec<Value>>);
            let mut per_tag: Vec<(crate::ccl::FieldKey, ArmRows)> = Vec::new();
            for (row, source) in order.iter().enumerate() {
                let (tag, arm_source) = match *source {
                    RowSource::Left(i) => {
                        let (arm, slot) = l_slots[i];
                        (tag_at(l_arms, arm), RowSource::Left(slot))
                    }
                    RowSource::Right(j) => {
                        let (arm, slot) = r_slots[j];
                        (tag_at(r_arms, arm), RowSource::Right(slot))
                    }
                    RowSource::Both(i, j) => {
                        let ((l_arm, l_slot), (r_arm, r_slot)) = (l_slots[i], r_slots[j]);
                        let tag = tag_at(l_arms, l_arm);
                        assert_eq!(
                            tag,
                            tag_at(r_arms, r_arm),
                            "two arrivals of one row carry different tags"
                        );
                        (tag, RowSource::Both(l_slot, r_slot))
                    }
                };
                let at = match per_tag.iter().position(|(t, _)| *t == tag) {
                    Some(at) => at,
                    None => {
                        per_tag.push((tag, Default::default()));
                        per_tag.len() - 1
                    }
                };
                let (rows, sources, arm_settled, paths) = &mut per_tag[at].1;
                rows.push(row);
                sources.push(arm_source);
                arm_settled.push(settled.get(row).copied().unwrap_or(false));
                paths.push(row_path(row_paths, row));
            }
            Tile::Union(l_arms.map(|tag, l_arm| {
                let r_tile = r_arms
                    .get(tag)
                    .map_or_else(|| l_arm.tile.select_rows(&[]), |arm| arm.tile.clone());
                let (rows, sources, arm_settled, paths) = per_tag
                    .iter()
                    .find(|(t, _)| t == tag)
                    .map(|(_, rows)| rows.clone())
                    .unwrap_or_default();
                UnionArm {
                    tile: merged_rows(&l_arm.tile, &r_tile, &sources, &arm_settled, &paths),
                    rows,
                }
            }))
        }
        // An aggregation stands over rows without keys of its own. A row one side delivered
        // is picked, and a row both sides delivered is that row's two contributions folded
        // by the aggregate's own law, as a whole aggregation's two halves are
        // ([`Tile::merge`]). A key reaches here from both sides when a record holds the
        // aggregation beside a level the delivery grew.
        (Tile::Aggregation { .. }, Tile::Aggregation { .. })
        | (Tile::Store { .. }, Tile::Store { .. }) => {
            if !order
                .iter()
                .any(|source| matches!(source, RowSource::Both(..)))
            {
                return gathered_rows(left, right, order);
            }
            let mut rows = order.iter().map(|source| match *source {
                RowSource::Left(i) => left.select_rows(&[i]),
                RowSource::Right(j) => right.select_rows(&[j]),
                RowSource::Both(i, j) => {
                    let mut row = left.select_rows(&[i]);
                    row.merge_part(right.select_rows(&[j]), true);
                    row
                }
            });
            let mut out = rows.next().expect("a `Both` row is one of the rows");
            rows.for_each(|row| out.merge_part(row, false));
            out
        }
        (l, r) => panic!("Incompatible tiles {l:?} and {r:?}"),
    }
}

/// The rows `order` names, taken from whichever side holds each, with no combining — for
/// the tiles whose rows are picked rather than merged.
///
/// The picks are read out of the two sides' rows run together, so the result follows
/// `order` even where it interleaves the sides.
fn gathered_rows(left: &Tile, right: &Tile, order: &[RowSource]) -> Tile {
    let offset = left.rows();
    let picked: Vec<usize> = order
        .iter()
        .map(|source| match *source {
            RowSource::Left(i) => i,
            RowSource::Right(j) => offset + j,
            RowSource::Both(..) => unreachable!("a row both sides deliver is combined, not picked"),
        })
        .collect();
    let mut combined = left.clone();
    combined.merge_part(right.clone(), false);
    combined.select_rows(&picked)
}

/// Whether every column standing directly over `rows` rows, through records, is empty or
/// holds one value per row. A level beneath is its own append's to check.
fn columns_whole_or_absent(tile: &Tile, rows: usize) -> bool {
    match tile {
        column @ Tile::Scalar(_) => column.is_empty() || column.len() == rows,
        Tile::Record { fields, absent } => fields.iter().all(|(name, f)| match absent.get(name) {
            Some(missing) => f.rows() + missing.len() == rows && missing.iter().all(|r| r < rows),
            None => columns_whole_or_absent(f, rows),
        }),
        Tile::Union(arms) => {
            let held = union_rows(arms);
            (held == 0 || held == rows)
                && arms
                    .values()
                    .all(|arm| columns_whole_or_absent(&arm.tile, arm.rows.len()))
        }
        Tile::DataFunction { row_starts, .. } => row_starts.len() == rows,
        Tile::Aggregation { .. } | Tile::Store { .. } => true,
    }
}

/// One column over the rows `order` names.
///
/// A column is empty or holds one value per row ([`valid_over`]), so a row both sides name
/// is carried by at most one of them: the other delivered that row to grow what sits beside
/// it in the record and left this column alone. Both carrying it is one position delivered
/// twice, which the release contract forbids and for which there is no answer.
fn merged_column(left: &Tile, right: &Tile, order: &[RowSource], settled: &[bool]) -> Tile {
    if left.is_empty() && right.is_empty() {
        return left.clone();
    }
    let mut combined = left.clone();
    combined.append_column(right.clone());
    let offset = left.len();
    // A row whose side carries no column contributes no value, which leaves the result
    // short — the state `valid_over` reports rather than one this can repair.
    let picked: Vec<usize> = order
        .iter()
        .filter_map(|source| match source {
            RowSource::Left(i) => (!left.is_empty()).then_some(*i),
            RowSource::Right(j) => (!right.is_empty()).then_some(offset + j),
            RowSource::Both(i, j) => match (left.is_empty(), right.is_empty()) {
                (false, true) => Some(*i),
                (true, false) => Some(offset + j),
                (true, true) => None,
                // Both sides carry the row: one position delivered twice, which the release
                // contract forbids whether or not the two values agree.
                (false, false) => panic!(
                    "a regrown key restates a scalar beside it, which the release contract \
                     forbids: {left:?} and {right:?}"
                ),
            },
        })
        .collect();
    // A column is empty or holds one value per row, never part of one ([`valid_over`]), so
    // every row the merge names is carried or none is. A side that brings rows and no
    // column alongside one that brings both has no answer here: the rows it brought can
    // never gain values, and producing the short column defers the contradiction to
    // whichever consumer trips over it.
    assert!(
        picked.len() == order.len() || picked.is_empty(),
        "merging a side that carries no column with one that does leaves {} values over {} \
         rows, which is neither empty nor one per row. The rows without a value are {} by \
         their own level: {left:?} and {right:?}",
        picked.len(),
        order.len(),
        match settled.iter().all(|s| *s) {
            true => "settled, so those values will never arrive",
            false => "unsettled, so the merge has outrun the producer",
        }
    );
    combined.select_indices(picked.iter().copied(), picked.len())
}

/// Two rows' key runs matched into the one run they describe.
///
/// The left run's order is kept and the right run's new keys follow ([`Tile::merge`]). Keys are
/// unique within a row ([`valid_over`]), so each matches at most one key on the other side
/// and no ordering between the two runs is assumed — a producer that re-states an enclosing
/// key delivers its runs interleaved rather than abutting.
fn matched_keys(
    l_domain: &Tile,
    l_run: std::ops::Range<usize>,
    r_domain: &Tile,
    r_run: std::ops::Range<usize>,
) -> Vec<RowSource> {
    let right: HashMap<Value, usize> = r_run.clone().map(|j| (r_domain.index_at(j), j)).collect();
    let mut matched: HashSet<usize> = HashSet::new();
    let mut out = Vec::with_capacity(l_run.len() + r_run.len());
    for i in l_run {
        match right.get(&l_domain.index_at(i)) {
            Some(j) => {
                matched.insert(*j);
                out.push(RowSource::Both(i, *j));
            }
            None => out.push(RowSource::Left(i)),
        }
    }
    out.extend(r_run.filter(|j| !matched.contains(j)).map(RowSource::Right));
    out
}

/// Whether `tile` is well formed as a whole value.
///
/// Nothing pins the row count at the top level: a tile there carries its own rows, as a
/// `Scalar(Union)` stream does when its keys are the column's positions. Every depth below
/// is pinned by the row count [`Tile::DataFunction`] states, which is what this checks.
pub fn validate_tile(tile: &Tile) -> bool {
    match tile {
        Tile::Scalar(_) => true,
        // A record at the top level is a record of whole values; only a collection's keys
        // pin its fields to one count.
        Tile::Record { fields, .. } => fields.values().all(validate_tile),
        Tile::Union(arms) => valid_over(tile, union_rows(arms)),
        Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } => accumulator.rows() == terminal.len(),
        Tile::DataFunction { row_starts, .. } => valid_over(tile, row_starts.len()),
        Tile::Store { .. } => valid_over(tile, 1),
    }
}

/// Whether `tile` is well formed as a value vectorized over `rows` rows.
///
/// Checks the row counts [`Tile::DataFunction`] states, and nothing else.
fn valid_over(tile: &Tile, rows: usize) -> bool {
    // One row is the root, reached by the empty path; several stand under paths this call
    // does not know, so a statement naming a path cannot be read there.
    let paths = (rows == 1).then(|| vec![Vec::new()]);
    valid_over_settled(tile, rows, paths.as_deref(), &Predicate::False, &[])
}

/// [`valid_over`], knowing which of these rows the level above has called settled
/// (`settled`, one flag per row, or none where nothing above is known).
///
/// A column that has not arrived is empty rather than `rows` long — what a producer emits
/// before it has an answer and a consumer reads as "not ready" — so a record field may be
/// empty while its siblings are full. That reading only holds while the answer may still
/// come. A key the level above calls settled will gain nothing further, so an empty column
/// beneath one is not "not yet" but a value that is never coming, and the two are the same
/// spelling only if the completion statement is ignored. Caught here rather than at the
/// merge that trips over it, which sees two tiles and not the producer of either.
///
/// `row_paths` is the path reaching each row where it is known, and `above` what the levels
/// above call complete over whole paths: completeness is downward-closed, so a key beneath a
/// complete one is settled whatever its own level says.
fn valid_over_settled(
    tile: &Tile,
    rows: usize,
    row_paths: Option<&[Vec<Value>]>,
    above: &Predicate,
    settled: &[bool],
) -> bool {
    match tile {
        // A column is there for every row or not yet: it cannot be absent for some rows only.
        cv @ Tile::Scalar(_) => match cv.is_empty() {
            true => !settled.contains(&true) || rows == 0,
            false => cv.len() == rows,
        },
        // A field holding no cell at some rows holds the rest, one each: its cells there were
        // released, so a settled row may lack one.
        Tile::Record { fields, absent } => fields.iter().all(|(name, field)| {
            let Some(missing) = absent.get(name) else {
                return valid_over_settled(field, rows, row_paths, above, settled);
            };
            if !field.is_row_field()
                || field.rows() + missing.len() != rows
                || missing.iter().any(|r| r >= rows)
            {
                return false;
            }
            let field_paths = row_paths.map(|paths| pack(paths, Some(missing)));
            valid_over_settled(
                field,
                field.rows(),
                field_paths.as_deref(),
                above,
                &pack(settled, Some(missing)),
            )
        }),
        // Every row carries one tag, or none has arrived yet; each arm's rows are ascending and
        // its tile stands over them.
        Tile::Union(arms) => {
            let held = union_rows(arms);
            let mut seen = vec![false; held];
            let partitioned = arms.values().all(|arm| {
                arm.rows.windows(2).all(|w| w[0] < w[1])
                    && arm
                        .rows
                        .iter()
                        .all(|&r| r < held && !std::mem::replace(&mut seen[r], true))
            });
            let arrived = match held {
                0 => !settled.contains(&true) || rows == 0,
                _ => held == rows,
            };
            partitioned
                && arrived
                && arms.values().all(|arm| {
                    let paths: Option<Vec<Vec<Value>>> = row_paths
                        .map(|paths| arm.rows.iter().map(|&r| row_path(paths, r)).collect());
                    let arm_settled: Vec<bool> = match settled.is_empty() {
                        true => Vec::new(),
                        false => arm.rows.iter().map(|&r| settled[r]).collect(),
                    };
                    valid_over_settled(
                        &arm.tile,
                        arm.rows.len(),
                        paths.as_deref(),
                        above,
                        &arm_settled,
                    )
                })
        }
        Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            deleted,
            keys_follow_beneath,
        } => {
            // A level's keys follow a level beneath it, so a level whose values are no
            // collection has nothing to follow.
            if *keys_follow_beneath == KeysFollow::Follows
                && !matches!(&**codomain, Tile::DataFunction { .. })
            {
                return false;
            }
            let starts = row_starts;
            // A run per row, beginning at 0, non-decreasing, and ending inside `domain`.
            if starts.len() != rows
                || starts.first().is_some_and(|s| *s != 0)
                || !starts.windows(2).all(|w| w[0] <= w[1])
                || starts.last().is_some_and(|s| *s > domain.len())
            {
                return false;
            }
            if deleted.iter().any(|i| i >= domain.len()) {
                return false;
            }
            let key_paths = row_paths.map(|paths| tile.key_paths(paths));
            // Keys are unique *within* a row; a key may repeat across rows, since each row
            // has a collection of its own.
            let all: Vec<Value> = domain.clone().drain_to_value_iter().collect();
            if !(0..rows).all(|r| {
                let (from, to) = level_run(starts, r, domain.len());
                to - from == HashSet::<Value>::from_iter(all[from..to].iter().cloned()).len()
            }) {
                return false;
            }
            // Which keys are settled, each on its own: a row beneath one is a row the level
            // above calls complete. The step [`Tile::completion_at`] takes per level.
            let (settled, complete): (Vec<bool>, Predicate) = match &key_paths {
                Some(paths) => {
                    let complete = above.descend(1).union(domain_predicate);
                    (
                        paths.iter().map(|p| complete.contains_path(p)).collect(),
                        complete,
                    )
                }
                // With no paths, only a statement naming no path can be read.
                None => (
                    (0..domain.len())
                        .map(|key| {
                            !domain_predicate.qualifies()
                                && domain_predicate.contains(&domain.index_at(key))
                        })
                        .collect(),
                    Predicate::False,
                ),
            };
            valid_over_settled(
                codomain,
                domain.len(),
                key_paths.as_deref(),
                &complete,
                &settled,
            )
        }
        Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } => {
            // A row beneath a settled key has its whole group, so its fold has finished.
            accumulator.rows() == terminal.len()
                && match accumulator.is_empty() {
                    true => !settled.contains(&true) || rows == 0,
                    false => {
                        accumulator.rows() == rows
                            && settled
                                .iter()
                                .enumerate()
                                .all(|(r, settled)| !settled || terminal[r])
                    }
                }
        }
        // A store is vectorized over `rows` rows, one per store: a flat store is one
        // row, and a nested one a row per enclosing row. Each row holds its **domain**, the
        // positions it decided, and a record of per-key changelogs sparse against it, and
        // both ascend within the row. The fold ([`store_value_at`] et al.) and the
        // change-append `merge` depend on that order, and neither is type-enforced.
        //
        // Positions are compared as [`Position`]s rather than as integers: a loop over a
        // map is keyed by its keys.
        Tile::Store {
            state,
            seed,
            decided,
            frontier,
            closures,
            ..
        } => {
            if matches!(closures, StoreClosures::PerRow(ends) if ends.len() != rows) {
                return false;
            }
            let Tile::Record { fields: keys, .. } = &**state else {
                return false;
            };
            // A row is decided through one watermark or none, and every position it has
            // decided lies at or below it.
            let within_frontier = |r: usize| {
                let (from, to) = frontier.row_run(r);
                let Tile::DataFunction {
                    domain: watermarks, ..
                } = &**frontier
                else {
                    return false;
                };
                let (start, end) = decided.row_run(r);
                let Tile::DataFunction {
                    domain: positions, ..
                } = &**decided
                else {
                    return false;
                };
                match to - from {
                    0 => start == end,
                    1 => {
                        let watermark = Position::new(watermarks.index_at(from));
                        (start..end).all(|i| Position::new(positions.index_at(i)) <= watermark)
                    }
                    _ => false,
                }
            };
            // Ascending **within a row**: a store per enclosing row decides its own
            // positions in its own order, and two rows' positions never interleave
            // because the drive that feeds them is sequential.
            let ascends_per_row = |log: &Tile| {
                let Tile::DataFunction { domain, .. } = log else {
                    return false;
                };
                (0..rows).all(|r| {
                    let (from, to) = log.row_run(r);
                    (from + 1..to).all(|i| {
                        Position::new(domain.index_at(i - 1)) < Position::new(domain.index_at(i))
                    })
                })
            };
            valid_over(state, rows)
                && valid_over(seed, rows)
                && valid_over(decided, rows)
                && valid_over(frontier, rows)
                && ascends_per_row(decided)
                && (0..rows).all(within_frontier)
                && keys.values().all(ascends_per_row)
        }
    }
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use super::super::interval_sets::test_support::Lcg;
    use super::super::predicate::same_region;
    use super::*;
    use crate::ccl::BaseType;
    use crate::interpreter::{
        ColumnValue, FunctionGuard, Predicate, TileGuard, Value, domain_prefix_held,
    };

    // ── Held values that hold no level ────────────────────────────────────────

    /// Held keys whose values hold no level are stated complete, besides what was stated.
    #[test]
    fn held_values_with_no_level_are_stated_complete() {
        let mut tile = Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
            codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11]))),
            domain_predicate: Predicate::point(Value::UInt(5)),
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        tile.state_held_values_complete(&Tiling::held_by(&tile));
        let Tile::DataFunction {
            domain_predicate, ..
        } = &tile
        else {
            unreachable!()
        };
        let expected = Predicate::point(Value::UInt(5)).union(&Predicate::from_column_value(
            &Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
        ));
        assert!(
            same_region(domain_predicate, &expected),
            "{domain_predicate:?}"
        );
    }

    /// A statement already present is kept beside the held keys, whatever its qualification.
    #[test]
    fn held_values_join_a_qualified_statement_already_present() {
        let row = Predicate::exactly(&[Value::UInt(7)]);
        let stated = Predicate::qualified(row.clone(), Predicate::point(Value::UInt(9)));
        let mut tile = Tile::grouped(
            vec![0],
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::DataFunction {
                row_starts: vec![0],
                domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
                codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![10]))),
                domain_predicate: stated.clone(),
                deleted: BitSet::new(),
                keys_follow_beneath: KeysFollow::Unstated,
            }),
            Predicate::False,
            BitSet::new(),
        );
        tile.state_held_values_complete(&Tiling::held_by(&tile));
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate: inner,
            ..
        } = &**codomain
        else {
            unreachable!()
        };
        let held = Predicate::qualified(row, Predicate::point(Value::UInt(0)));
        assert!(same_region(inner, &stated.union(&held)), "{inner:?}");
    }

    /// Beneath an enclosing level, each held key is stated complete under the path of its row,
    /// and the enclosing level states nothing new.
    #[test]
    fn held_values_beneath_a_level_are_stated_under_their_rows() {
        let mut tile = Tile::grouped(
            vec![0],
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::DataFunction {
                row_starts: vec![0],
                domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
                codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11]))),
                domain_predicate: Predicate::False,
                deleted: BitSet::new(),
                keys_follow_beneath: KeysFollow::Unstated,
            }),
            Predicate::False,
            BitSet::new(),
        );
        tile.state_held_values_complete(&Tiling::held_by(&tile));
        let Tile::DataFunction {
            domain_predicate,
            codomain,
            ..
        } = &tile
        else {
            unreachable!()
        };
        assert!(domain_predicate.is_false());
        let Tile::DataFunction {
            domain_predicate: inner,
            ..
        } = &**codomain
        else {
            unreachable!()
        };
        let row = Predicate::exactly(&[Value::UInt(7)]);
        let keys = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1])));
        assert!(
            same_region(inner, &Predicate::qualified(row, keys)),
            "{inner:?}"
        );
    }

    /// Key `0` of a collection stating nothing complete, over `values`.
    fn one_open_key(values: Tile) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(values),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// What `tile`'s innermost level states complete after [`Tile::state_held_values_complete`],
    /// which keeps the tile valid.
    fn stated_after_held_values(tile: &mut Tile) -> Predicate {
        assert!(validate_tile(tile), "{tile:?}");
        tile.state_held_values_complete(&Tiling::held_by(tile));
        assert!(validate_tile(tile), "{tile:?}");
        let mut level = &*tile;
        while let Tile::DataFunction {
            codomain,
            domain_predicate,
            ..
        } = level
        {
            if !codomain.is_data_function() {
                return domain_predicate.clone();
            }
            level = codomain;
        }
        unreachable!("the tile is a collection: {tile:?}")
    }

    /// A key whose scalar has not arrived is not stated complete, and is once the scalar merges
    /// into the tile.
    #[test]
    fn a_held_key_whose_scalar_has_not_arrived_is_not_stated_complete() {
        let mut tile = one_open_key(Tile::Scalar(ColumnValue::ints(vec![])));
        assert!(stated_after_held_values(&mut tile).is_false());
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        tile.deepest_values_mut()
            .merge(Tile::Scalar(ColumnValue::ints(vec![10])), &tiling);
        let stated = stated_after_held_values(&mut tile);
        assert!(
            same_region(&stated, &Predicate::point(Value::UInt(0))),
            "{stated:?}"
        );
    }

    /// A key whose record of scalars holds one field and not the other is not stated complete,
    /// and is once the other field merges into the tile.
    #[test]
    fn a_held_key_whose_record_is_partly_filled_is_not_stated_complete() {
        let record = |x: Vec<i64>, y: Vec<i64>| {
            Tile::record(HashMap::from([
                ("x".into(), Tile::Scalar(ColumnValue::ints(x))),
                ("y".into(), Tile::Scalar(ColumnValue::ints(y))),
            ]))
        };
        let mut tile = one_open_key(record(vec![10], vec![]));
        assert!(stated_after_held_values(&mut tile).is_false());
        let values_tiling = Tiling::held_by(tile.deepest_values());
        tile.deepest_values_mut()
            .merge(record(vec![], vec![20]), &values_tiling);
        let stated = stated_after_held_values(&mut tile);
        assert!(
            same_region(&stated, &Predicate::point(Value::UInt(0))),
            "{stated:?}"
        );
    }

    /// A field whose cell at a row was released holds its cell at each other row, so the
    /// released cell keeps no key open. Keys `0, 1` hold `y` at key `1` only, its cell at key `0`
    /// released; they are stated complete once `x` merges into the tile.
    #[test]
    fn a_released_cell_leaves_its_key_stated_complete_once_the_others_arrive() {
        let record = |x: Vec<i64>, y: Vec<i64>, released: &[usize]| Tile::Record {
            fields: HashMap::from([
                ("x".into(), Tile::Scalar(ColumnValue::ints(x))),
                ("y".into(), Tile::Scalar(ColumnValue::ints(y))),
            ]),
            absent: released
                .iter()
                .map(|&row| ("y".into(), BitSet::from_iter([row])))
                .collect(),
        };
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(record(vec![], vec![21], &[0])),
            Predicate::False,
            BitSet::new(),
        );
        assert!(stated_after_held_values(&mut tile).is_false());
        let values = record(vec![10, 11], vec![], &[]);
        let tiling = Tiling::held_by(&values);
        tile.deepest_values_mut().merge(values, &tiling);
        let stated = stated_after_held_values(&mut tile);
        let keys = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1])));
        assert!(same_region(&stated, &keys), "{stated:?}");
    }

    /// Beneath an enclosing level of rows `7, 8`, whose rows hold different numbers of keys,
    /// the keys are not stated complete before their scalars arrive, and each is stated complete
    /// under its row once they merge into the tile.
    #[test]
    fn held_keys_beneath_a_level_are_stated_once_their_scalars_arrive() {
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7, 8])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![0, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert!(stated_after_held_values(&mut tile).is_false());
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        tile.deepest_values_mut()
            .merge(Tile::Scalar(ColumnValue::ints(vec![10, 11, 12])), &tiling);
        let stated = stated_after_held_values(&mut tile);
        let under = |row: u64, keys: Vec<u64>| {
            Predicate::qualified(
                Predicate::exactly(&[Value::UInt(row)]),
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(keys))),
            )
        };
        let expected = under(7, vec![0]).union(&under(8, vec![0, 1]));
        assert!(same_region(&stated, &expected), "{stated:?}");
    }

    // ── The keys compaction removes ───────────────────────────────────────────

    /// Keys `0, 1` under each of two enclosing rows, with `deleted` marking column indices.
    fn two_rows_of_two_keys(deleted: &[usize]) -> Tile {
        Tile::DataFunction {
            row_starts: vec![0, 2],
            domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1]))),
            codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11, 20, 21]))),
            domain_predicate: Predicate::False,
            deleted: deleted.iter().copied().collect(),
            keys_follow_beneath: KeysFollow::Unstated,
        }
    }

    /// A collection over one row names its deleted keys.
    #[test]
    fn deleted_keys_guard_names_a_single_row_collections_deleted_keys() {
        let mut deleted = BitSet::new();
        deleted.insert(1);
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11, 12]))),
            Predicate::False,
            deleted,
        );
        let Some(TileGuard::Function(FunctionGuard::Domain(p))) =
            tile.deleted_keys_guard(&Tiling::held_by(&tile))
        else {
            panic!("the deleted key is named");
        };
        assert!(
            p.contains(&Value::UInt(1)) && !p.contains(&Value::UInt(0)),
            "{p:?}"
        );
    }

    /// A deleted key under one of several enclosing rows has no exact guard: a `Domain` guard
    /// names it under every row.
    #[test]
    #[should_panic(expected = "a `Domain` guard would release that key under every row")]
    fn deleted_keys_guard_refuses_a_key_deleted_under_one_of_several_rows() {
        two_rows_of_two_keys(&[1])
            .deleted_keys_guard(&Tiling::held_by(&two_rows_of_two_keys(&[1])));
    }

    /// A key deleted inside a variant arm's collection is named by its path through the record
    /// row that holds it, beneath the arm's tag.
    #[test]
    fn deleted_keys_guard_names_a_deleted_variant_item_under_its_logical_record_row() {
        use crate::{ccl::TagMap, interpreter::UnionArm};
        let mut missing = BitSet::new();
        missing.insert(0);
        let mut deleted = BitSet::new();
        deleted.insert(0);
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7, 8])),
            Box::new(Tile::Record {
                fields: [
                    ("id".into(), Tile::Scalar(ColumnValue::ints(vec![70, 80]))),
                    (
                        "variant".into(),
                        Tile::Union(TagMap::from_positional(vec![UnionArm {
                            rows: vec![0],
                            tile: Tile::data_function(
                                Tile::Scalar(ColumnValue::UInts(vec![3])),
                                Box::new(Tile::Scalar(ColumnValue::ints(vec![30]))),
                                Predicate::False,
                                deleted,
                            ),
                        }])),
                    ),
                ]
                .into(),
                absent: [("variant".into(), missing)].into(),
            }),
            Predicate::False,
            BitSet::new(),
        );
        assert!(validate_tile(&tile));
        let path = Predicate::qualified(
            Predicate::point(Value::UInt(8)),
            Predicate::point(Value::UInt(3)),
        );
        let expected = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                ("id".into(), TileGuard::Scalar(Predicate::False)),
                (
                    "variant".into(),
                    TileGuard::Union(TagMap::from_positional(vec![TileGuard::Function(
                        FunctionGuard::Domain(path),
                    )])),
                ),
            ]
            .into(),
        ))));
        assert_eq!(
            tile.deleted_keys_guard(&Tiling::held_by(&tile)),
            Some(expected)
        );
    }

    /// A key deleted inside one group is named by its path, so the same key under the
    /// group's sibling is left alone.
    #[test]
    fn deleted_keys_guard_names_a_nested_deleted_key_by_its_path() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(two_rows_of_two_keys(&[1])),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile
            .deleted_keys_guard(&Tiling::held_by(&tile))
            .expect("the deleted key is named");
        let path = |outer: u64, inner: u64| [Value::UInt(outer), Value::UInt(inner)];
        assert!(guard.covers_path(&path(0, 1)), "{guard:?}");
        assert!(!guard.covers_path(&path(1, 1)), "{guard:?}");
        assert!(!guard.covers_path(&path(0, 0)), "{guard:?}");
    }

    // ── Merging a collection delivered row by row ─────────────────────────────

    /// One enclosing row's group, for a collection of collections.
    fn one_group(row: u64, inner: Vec<u64>, values: Vec<i64>) -> Tile {
        Tile::data_function(
            Tile::from_uints(vec![row]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(inner),
                Box::new(Tile::Scalar(ColumnValue::ints(values))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    // ── Three collection levels ───────────────────────────────────────────────

    /// One `A` key's contribution: the key, then its `B` keys, each with its `C` entries.
    type ThreeLevelGroup<'a> = (u64, &'a [(u64, &'a [(u64, i64)])]);

    /// `A ⤇ B ⤇ C ⤇ Int`, every group named.
    ///
    /// The chain the one-node-per-level representation exists for: each level's
    /// `row_starts` counts the level above's keys, so the pairing is checked three deep.
    fn three_levels(groups: &[ThreeLevelGroup<'_>], outer_pred: Predicate) -> Tile {
        let (mut b_starts, mut b_keys) = (Vec::new(), Vec::new());
        let (mut c_starts, mut c_keys, mut values) = (Vec::new(), Vec::new(), Vec::new());
        for (_, bs) in groups {
            b_starts.push(b_keys.len());
            for (bk, cs) in *bs {
                b_keys.push(*bk);
                c_starts.push(c_keys.len());
                for (ck, v) in *cs {
                    c_keys.push(*ck);
                    values.push(*v);
                }
            }
        }
        let c = Tile::grouped(
            c_starts,
            Tile::from_uints(c_keys),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            Predicate::False,
            BitSet::new(),
        );
        let b = Tile::grouped(
            b_starts,
            Tile::from_uints(b_keys),
            Box::new(c),
            Predicate::False,
            BitSet::new(),
        );
        Tile::data_function(
            Tile::from_uints(groups.iter().map(|(k, _)| *k).collect()),
            Box::new(b),
            outer_pred,
            BitSet::new(),
        )
    }

    /// A three-level fixture: `A=10` over `B=1,2`, `A=20` over `B=3`.
    fn abc() -> Tile {
        three_levels(
            &[
                (10, &[(1, &[(100, 1)]), (2, &[(200, 2), (201, 3)])]),
                (20, &[(3, &[(300, 4)])]),
            ],
            Predicate::False,
        )
    }

    /// A key is there only through what it maps to, so a release naming everything beneath
    /// a key drops the key, and one naming part of it keeps the key, however little that
    /// leaves beneath: the tile then says nothing unreleased lies there, which is true.
    #[test]
    fn a_codomain_release_drops_only_the_keys_it_names_whole() {
        // 0 ↦ {1, 2}, 1 ↦ {3}, 2 ↦ {3, 9}; key 0 and key 2 complete.
        let tile = || {
            two_level_uint_int(
                vec![0, 1, 2],
                vec![0, 2, 3],
                vec![1, 2, 3, 3, 9],
                vec![10, 20, 30, 31, 90],
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 2]))),
            )
        };
        let keys_left = |guard: TileGuard| {
            let mut t = tile();
            t.remove_guarded(guard, &Tiling::held_by(&t));
            t.compact();
            match t {
                Tile::DataFunction { domain, .. } => domain,
                other => panic!("a collection stays a collection: {other:?}"),
            }
        };
        let codomain = |pred: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(pred),
            ))))
        };
        // Part of what lies beneath every key, though it empties key 0.
        assert_eq!(
            keys_left(codomain(Predicate::at_or_below(Value::UInt(5)))),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])))
        );
        // Everything beneath key 0.
        assert_eq!(
            keys_left(codomain(Predicate::qualified(
                Predicate::point(Value::UInt(0)),
                Predicate::True
            ))),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![1, 2])))
        );
        // Everything beneath every key.
        assert_eq!(
            keys_left(codomain(Predicate::True)),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![])))
        );
    }

    /// Two rows, `0 ↦ {10, 11}` and `1 ↦ {10}`, nothing stated complete.
    fn two_rows() -> Tile {
        two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 10],
            vec![1, 2, 3],
            Predicate::False,
        )
    }

    /// One row's group taken out as a collection of its own.
    fn group(keys: Vec<u64>, values: Vec<i64>, stated: Predicate) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys)),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            stated,
            BitSet::new(),
        )
    }

    #[test]
    fn qualifying_columns_only_reads_parent_paths_for_nonempty_statements() {
        let calls = std::cell::Cell::new(0);
        let rows = std::cell::LazyCell::new(|| {
            calls.set(calls.get() + 1);
            Predicate::point(Value::UInt(7))
        });
        Tile::from_uints(vec![1]).qualify_under_rows(&rows);
        group(vec![], vec![], Predicate::False).qualify_under_rows(&rows);
        assert_eq!(calls.get(), 0);
        for _ in 0..2 {
            let mut closed = group(vec![], vec![], Predicate::True);
            closed.qualify_under_rows(&rows);
            let statement = closed.level_statement();
            assert!(statement.contains_path(&[Value::UInt(7), Value::UInt(1)]));
            assert!(!statement.contains_path(&[Value::UInt(8), Value::UInt(1)]));
        }
        assert_eq!(calls.get(), 1);
    }

    /// The path to one key, read up the levels above it, is the one `paths_at` gives it, an
    /// empty row in between included.
    #[test]
    fn the_path_to_a_key_is_the_one_paths_at_gives() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 2, 2],
                Tile::Scalar(ColumnValue::ints(vec![10, 20, 30, 40])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![5, 6, 7, 8]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        for level in [CurryLevel::OUTERMOST, CurryLevel::new(1)] {
            let paths = tile.paths_at(level);
            for (index, path) in paths.iter().enumerate() {
                assert_eq!(&tile.path_to(level, index), path, "key {index} of {level}");
            }
        }
    }

    #[test]
    fn mapping_groups_uses_the_full_parent_path_for_inherited_and_local_completion() {
        let level = CurryLevel::new(2);
        let mut tile = three_levels(
            &[(10, &[(1, &[])]), (20, &[(1, &[(7, 42)])])],
            Predicate::point(Value::UInt(10)),
        );
        let here = [Value::UInt(20), Value::UInt(1), Value::UInt(7)];
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile.values_at_mut(level)
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::exactly(&here);
        let empty = three_levels(&[], Predicate::False).values_at(level).clone();
        let mut visited = Vec::new();
        let rebuilt = tile.map_groups(
            level,
            empty,
            &mut |path, group| {
                visited.push((path.to_vec(), group.level_statement()));
                group.into_owned()
            },
            &Tiling::held_by(&tile),
        );
        assert_eq!(
            visited,
            vec![
                (vec![Value::UInt(10), Value::UInt(1)], Predicate::True),
                (
                    vec![Value::UInt(20), Value::UInt(1)],
                    Predicate::point(Value::UInt(7))
                ),
            ]
        );
        assert_eq!(rebuilt.paths_at(level), vec![here.to_vec()]);
        let stated = rebuilt.values_at(level).level_statement();
        assert!(stated.contains_path(&[Value::UInt(10), Value::UInt(1), Value::UInt(8)]));
        assert!(stated.contains_path(&here));
        assert!(!stated.contains_path(&[Value::UInt(20), Value::UInt(1), Value::UInt(8)]));
    }

    #[test]
    fn mapping_groups_borrows_the_root_and_keeps_the_empty_level_without_parents() {
        let tile = three_levels(&[], Predicate::False);
        let level = CurryLevel::new(2);
        let mut empty = tile.values_at(level).clone();
        empty.map_level_predicates(&mut |_, _| Predicate::True);
        let rebuilt = tile.map_groups(
            level,
            empty.clone(),
            &mut |_, _| unreachable!(),
            &Tiling::held_by(&tile),
        );
        assert_eq!(rebuilt.values_at(level), &empty);
        let root = tile.map_groups(
            CurryLevel::OUTERMOST,
            empty.clone(),
            &mut |path, group| {
                assert!(path.is_empty());
                assert!(matches!(group, Cow::Borrowed(input) if std::ptr::eq(input, &tile)));
                empty.clone()
            },
            &Tiling::held_by(&tile),
        );
        assert_eq!(root, empty);
    }

    /// At the outermost level the whole tile is the one group, so the rebuild is the group.
    #[test]
    fn regroup_beneath_at_the_outermost_level_is_the_one_group() {
        let replacement = group(vec![7], vec![70], Predicate::True);
        let rebuilt = two_rows().regroup_beneath(
            CurryLevel::OUTERMOST,
            Tile::Scalar(ColumnValue::ints(Vec::new())),
            &mut |_| replacement.clone(),
            &Tiling::held_by(&two_rows()),
        );
        assert_eq!(rebuilt, replacement);
    }

    /// The rebuild may change each row's keys: the groups' runs are re-cut around what each
    /// row now holds, the rows above stand, and each group's statement is read beneath its
    /// own row.
    #[test]
    fn regroup_beneath_recuts_the_runs_around_new_keys() {
        let rebuilt = two_rows().regroup_beneath(
            CurryLevel::new(1),
            group(Vec::new(), Vec::new(), Predicate::False),
            &mut |row| match row {
                0 => group(vec![5], vec![50], Predicate::False),
                _ => group(vec![6, 7], vec![60, 70], Predicate::True),
            },
            &Tiling::held_by(&two_rows()),
        );
        let levels = rebuilt.key_levels();
        assert_eq!(
            *levels[0].1,
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            "the rows stand"
        );
        assert_eq!(*levels[1].0, vec![0, 1]);
        assert_eq!(
            *levels[1].1,
            Tile::Scalar(ColumnValue::UInts(vec![5, 6, 7]))
        );
        let Tile::DataFunction {
            domain_predicate: stated,
            ..
        } = rebuilt.values_at(CurryLevel::new(1))
        else {
            panic!("the rebuilt level is a collection: {rebuilt:?}")
        };
        let at = |r: u64, k: u64| stated.contains_path(&[Value::UInt(r), Value::UInt(k)]);
        assert!(
            at(1, 6) && at(1, 7),
            "row 1's group said it is complete: {stated:?}"
        );
        assert!(!at(0, 5), "row 0's said nothing: {stated:?}");
        assert!(
            !at(0, 6),
            "row 1's statement stays beneath row 1: {stated:?}"
        );
    }

    /// With no rows there are no groups to run together, so the rebuilt level is the
    /// caller's empty level.
    #[test]
    fn regroup_beneath_with_no_rows_answers_the_empty_level() {
        let empty = two_level_uint_int(vec![], vec![], vec![], vec![], Predicate::False);
        let level = Tile::grouped(
            Vec::new(),
            Tile::Scalar(ColumnValue::UInts(Vec::new())),
            Box::new(Tile::Scalar(ColumnValue::ints(Vec::new()))),
            Predicate::True,
            BitSet::new(),
        );
        let rebuilt = empty.regroup_beneath(
            CurryLevel::new(1),
            level.clone(),
            &mut |row| unreachable!("no row {row} to rebuild"),
            &Tiling::held_by(&empty),
        );
        assert_eq!(*rebuilt.values_at(CurryLevel::new(1)), level);
    }

    /// `per_group` derives that empty level from the result's tiling.
    #[test]
    fn per_group_reads_the_empty_level_off_the_tiling() {
        let empty = two_level_uint_int(vec![], vec![], vec![], vec![], Predicate::False);
        use crate::ccl::BaseType;
        use crate::interpreter::Extent;
        let uint = Extent::Base(BaseType::UInt);
        let out = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let rebuilt = empty.per_group(&out, CurryLevel::new(1), &mut |row| {
            unreachable!("no row {row} to rebuild")
        });
        assert_eq!(
            *rebuilt.values_at(CurryLevel::new(1)),
            out.values_at(CurryLevel::new(1)).empty_at_no_rows()
        );
    }

    /// The predicate over a level's nodes admits the nodes `paths_at` names and no others, at
    /// the outermost level, where it is built from the keys, and beneath it.
    #[test]
    fn paths_predicate_admits_exactly_the_paths_of_a_level() {
        let by_paths = |tile: &Tile, level: CurryLevel| {
            Predicate::union_all(
                tile.paths_at(level)
                    .iter()
                    .map(|path| Predicate::exactly(path))
                    .collect(),
            )
        };
        let tile = two_rows();
        for level in [CurryLevel::OUTERMOST, CurryLevel::new(1)] {
            assert!(
                same_region(
                    &tile.paths_predicate(level, &Tiling::held_by(&tile)),
                    &by_paths(&tile, level)
                ),
                "{level}: {:?}",
                tile.paths_predicate(level, &Tiling::held_by(&tile))
            );
        }
        // Keys that are not a run, and keys of other types.
        let sparse = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7, 3, 4, 0, 9])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4, 5]))),
            Predicate::False,
            BitSet::new(),
        );
        assert!(same_region(
            &sparse.paths_predicate(CurryLevel::OUTERMOST, &Tiling::held_by(&sparse)),
            &by_paths(&sparse, CurryLevel::OUTERMOST)
        ));
        let words = Tile::data_function(
            Tile::strings(&["b", "a", "c"]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            Predicate::False,
            BitSet::new(),
        );
        assert!(same_region(
            &words.paths_predicate(CurryLevel::OUTERMOST, &Tiling::held_by(&words)),
            &by_paths(&words, CurryLevel::OUTERMOST)
        ));
    }

    /// Random three-level tiles, with empty groups and keys that are not runs: every level's
    /// predicate admits what the union of `exactly` over its paths admits.
    #[test]
    fn paths_predicate_agrees_with_the_paths_of_every_level_of_random_tiles() {
        let mut rng = Lcg(31);
        let mut next = |below: u64| rng.next(below);
        for _ in 0..200 {
            // A run of up to three distinct keys per row, from a random start.
            let level = |rows: usize, next: &mut dyn FnMut(u64) -> u64| {
                let (mut starts, mut keys) = (Vec::new(), Vec::new());
                for _ in 0..rows {
                    starts.push(keys.len());
                    let first = next(40);
                    keys.extend((0..next(4)).map(|i| first + 2 * i));
                }
                (starts, keys)
            };
            let top: Vec<u64> = (0..1 + next(4)).map(|i| 3 * i).collect();
            let (starts_2, keys_2) = level(top.len(), &mut next);
            let (starts_3, keys_3) = level(keys_2.len(), &mut next);
            let tile = Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(top)),
                Box::new(Tile::grouped(
                    starts_2,
                    Tile::Scalar(ColumnValue::UInts(keys_2)),
                    Box::new(Tile::grouped(
                        starts_3.clone(),
                        Tile::Scalar(ColumnValue::UInts(keys_3.clone())),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![0; keys_3.len()]))),
                        Predicate::False,
                        BitSet::new(),
                    )),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            );
            for depth in 0..3 {
                let level = CurryLevel::new(depth);
                let by_paths = Predicate::union_all(
                    tile.paths_at(level)
                        .iter()
                        .map(|path| Predicate::exactly(path))
                        .collect(),
                );
                assert!(
                    same_region(
                        &tile.paths_predicate(level, &Tiling::held_by(&tile)),
                        &by_paths
                    ),
                    "level {depth} of {tile:?}"
                );
            }
        }
    }

    #[test]
    fn paths_predicate_of_a_tile_without_keys_admits_nothing() {
        let empty = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            empty.paths_predicate(CurryLevel::OUTERMOST, &Tiling::held_by(&empty)),
            Predicate::False
        );
    }

    /// At the outermost level the group is the tile itself, borrowed; past the rows a tile
    /// holds there is no group.
    #[test]
    fn group_at_borrows_the_outermost_group_and_has_none_past_the_rows() {
        let tile = two_rows();
        let whole = tile
            .group_at(CurryLevel::OUTERMOST, 0)
            .expect("the one group");
        assert!(matches!(whole, Cow::Borrowed(_)));
        assert_eq!(*whole, tile);
        assert!(tile.group_at(CurryLevel::new(1), 2).is_none());
    }

    /// At the outermost level a dropped key takes its whole group with it.
    #[test]
    fn retain_paths_at_the_outermost_level_drops_a_key_with_its_group() {
        let mut tile = two_rows();
        tile.retain_paths(CurryLevel::OUTERMOST, &|p: &[Value]| p != [Value::UInt(0)]);
        assert_eq!(
            tile.paths_at(CurryLevel::new(1)),
            vec![vec![Value::UInt(1), Value::UInt(10)]]
        );
    }

    /// Three levels down, each level's mask is read against the survivors of the one above,
    /// so one entry goes and its siblings and cousins stay.
    #[test]
    fn retain_paths_reads_whole_paths_three_levels_down() {
        let mut tile = abc();
        let gone = [Value::UInt(10), Value::UInt(2), Value::UInt(200)];
        tile.retain_paths(CurryLevel::new(2), &|p: &[Value]| p != gone);
        let u = |v: [u64; 3]| v.iter().map(|k| Value::UInt(*k)).collect::<Vec<_>>();
        assert_eq!(
            tile.paths_at(CurryLevel::new(2)),
            vec![u([10, 1, 100]), u([10, 2, 201]), u([20, 3, 300])]
        );
        assert!(validate_tile(&tile));
    }

    /// `group_at` restates a group over its own paths, and `regroup_beneath` puts it back
    /// beneath its row.
    #[test]
    fn group_at_and_regroup_beneath_round_trip() {
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 10],
            vec![1, 2, 3],
            Predicate::False,
        );
        // Level 1 states row 0's key 10 complete, and nothing under row 1.
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = codomain.as_mut()
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::exactly(&[Value::UInt(0), Value::UInt(10)]);

        let level = CurryLevel::new(1);
        let group = |row: usize| tile.group_at(level, row).unwrap().into_owned();
        let pred_of = |t: &Tile| match t {
            Tile::DataFunction {
                domain_predicate, ..
            } => domain_predicate.clone(),
            _ => unreachable!(),
        };
        assert_eq!(pred_of(&group(0)), Predicate::point(Value::UInt(10)));
        assert_eq!(pred_of(&group(1)), Predicate::False);

        let rebuilt = tile.regroup_beneath(
            level,
            group(0),
            &mut |row| group(row),
            &Tiling::held_by(&tile),
        );
        let stated = pred_of(rebuilt.values_at(level));
        assert!(
            stated.contains_path(&[Value::UInt(0), Value::UInt(10)]),
            "{stated:?}"
        );
        assert!(
            !stated.contains_path(&[Value::UInt(1), Value::UInt(10)]),
            "{stated:?}"
        );
        assert_eq!(rebuilt.key_levels(), tile.key_levels());
    }

    /// `retain_paths` filters by whole path, so a key dropped beneath one row stays beneath
    /// another.
    #[test]
    fn retain_paths_reads_whole_paths() {
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 10],
            vec![1, 2, 3],
            Predicate::False,
        );
        tile.retain_paths(CurryLevel::new(1), &|p: &[Value]| {
            p.len() == 1 || p != [Value::UInt(1), Value::UInt(10)]
        });
        assert_eq!(
            tile.paths_at(CurryLevel::new(1)),
            vec![
                vec![Value::UInt(0), Value::UInt(10)],
                vec![Value::UInt(0), Value::UInt(11)],
            ]
        );
    }

    /// A two-level tile keyed by a union: tag 0 holds outer keys 0 and 1, each with one
    /// inner row.
    fn union_keyed(outer_pred: Predicate) -> (Tile, Tiling) {
        use crate::ccl::{BaseType, TagMap};
        use crate::interpreter::Extent;
        let domain = Tile::positional_union(
            &[0, 0],
            vec![
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Tile::Scalar(ColumnValue::UInts(vec![])),
            ],
        );
        let tile = Tile::data_function(
            domain,
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![10, 20]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                Predicate::False,
                BitSet::new(),
            )),
            outer_pred,
            BitSet::new(),
        );
        let uint = Extent::Base(BaseType::UInt);
        let tiling = Tiling::data_function(
            Extent::Union(TagMap::from_positional(vec![uint.clone(), uint.clone()])),
            Tiling::data_function(uint, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        (tile, tiling)
    }

    /// The guard a union-keyed nested tile releases is well formed against its tiling, which
    /// `TileProducer::release` asserts, whether its outer level states nothing or part.
    #[test]
    fn a_union_keyed_tiles_guard_tiles_as_it_does() {
        use crate::ccl::TagMap;
        let partial = Predicate::over_every_tag(TagMap::from_positional(vec![
            Predicate::at_or_below(Value::UInt(0)),
            Predicate::False,
        ]));
        for stated in [Predicate::False, partial] {
            let (tile, tiling) = union_keyed(stated);
            let guard = tile.to_guard(&Tiling::held_by(&tile));
            assert!(guard.check_from(&tiling), "{guard:?} against {tiling}");
        }
    }

    /// An empty column beneath a key its level calls settled is invalid, whether the
    /// statement names the key alone or by the path that reaches it.
    #[test]
    fn an_empty_column_under_a_settled_key_is_invalid_by_its_path() {
        let tile = |inner_statement: Predicate| Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::from_uints(vec![0])),
            codomain: Box::new(Tile::DataFunction {
                row_starts: vec![0],
                domain: Box::new(Tile::from_uints(vec![5])),
                codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                domain_predicate: inner_statement,
                deleted: BitSet::new(),
                keys_follow_beneath: KeysFollow::Unstated,
            }),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        assert!(
            !valid_over(&tile(Predicate::True), 1),
            "an unqualified statement settles key 5, so its empty column is invalid"
        );
        let qualified = Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True);
        assert!(
            !valid_over(&tile(qualified), 1),
            "the same key settled under row 0 by a qualified statement"
        );
    }

    /// Completeness is downward-closed, so a group taken out beneath a key the outermost
    /// level calls complete is complete, though the levels between state nothing.
    #[test]
    fn a_group_beneath_a_complete_grandparent_is_complete() {
        let tile = three_levels(&[(10, &[(1, &[(100, 1)])])], Predicate::True);
        let group = tile
            .group_at(CurryLevel::new(2), 0)
            .expect("row 0 of level 1 is there");
        let Tile::DataFunction {
            domain_predicate, ..
        } = group.as_ref()
        else {
            panic!("a group is a collection: {group:?}")
        };
        assert_eq!(domain_predicate, &Predicate::True);
    }

    /// The pairing rule holds at every level, not just the outermost: each level is one run
    /// of keys per row of the level above, and the values are one entry per innermost key.
    #[test]
    fn three_levels_pair_at_every_level() {
        assert!(validate_tile(&abc()));
    }

    /// The check reaches the third level: a `C` run count that disagrees with `B`'s key
    /// count is rejected even though the two levels above it agree.
    #[test]
    fn a_third_level_at_the_wrong_row_count_is_rejected() {
        let Tile::DataFunction { codomain, .. } = abc() else {
            unreachable!()
        };
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain: c,
            ..
        } = *codomain
        else {
            unreachable!()
        };
        // `B` keeps its three keys; `C` is rebuilt over two rows instead of three.
        let Tile::DataFunction {
            domain: c_domain,
            codomain: c_values,
            ..
        } = *c
        else {
            unreachable!()
        };
        let short = Tile::DataFunction {
            row_starts: vec![0, 1],
            domain: c_domain,
            codomain: c_values,
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        let b = Tile::DataFunction {
            row_starts,
            domain,
            codomain: Box::new(short),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        assert!(
            !valid_over(&b, 1),
            "C stands over two rows, B has three keys"
        );
    }

    /// An element three levels down is named by its whole path, and the chain walk reports
    /// the level it lives on.
    #[test]
    fn three_levels_name_each_element_by_its_path() {
        let tile = abc();
        assert_eq!(tile.innermost_depth(), Some(2), "C is two levels in from A");
        assert_eq!(
            tile.row_paths_at(3),
            vec![
                vec![Value::UInt(10), Value::UInt(1), Value::UInt(100)],
                vec![Value::UInt(10), Value::UInt(2), Value::UInt(200)],
                vec![Value::UInt(10), Value::UInt(2), Value::UInt(201)],
                vec![Value::UInt(20), Value::UInt(3), Value::UInt(300)],
            ],
            "each `C` key extends its `B` key's path, which extends its `A` key's"
        );
        assert_eq!(
            tile.values_at(CurryLevel::new(2)).rows(),
            3,
            "`C` stands over `B`'s three keys"
        );
    }

    /// A delivery that re-states a key two levels down grows the innermost group, and the
    /// levels above it keep their keys: the merge matches keys at each level down to the one
    /// that repeated.
    #[test]
    fn merging_three_levels_grows_the_innermost_group() {
        let mut tile = three_levels(&[(10, &[(1, &[(100, 1)])])], Predicate::False);
        tile.merge(
            three_levels(&[(10, &[(1, &[(200, 2)])])], Predicate::False),
            &Tiling::held_by(&tile),
        );

        assert_eq!(
            tile.row_paths_at(3),
            vec![
                vec![Value::UInt(10), Value::UInt(1), Value::UInt(100)],
                vec![Value::UInt(10), Value::UInt(1), Value::UInt(200)],
            ],
            "one `A` key over one `B` key over both deliveries' `C` entries"
        );
        assert!(validate_tile(&tile));
    }

    /// The same delivery shape one level up: a re-stated `A` key carrying a new `B` key
    /// grows the middle level rather than repeating `A`.
    #[test]
    fn merging_three_levels_grows_a_middle_group() {
        let mut tile = three_levels(&[(10, &[(1, &[(100, 1)])])], Predicate::False);
        tile.merge(
            three_levels(&[(10, &[(2, &[(200, 2)])])], Predicate::False),
            &Tiling::held_by(&tile),
        );

        let Tile::DataFunction { domain, .. } = &tile else {
            unreachable!()
        };
        assert_eq!(
            domain.len(),
            1,
            "`A` grew rather than repeating: {domain:?}"
        );
        assert_eq!(
            tile.row_paths_at(2),
            vec![
                vec![Value::UInt(10), Value::UInt(1)],
                vec![Value::UInt(10), Value::UInt(2)],
            ],
            "both `B` keys sit under the one `A` key"
        );
        assert!(validate_tile(&tile));
    }

    /// Matching keys joins a group that grew; it does not absorb a position delivered
    /// twice. Two deliveries naming the same innermost key are one position claimed twice,
    /// which the release contract forbids, and the recursion stops at the level whose
    /// values hold none so `valid_over` still sees the repeat.
    #[test]
    #[cfg_attr(
        not(debug_assertions),
        ignore = "pins the merge's `debug_assert!` on `validate_tile`"
    )]
    #[should_panic(expected = "Invalid tile after merge")]
    fn merging_three_levels_still_rejects_a_repeated_element() {
        let mut tile = three_levels(&[(10, &[(1, &[(100, 1)])])], Predicate::False);
        tile.merge(
            three_levels(&[(10, &[(1, &[(100, 2)])])], Predicate::False),
            &Tiling::held_by(&tile),
        );
    }

    /// A release names a level by its depth, and compaction reaches it. Releasing a `C`
    /// key is two `Codomain` steps in, and the key is physically gone afterwards.
    #[test]
    fn compacting_reaches_the_third_level() {
        let mut tile = abc();
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Codomain(Box::new(TileGuard::Function(FunctionGuard::Domain(
                    Predicate::at_or_below(Value::UInt(200)),
                )))),
            )))),
            &Tiling::held_by(&tile),
        );
        tile.compact();

        assert_eq!(
            tile.row_paths_at(3),
            vec![
                vec![Value::UInt(10), Value::UInt(2), Value::UInt(201)],
                vec![Value::UInt(20), Value::UInt(3), Value::UInt(300)],
            ],
            "the `C` keys at or below 200 are gone, and `B=1` is left holding nothing"
        );
        assert!(
            validate_tile(&tile),
            "an emptied group is still a key: {tile:?}"
        );
    }

    /// Filtering the innermost level of three keeps every key above it, so a `B` key whose
    /// `C` entries all go keeps its identity and holds an empty group.
    #[test]
    fn retaining_innermost_keys_of_three_empties_rather_than_removes() {
        let mut tile = abc();
        let innermost = tile
            .innermost_depth()
            .unwrap_or_else(|| unreachable!("three levels"));
        // Keep only `C` keys 201 and 300 — `B=1`'s only entry goes.
        tile.values_at_mut(CurryLevel::new(innermost))
            .retain_keys(&(0..4).map(|k| k >= 2).collect::<Vec<bool>>());

        assert_eq!(
            tile.row_paths_at(2),
            vec![
                vec![Value::UInt(10), Value::UInt(1)],
                vec![Value::UInt(10), Value::UInt(2)],
                vec![Value::UInt(20), Value::UInt(3)],
            ],
            "every `B` key survives the filter that emptied one of them"
        );
        assert_eq!(
            tile.values_at(CurryLevel::new(2)).row_run(0),
            (0, 0),
            "`B=1` holds nothing"
        );
        assert!(validate_tile(&tile));
    }

    /// Releasing exactly what a three-level tile's guard names leaves nothing live.
    #[test]
    fn releasing_a_three_level_guard_round_trips() {
        let mut tile = abc();
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard, &Tiling::held_by(&tile));
        tile.compact();

        assert!(
            tile.row_paths_at(3).is_empty(),
            "every element the guard named is gone: {tile:?}"
        );
        assert!(validate_tile(&tile));
    }

    // ── A record between two collection levels ────────────────────────────

    /// One `K` key's contribution: the key, the `n` value this delivery carries for it,
    /// and the `xs` entries under it.
    type RecordGroup<'a> = (u64, Option<i64>, &'a [(u64, i64)]);

    /// `K ⤇ {n: Int, xs: (J ⤇ Int)}`, one `K` key per group.
    ///
    /// A record component may hold **a collection per row** rather than a value per row:
    /// `xs` restates the rows it sits under as its own outermost level, so each row keys a
    /// group of its own. That is the shape a product value takes inside a codomain, and the
    /// alternative — one materialized map per cell — is what it exists to avoid.
    ///
    /// `n` is the record's scalar field, one value per `K` key. `None` is a delivery that
    /// does not carry it, which is what a repeat of a key it already stated must do.
    fn record_between_levels(
        groups: &[RecordGroup<'_>],
        outer_pred: Predicate,
        inner_pred: Predicate,
    ) -> Tile {
        let mut starts = Vec::new();
        let mut inner_keys = Vec::new();
        let mut inner_values = Vec::new();
        for (_, _, entries) in groups {
            starts.push(inner_keys.len());
            inner_keys.extend(entries.iter().map(|(k, _)| *k));
            inner_values.extend(entries.iter().map(|(_, v)| *v));
        }
        let b = Tile::grouped(
            starts,
            Tile::from_uints(inner_keys),
            Box::new(Tile::Scalar(ColumnValue::ints(inner_values))),
            inner_pred,
            BitSet::new(),
        );
        Tile::data_function(
            Tile::from_uints(groups.iter().map(|(k, _, _)| *k).collect()),
            Box::new(Tile::record(HashMap::from([
                (
                    "n".into(),
                    Tile::Scalar(ColumnValue::ints(
                        groups.iter().filter_map(|(_, n, _)| *n).collect(),
                    )),
                ),
                ("xs".into(), b),
            ]))),
            outer_pred,
            BitSet::new(),
        )
    }

    /// The record's two fields, as the `n` column and `xs`'s `(domain, codomain)`.
    fn record_fields(tile: &Tile) -> (Vec<Value>, Vec<Value>, Vec<Value>) {
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("expected a collection, got {tile:?}");
        };
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            panic!("expected a record codomain, got {codomain:?}");
        };
        let n @ Tile::Scalar(_) = &fields["n"] else {
            panic!("expected a scalar at `n`, got {:?}", fields["n"]);
        };
        let Tile::DataFunction {
            domain, codomain, ..
        } = &fields["xs"]
        else {
            panic!("expected a collection at `xs`, got {:?}", fields["xs"]);
        };
        let values @ Tile::Scalar(_) = codomain.as_ref() else {
            panic!("expected scalar values under `xs`, got {codomain:?}");
        };
        let column = |c: &Tile| (0..c.len()).map(|i| c.index_at(i)).collect::<Vec<_>>();
        (column(n), column(domain), column(values))
    }

    /// `n` released under row 0 of `tile`: the row stays, holding no cell of `n`.
    fn with_n_released_under_row0(mut tile: Tile) -> Tile {
        let under_row0 =
            Predicate::qualified(Predicate::at_or_below(Value::UInt(0)), Predicate::True);
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    ("n".into(), TileGuard::Scalar(under_row0)),
                    (
                        "xs".into(),
                        TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                    ),
                ]),
            )))),
            &Tiling::held_by(&tile),
        );
        tile
    }

    /// The rows a record's field holds no cell at.
    fn absent_rows(tile: &Tile, field: &str) -> Vec<usize> {
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("expected a collection, got {tile:?}");
        };
        let Tile::Record { absent, .. } = codomain.as_ref() else {
            panic!("expected a record codomain, got {codomain:?}");
        };
        absent
            .get(field)
            .map_or(Vec::new(), |rows| rows.iter().collect())
    }

    /// A row delivered again without the cell its consumer released merges with the cell the
    /// consumer holds: the row takes it from the side holding it.
    #[test]
    fn a_row_regrown_without_its_released_cell_merges_with_the_cell_held() {
        let mut held = record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        );
        let regrown = with_n_released_under_row0(record_between_levels(
            &[(0, Some(1), &[(101, 11)])],
            Predicate::False,
            Predicate::False,
        ));
        assert_eq!(absent_rows(&regrown, "n"), vec![0]);
        held.merge(regrown, &Tiling::held_by(&held));
        let (n, domain, values) = record_fields(&held);
        assert_eq!(
            n,
            vec![Value::int(1), Value::int(2)],
            "row 0 keeps the cell held"
        );
        assert_eq!(
            domain,
            vec![Value::UInt(100), Value::UInt(101), Value::UInt(200)],
            "row 0's collection grows by the key delivered"
        );
        assert_eq!(values, vec![Value::int(10), Value::int(11), Value::int(20)]);
        assert_eq!(absent_rows(&held, "n"), Vec::<usize>::new());
    }

    /// Gathering rows carries the rows a field holds no cell at, each to wherever it goes.
    #[test]
    fn gathering_rows_carries_a_fields_absent_rows() {
        let tile = with_n_released_under_row0(record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        ));
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!()
        };
        let gathered = codomain.select_rows(&[1, 0, 0]);
        let Tile::Record { fields, absent } = &gathered else {
            panic!("expected a record, got {gathered:?}");
        };
        assert_eq!(fields["n"], Tile::Scalar(ColumnValue::ints(vec![2])));
        assert_eq!(absent.get("n"), Some(&BitSet::from_iter([1, 2])));
        assert_eq!(gathered.rows(), 3);

        let mut kept = (**codomain).clone();
        kept.retain_rows(&(0..2).map(|row| row == 0).collect::<Vec<bool>>());
        let Tile::Record { fields, absent } = &kept else {
            panic!("expected a record, got {kept:?}");
        };
        assert_eq!(fields["n"], Tile::Scalar(ColumnValue::ints(vec![])));
        assert_eq!(absent.get("n"), Some(&BitSet::from_iter([0])));
    }

    /// A row may hold no cell of a field once released, settled or not; the cells it holds
    /// and the rows it lacks together cover the rows exactly.
    #[test]
    fn a_field_absent_at_some_rows_holds_the_rest() {
        let settled = with_n_released_under_row0(record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::True,
            Predicate::False,
        ));
        assert!(validate_tile(&settled), "{settled:?}");
        let Tile::DataFunction { codomain, .. } = &settled else {
            unreachable!()
        };
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            unreachable!()
        };
        // Built as a literal: the constructor would refuse it.
        let overfull = Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::from_uints(vec![0, 1])),
            codomain: Box::new(Tile::Record {
                fields: HashMap::from([
                    ("n".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                    ("xs".into(), fields["xs"].clone()),
                ]),
                absent: HashMap::from([("n".into(), BitSet::from_iter([0]))]),
            }),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        assert!(
            !validate_tile(&overfull),
            "a row both holding a cell and lacking one: {overfull:?}"
        );
    }

    /// A keyless field's cell beneath a level is released at its row. A release naming `n`
    /// under row 0 alone leaves the row, which still holds `xs`, holding no cell of `n`; once
    /// `xs` is released under row 0 too, the row is whole and goes.
    #[test]
    fn a_keyless_field_is_released_at_its_row() {
        let row0 = Predicate::at_or_below(Value::UInt(0));
        let under_row0 = Predicate::qualified(row0, Predicate::True);
        let tile = record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        );
        let n_alone = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                ("n".into(), TileGuard::Scalar(under_row0.clone())),
                (
                    "xs".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                ),
            ]),
        ))));
        let mut released = tile.clone();
        released.remove_guarded(n_alone.clone(), &Tiling::held_by(&released));
        let (n, domain, _) = record_fields(&released);
        assert_eq!(n, vec![Value::int(2)], "row 0's cell of `n` is gone");
        assert_eq!(domain.len(), 2, "both rows stay, each still holding `xs`");
        let Tile::DataFunction { codomain, .. } = &released else {
            unreachable!()
        };
        let Tile::Record { absent, .. } = codomain.as_ref() else {
            panic!("expected a record codomain, got {codomain:?}");
        };
        assert_eq!(absent.get("n"), Some(&BitSet::from_iter([0])));

        let xs_too = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                ("n".into(), TileGuard::Scalar(Predicate::False)),
                (
                    "xs".into(),
                    TileGuard::Function(FunctionGuard::Domain(under_row0)),
                ),
            ]),
        ))));
        released.remove_guarded(n_alone.union(&xs_too), &Tiling::held_by(&released));
        released.compact();
        let expected = record_between_levels(
            &[(1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        );
        assert_eq!(record_fields(&released), record_fields(&expected));
    }

    /// Under a row still open, a level of scalars names the keys its statement calls complete
    /// under that row, held or not, and none under another row.
    #[test]
    fn an_open_rows_stated_keys_are_named_under_that_row() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let from_three = Predicate::True.minus(&Predicate::at_or_below(Value::UInt(2)));
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4, 3])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 40, 31]))),
                Predicate::qualified(point(0), from_three),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let at = |row: u64, key: u64| [Value::UInt(row), Value::UInt(key)];
        assert!(guard.covers_path(&at(0, 4)), "a held key: {guard:?}");
        assert!(
            guard.covers_path(&at(0, 7)),
            "a key row 0 states complete and never receives: {guard:?}"
        );
        assert!(
            !guard.covers_path(&at(0, 2)),
            "a key row 0 may still receive: {guard:?}"
        );
        assert!(guard.covers_path(&at(1, 3)), "a held key: {guard:?}");
        assert!(
            !guard.covers_path(&at(1, 7)),
            "row 1 states nothing, so only what it holds is named: {guard:?}"
        );
    }

    /// Under a row still open, a level whose values hold a level names whole each key its
    /// statement calls complete under that row and the row does not hold, and no key it holds
    /// open.
    #[test]
    fn an_open_rows_stated_keys_are_named_whole_above_a_level() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let from_five = Predicate::True.minus(&Predicate::at_or_below(Value::UInt(4)));
        // Row 0 holds keys 3 and 4 at level 1, each over a group still open at level 2.
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::Scalar(ColumnValue::UInts(vec![0, 0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 40]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::qualified(point(0), from_five),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let at = |path: &[u64]| path.iter().map(|k| Value::UInt(*k)).collect::<Vec<_>>();
        assert!(guard.covers_path(&at(&[0, 7])), "{guard:?}");
        assert!(guard.covers_path(&at(&[0, 7, 2])), "{guard:?}");
        assert!(
            !guard.covers_path(&at(&[0, 3])),
            "key 3's group is open: {guard:?}"
        );
        assert!(
            !guard.covers_path(&at(&[0, 2])),
            "row 0 may still receive key 2: {guard:?}"
        );
    }

    /// A level's statement qualified by rows the tile holds no key of is named by path: those
    /// rows' keys are released, and no other row's.
    #[test]
    fn a_statement_beneath_rows_not_held_is_named_by_path() {
        let rows = |from: u64, to: u64| {
            Predicate::True
                .minus(&Predicate::at_or_below(Value::UInt(to)))
                .union(&Predicate::at_or_below(Value::UInt(from)))
        };
        let from_three = Predicate::True.minus(&Predicate::at_or_below(Value::UInt(2)));
        let four_and_five = Predicate::True.minus(&rows(3, 5));
        // Rows 4 and 5 are held and whole; rows 1 to 3 hold nothing, and their keys from 3 are
        // stated complete.
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![4, 5])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![40, 50]))),
                Predicate::qualified(Predicate::True.minus(&rows(0, 3)), from_three).union(
                    &Predicate::qualified(four_and_five.clone(), Predicate::True),
                ),
                BitSet::new(),
            )),
            four_and_five,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let at = |row: u64, key: u64| [Value::UInt(row), Value::UInt(key)];
        assert!(guard.covers_path(&at(2, 7)), "{guard:?}");
        assert!(guard.covers_path(&at(4, 3)), "{guard:?}");
        assert!(
            !guard.covers_path(&at(2, 1)),
            "row 2 may still receive key 1: {guard:?}"
        );
        assert!(
            !guard.covers_path(&at(6, 7)),
            "row 6 is stated nowhere: {guard:?}"
        );
    }

    /// A tile whose held keys form a prefix names a statement about a row it does not hold by
    /// path too.
    #[test]
    fn a_prefix_tile_names_a_statement_beneath_a_row_not_held() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                Predicate::qualified(point(1), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let at = |row: u64, key: u64| [Value::UInt(row), Value::UInt(key)];
        assert!(guard.covers_path(&at(1, 5)), "{guard:?}");
        assert!(
            !guard.covers_path(&at(2, 5)),
            "row 2 is stated nowhere: {guard:?}"
        );
    }

    /// Two levels down, an arm is named as it is spelled: one qualified at every level above names
    /// keys under the rows it names, and one unqualified at the level between names keys under
    /// every outermost row, as it states them there.
    #[test]
    fn a_statement_two_levels_down_is_named_as_it_is_spelled() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![3])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                    Predicate::qualified(Predicate::qualified(point(0), point(5)), Predicate::True)
                        .union(&Predicate::qualified(point(7), Predicate::True)),
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let at = |path: &[u64]| path.iter().map(|k| Value::UInt(*k)).collect::<Vec<_>>();
        assert!(guard.covers_path(&at(&[0, 5, 9])), "{guard:?}");
        assert!(
            guard.covers_path(&at(&[9, 7, 0])),
            "the arm about key 7 states it under every outermost row: {guard:?}"
        );
        assert!(!guard.covers_path(&at(&[9, 6, 0])), "{guard:?}");
    }

    /// A collection under a record's field is a level under the key the record stands on,
    /// so the key is complete only when every field is. Reading the codomain's node type
    /// alone calls the record a leaf and releases every `K` key, taking the still-growing
    /// `J` groups with it.
    #[test]
    fn a_record_between_two_levels_holds_its_keys() {
        let tile = record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        );

        // No `K` key is settled, so the domain arm names nothing and drops out of the
        // union: what is left is the level the record holds, one step in.
        let TileGuard::Function(FunctionGuard::Codomain(held)) =
            tile.to_guard(&Tiling::held_by(&tile))
        else {
            panic!(
                "a still-growing collection under the record holds every key back, so no \
                 key is named: {:?}",
                tile.to_guard(&Tiling::held_by(&tile))
            );
        };
        let TileGuard::Record(fields) = held.as_ref() else {
            panic!("a record codomain is guarded field-wise, got {held:?}");
        };
        let Some(TileGuard::Scalar(n)) = fields.get("n") else {
            panic!("a scalar field is named by a keyless leaf: {fields:?}");
        };
        let rows = TileGuard::leaf_rows(n);
        assert!(
            rows.contains_path(&[Value::UInt(0)]) && rows.contains_path(&[Value::UInt(1)]),
            "a scalar cell is whole once there, so each is named at the row holding it: {n:?}"
        );
        assert!(
            !rows.contains_path(&[Value::UInt(2)]),
            "a codomain arm is read against every row, so the cells are named by their rows \
             and not at a row this tile does not hold: {n:?}"
        );
        let Some(TileGuard::Function(FunctionGuard::Domain(held))) = fields.get("xs") else {
            panic!("the collection field names the inner keys it holds: {fields:?}");
        };
        let at = |k: u64, j: u64| held.contains_path(&[Value::UInt(k), Value::UInt(j)]);
        assert!(
            at(0, 100) && at(1, 200),
            "each inner key is named under the row holding it: {held:?}"
        );
        assert!(
            !at(0, 200) && !at(1, 100),
            "a codomain arm is read against every row, so an inner key named bare would be \
             released under a row that has not received it: {held:?}"
        );
    }

    /// Releasing exactly what the guard named empties what sat under the keys and leaves
    /// the keys themselves, which are not complete and were never named. The scalar field's
    /// cells were named at their rows, so the keys stay holding none.
    #[test]
    fn releasing_a_record_codomain_keeps_the_keys_above_it() {
        let mut tile = record_between_levels(
            &[(0, Some(1), &[(100, 10)]), (1, Some(2), &[(200, 20)])],
            Predicate::False,
            Predicate::False,
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard, &Tiling::held_by(&tile));
        tile.compact();

        let Tile::DataFunction { domain, .. } = &tile else {
            panic!("expected a collection, got {tile:?}");
        };
        assert_eq!(domain.len(), 2, "the unsettled keys stay: {domain:?}");
        assert_eq!(
            record_fields(&tile),
            (vec![], vec![], vec![]),
            "the collection field's keys and the scalar field's cells were named and are gone"
        );
    }

    /// A key re-stated to extend the collection under its record grows that collection,
    /// exactly as it would with no record in the way. The record's scalar field stands one
    /// value per key and has nothing to join, so the repeat leaves it alone.
    #[test]
    fn a_regrown_key_joins_the_collection_inside_its_record() {
        let mut tile = record_between_levels(
            &[(0, Some(7), &[(100, 10)])],
            Predicate::False,
            Predicate::False,
        );
        tile.merge(
            record_between_levels(
                &[(0, None, &[(200, 20)])],
                Predicate::False,
                Predicate::False,
            ),
            &Tiling::held_by(&tile),
        );

        let Tile::DataFunction { domain, .. } = &tile else {
            panic!("expected a collection, got {tile:?}");
        };
        assert_eq!(
            domain.len(),
            1,
            "the repeat is one key that grew: {domain:?}"
        );
        assert_eq!(
            record_fields(&tile),
            (
                vec![Value::int(7)],
                vec![Value::UInt(100), Value::UInt(200)],
                vec![Value::int(10), Value::int(20)]
            ),
            "both deliveries' entries sit in the one group, over the one scalar value"
        );
    }

    /// The other half of that rule: a repeat that re-states the scalar beside the grown
    /// collection has delivered one position twice, and there is no answer for which value
    /// stands. `merged_column` says so rather than picking.
    #[test]
    #[should_panic(expected = "restates a scalar beside it")]
    fn a_regrown_key_may_not_restate_the_scalar_beside_it() {
        let mut tile = record_between_levels(
            &[(0, Some(7), &[(100, 10)])],
            Predicate::False,
            Predicate::False,
        );
        tile.merge(
            record_between_levels(
                &[(0, Some(9), &[(200, 20)])],
                Predicate::False,
                Predicate::False,
            ),
            &Tiling::held_by(&tile),
        );
    }

    /// A key its own level calls complete is named whole, by its path, though the level
    /// above is still open and the key's value is a record holding a scalar beside a
    /// collection. This is a nested drive's row: outer row 0 still running, its position 0
    /// decided. Naming only the collection's keys would leave the scalar unreleased, and the
    /// producer would deliver it again into a consumer that already holds it.
    #[test]
    fn to_guard_names_a_complete_key_under_an_open_row_whole() {
        let at = |outer: u64, key: u64| {
            Predicate::qualified(
                Predicate::point(Value::UInt(outer)),
                Predicate::point(Value::UInt(key)),
            )
        };
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::record(HashMap::from([
                    ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![0]))),
                    (
                        "_1".into(),
                        Tile::grouped(
                            vec![0],
                            Tile::from_uints(vec![0, 1]),
                            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                            Predicate::qualified(at(0, 0), Predicate::True),
                            BitSet::new(),
                        ),
                    ),
                ]))),
                at(0, 0),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        assert!(
            guard.covers_path(&[Value::UInt(0), Value::UInt(0)]),
            "the complete key (0, 0) is named whole: {guard:?}"
        );
        let mut released = tile.clone();
        released.remove_guarded(guard.clone(), &Tiling::held_by(&released));
        released.compact();
        assert!(
            released.paths_at(CurryLevel::new(1)).is_empty(),
            "nothing of (0, 0) is left to deliver again after {guard:?}: {released:?}"
        );
        assert!(
            !guard.covers_path(&[Value::UInt(0), Value::UInt(1)]),
            "a key the level has not called complete is not named: {guard:?}"
        );
    }

    /// Compaction reaches a level held inside a record: a key released there is gone
    /// afterwards, so the next delivery of it replaces the group rather than landing
    /// beside it.
    #[test]
    fn compacting_reaches_a_level_inside_a_record() {
        let mut tile = record_between_levels(
            &[(0, Some(7), &[(100, 10), (200, 20)])],
            Predicate::False,
            Predicate::True,
        );
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    ("n".into(), TileGuard::Scalar(Predicate::False)),
                    (
                        "xs".into(),
                        TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
                            Value::UInt(100),
                        ))),
                    ),
                ]),
            )))),
            &Tiling::held_by(&tile),
        );
        tile.compact();

        assert_eq!(
            record_fields(&tile),
            (
                vec![Value::int(7)],
                vec![Value::UInt(200)],
                vec![Value::int(20)]
            ),
            "the released inner key is physically gone"
        );
    }

    /// The innermost level is the one a record sits under, not a collection in one of its
    /// fields ([`Tile::holds_a_level`]).
    #[test]
    fn a_record_ends_the_chain_and_is_the_element() {
        assert_eq!(
            record_between_levels(
                &[(0, Some(1), &[(100, 10)])],
                Predicate::False,
                Predicate::False
            )
            .innermost_depth(),
            Some(0),
            "the record is `K`'s element, so `K` is the innermost level"
        );
        let nested = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(record_between_levels(
                &[(0, Some(1), &[(100, 10)])],
                Predicate::False,
                Predicate::False,
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            nested.innermost_depth(),
            Some(1),
            "a level above it makes that level the innermost, not the record's field"
        );
    }

    /// What can still grow looks through a record and stops at an aggregation
    /// ([`Tile::holds_a_level`]).
    #[test]
    fn holds_a_level_looks_through_a_record_and_stops_at_an_aggregation() {
        let collection = Tile::data_function(
            Tile::from_uints(vec![100]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10]))),
            Predicate::False,
            BitSet::new(),
        );
        assert!(
            Tile::record(HashMap::from([
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
                ("b".into(), collection.clone()),
            ]))
            .holds_a_level(),
            "a collection in a record's field is a level under the record"
        );
        assert!(
            !Tile::record(HashMap::from([(
                "a".into(),
                Tile::Scalar(ColumnValue::ints(vec![1]))
            )]))
            .holds_a_level(),
            "a record of scalars holds nothing that grows"
        );
        assert!(
            !Tile::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(collection),
                terminal: vec![false; 1],
            }
            .holds_a_level(),
            "an aggregation carries its own completeness, so it answers for what it holds"
        );
    }
    /// A release names the level it is about, and what it names is physically gone after
    /// a compaction. For a nested collection that level is **below** the top, so
    /// compacting has to reach it — otherwise the key stays present-but-deleted, and the
    /// next delivery of that key lands beside it instead of replacing it.
    #[test]
    fn compacting_reaches_an_inner_level() {
        let mut tile = one_group(0, vec![0, 1], vec![10, 20]);
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(0))),
            )))),
            &Tiling::held_by(&tile),
        );
        tile.compact();

        let Tile::DataFunction { codomain, .. } = &tile else {
            panic!("expected a collection, got {tile:?}");
        };
        let Tile::DataFunction {
            domain, deleted, ..
        } = codomain.as_ref()
        else {
            panic!("expected a group under the row, got {codomain:?}");
        };
        assert!(deleted.is_empty(), "the released key is gone, not deleted");
        assert_eq!(domain.len(), 1, "only the unreleased position is left");
        assert_eq!(domain.index_at(0), Value::UInt(1));
    }

    /// A record sits between two levels, so a compaction reaches its fields as well: the
    /// collection under a field is as much a level as one under a key.
    #[test]
    fn compacting_reaches_a_record_field() {
        let mut field = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            Predicate::False,
            BitSet::new(),
        );
        field.remove_guarded(
            TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                0,
            )))),
            &Tiling::held_by(&field),
        );
        let mut tile = Tile::record(HashMap::from([("a".into(), field)]));
        tile.compact();

        let Tile::Record { fields, .. } = &tile else {
            panic!("expected a record, got {tile:?}");
        };
        let Tile::DataFunction {
            domain, deleted, ..
        } = &fields["a"]
        else {
            panic!("expected a collection in the field, got {:?}", fields["a"]);
        };
        assert!(deleted.is_empty(), "the field's released key is gone");
        assert_eq!(domain.len(), 1);
        assert_eq!(domain.index_at(0), Value::UInt(1));
    }

    /// A `Sole` accumulator holds an *element*, so it carries whatever levels the element
    /// has and a compaction has to reach them. The row count is what makes this more than
    /// one more recursion: `terminal` has one bit per row, and a collection's rows are its
    /// `row_starts`, which dropping keys rebuilds at the same length — so the accumulator
    /// still stands over as many rows as there are bits, which is what [`validate_tile`]
    /// asks of an aggregation.
    #[test]
    fn compacting_reaches_a_sole_accumulator() {
        let mut accumulator = Tile::grouped(
            vec![0, 2],
            Tile::from_uints(vec![100, 101, 200]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            Predicate::False,
            BitSet::new(),
        );
        accumulator.remove_guarded(
            TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
                100,
            )))),
            &Tiling::held_by(&accumulator),
        );
        let mut tile = Tile::Aggregation {
            kind: AggregateKind::Sole,
            accumulator: Box::new(accumulator),
            terminal: vec![false; 2],
        };
        tile.compact();

        let Tile::Aggregation { accumulator, .. } = &tile else {
            panic!("expected an aggregation, got {tile:?}");
        };
        let Tile::DataFunction {
            row_starts,
            domain,
            deleted,
            ..
        } = accumulator.as_ref()
        else {
            panic!("expected a collection in the accumulator, got {accumulator:?}");
        };
        assert!(deleted.is_empty(), "the released key is gone, not deleted");
        assert_eq!(
            domain.clone().drain_to_value_iter().collect::<Vec<_>>(),
            vec![Value::UInt(101), Value::UInt(200)],
            "only the unreleased keys are left"
        );
        assert_eq!(
            row_starts,
            &vec![0, 1],
            "the first row lost a key, so the second row's run now begins one earlier"
        );
        assert!(
            validate_tile(&tile),
            "the accumulator still stands over as many rows as `terminal` has bits"
        );
    }

    /// A re-stated key grows its group rather than repeating ([`Tile::merge`]).
    #[test]
    fn merging_a_row_that_grew_extends_its_group() {
        let mut tile = one_group(0, vec![0], vec![10]);
        tile.merge(one_group(0, vec![1], vec![20]), &Tiling::held_by(&tile));

        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("expected a collection, got {tile:?}");
        };
        assert_eq!(domain.len(), 1, "row 0 is one key, not two: {tile:?}");
        assert_eq!(codomain.row_run(0), (0, 2), "its group holds both elements");
        assert!(
            validate_tile(&tile),
            "and the tile is well formed: {tile:?}"
        );
    }

    /// A different key is a new row, so the merge keeps two rows that sit next to each other
    /// apart.
    #[test]
    fn merging_a_new_row_keeps_it_apart() {
        let mut tile = one_group(0, vec![0, 1], vec![10, 20]);
        tile.merge(one_group(1, vec![0], vec![30]), &Tiling::held_by(&tile));

        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("expected a collection, got {tile:?}");
        };
        assert_eq!(domain.len(), 2, "two enclosing rows: {tile:?}");
        assert_eq!(codomain.row_run(0), (0, 2));
        assert_eq!(codomain.row_run(1), (2, 3));
        assert!(
            validate_tile(&tile),
            "and the tile is well formed: {tile:?}"
        );
    }

    /// A row that grows twice matches its key each time, so a collection delivered one
    /// element per pull ends with one key and the whole run under it.
    #[test]
    fn a_row_that_grows_repeatedly_stays_one_key() {
        let mut tile = one_group(0, vec![0], vec![10]);
        tile.merge(one_group(0, vec![1], vec![20]), &Tiling::held_by(&tile));
        tile.merge(one_group(0, vec![2], vec![30]), &Tiling::held_by(&tile));

        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("expected a collection, got {tile:?}");
        };
        assert_eq!(domain.len(), 1);
        assert_eq!(codomain.row_run(0), (0, 3));
        assert!(
            validate_tile(&tile),
            "and the tile is well formed: {tile:?}"
        );
    }

    /// A **scalar** codomain cannot grow under a key: a repeated key there is one
    /// position delivered twice, which is a release-contract violation rather than
    /// growth. It is left for the merge's own check to report rather than folded away,
    /// because folding it would turn a duplicate delivery into a silently lost value.
    #[test]
    #[cfg_attr(
        not(debug_assertions),
        ignore = "pins the merge's `debug_assert!` on `validate_tile`"
    )]
    #[should_panic(expected = "Invalid tile after merge")]
    fn a_repeated_scalar_key_is_reported_not_folded() {
        let leaf = |v: i64| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![v]))),
                Predicate::False,
                BitSet::new(),
            )
        };
        let mut tile = leaf(10);
        tile.merge(leaf(20), &Tiling::held_by(&tile));
    }

    // ── Tile::is_terminal ─────────────────────────────────────────────────────

    #[test]
    fn tile_scalar_non_empty_is_terminal() {
        let tile = Tile::Scalar(ColumnValue::ints(vec![42]));
        assert!(tile.is_terminal(&Tiling::held_by(&tile)));
    }

    #[test]
    fn tile_function_true_predicate_is_terminal() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2]))),
            Predicate::True,
            BitSet::new(),
        );
        assert!(tile.is_terminal(&Tiling::held_by(&tile)));
    }

    /// A collection whose held keys hold whole values is terminal where the held keys' predicate
    /// is `True`, as for a `Unit` key or both `Bool` keys, and not where more keys may arrive.
    #[test]
    fn held_keys_with_whole_values_close_a_unit_domain_only() {
        // Each held key holds the list `[1, 2]`, stated whole.
        let held = |domain: Tile| {
            let rows = domain.len();
            Tile::data_function(
                domain,
                Box::new(Tile::grouped(
                    (0..rows).map(|row| 2 * row).collect(),
                    Tile::Scalar(ColumnValue::UInts([0, 1].repeat(rows))),
                    Box::new(Tile::Scalar(ColumnValue::ints([1, 2].repeat(rows)))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        assert!(
            held(Tile::Scalar(ColumnValue::Units(1)))
                .is_terminal(&Tiling::held_by(&held(Tile::Scalar(ColumnValue::Units(1)))))
        );
        assert!(
            held(Tile::Scalar(ColumnValue::Bools(vec![false, true]))).is_terminal(
                &Tiling::held_by(&held(Tile::Scalar(ColumnValue::Bools(vec![false, true]))))
            )
        );
        assert!(
            !held(Tile::Scalar(ColumnValue::Bools(vec![true]))).is_terminal(&Tiling::held_by(
                &held(Tile::Scalar(ColumnValue::Bools(vec![true])))
            ))
        );
        assert!(
            !held(Tile::Scalar(ColumnValue::ints(vec![7]))).is_terminal(&Tiling::held_by(&held(
                Tile::Scalar(ColumnValue::ints(vec![7]))
            )))
        );
    }

    #[test]
    fn a_collection_with_no_enclosing_rows_is_terminal_only_when_stated_whole() {
        for stated in [Predicate::False, Predicate::point(uint(0)), Predicate::True] {
            let whole = stated.is_true();
            let collection = Tile::grouped(
                vec![],
                Tile::from_uints(vec![]),
                Box::new(Tile::from_ints(vec![])),
                stated,
                BitSet::new(),
            );
            assert_eq!(collection.is_terminal(&Tiling::held_by(&collection)), whole);
        }
    }

    #[rstest::rstest]
    #[case::scalar(Tile::from_ints(vec![7]))]
    #[case::record(Tile::record([("a".into(), Tile::from_ints(vec![7]))].into()))]
    #[case::terminal_sum(Tile::Aggregation {
        kind: AggregateKind::Sum,
        accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
        terminal: vec![true],
    })]
    fn held_value_completes_the_only_unstated_key(#[case] value: Tile) {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(value),
            Predicate::True.minus(&Predicate::point(uint(0))),
            BitSet::new(),
        );
        assert_eq!(
            tile.rows_complete(&[vec![]], &Tiling::held_by(&tile)),
            [true]
        );
        assert!(tile.is_terminal(&Tiling::held_by(&tile)));
    }

    #[test]
    fn held_scalars_cover_a_bool_domain_once_both_keys_arrive() {
        for keys in [vec![false], vec![true], vec![false, true]] {
            let complete = keys.len() == 2;
            let values = Tile::Scalar(ColumnValue::ints(vec![7; keys.len()]));
            let tile = Tile::data_function(
                Tile::Scalar(ColumnValue::Bools(keys)),
                Box::new(values),
                Predicate::False,
                BitSet::new(),
            );
            assert_eq!(
                tile.rows_complete(&[vec![]], &Tiling::held_by(&tile)),
                [complete]
            );
            assert_eq!(tile.is_terminal(&Tiling::held_by(&tile)), complete);
        }
    }

    #[test]
    fn tile_function_false_predicate_not_terminal() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::False,
            BitSet::new(),
        );
        assert!(!tile.is_terminal(&Tiling::held_by(&tile)));
    }

    #[test]
    fn tile_lookup_function_true_predicate_is_terminal() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::grouped(
                vec![],
                Tile::Scalar(ColumnValue::UInts(vec![])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        assert!(tile.is_terminal(&Tiling::held_by(&tile)));
    }

    // ── helpers for merge / to_guard / remove_guarded tests ──────────────────

    /// A one-level function tile mapping `domain` ints to `codomain` ints.
    fn fn_int(domain: Vec<i64>, codomain: Vec<i64>, pred: Predicate) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(domain)),
            Box::new(Tile::Scalar(ColumnValue::ints(codomain))),
            pred,
            BitSet::new(),
        )
    }

    /// Two nested collections: usize keys over usize keys over an int value.
    fn two_level_uint_int(
        d1: Vec<u64>,
        offsets: Vec<usize>,
        d2: Vec<u64>,
        cod: Vec<i64>,
        pred: Predicate,
    ) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(d1)),
            Box::new(Tile::grouped(
                offsets,
                Tile::Scalar(ColumnValue::UInts(d2)),
                Box::new(Tile::Scalar(ColumnValue::ints(cod))),
                Predicate::False,
                BitSet::new(),
            )),
            pred,
            BitSet::new(),
        )
    }

    /// The two-row case of [`record_between_levels`], named for what it is about: a
    /// component holding a collection per row. Row 0 holds `[1, 2]`, row 1 holds `[3]`,
    /// and the inner keys repeat across rows because each row keys a group of its own.
    fn rows_with_a_collection_component() -> Tile {
        record_between_levels(
            &[(0, Some(5), &[(0, 1), (1, 2)]), (1, Some(7), &[(0, 3)])],
            Predicate::True,
            Predicate::False,
        )
    }

    /// The codomain's row count is what the innermost domain must match, and a component
    /// holding a collection counts the rows it covers rather than the entries it holds.
    #[test]
    fn a_collection_component_counts_its_rows_not_its_entries() {
        let tile = rows_with_a_collection_component();
        assert!(validate_tile(&tile), "{tile:?}");
    }

    /// A component whose rows disagree with the level above it is not a codomain.
    #[test]
    fn a_collection_component_at_the_wrong_row_count_is_rejected() {
        let Tile::DataFunction { codomain, .. } = rows_with_a_collection_component() else {
            unreachable!()
        };
        // Built as a literal: the constructor's own check is what this is about.
        let mismatched = Tile::DataFunction {
            // One row above, two rows inside the component.
            row_starts: vec![0],
            domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
            codomain,
            domain_predicate: Predicate::True,
            deleted: BitSet::new(),
            keys_follow_beneath: KeysFollow::Unstated,
        };
        assert!(!validate_tile(&mismatched));
    }

    /// Retaining a key takes that key's whole group out of a collection component, rather
    /// than reading the key mask as a mask over the component's entries. The rows the
    /// component sits over are this collection's own keys, which is why a key mask reaches
    /// it at all.
    #[test]
    fn retaining_a_key_takes_its_group_from_a_collection_component() {
        let mut tile = rows_with_a_collection_component();
        tile.retain_keys(&(0..2).map(|i| i == 0).collect::<Vec<bool>>());
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!()
        };
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            unreachable!()
        };
        assert_eq!(
            fields["n"],
            Tile::Scalar(ColumnValue::ints(vec![5])),
            "a column keeps the entry the mask names"
        );
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain: inner,
            ..
        } = &fields["xs"]
        else {
            panic!("the component holds a collection per row")
        };
        assert_eq!(*row_starts, vec![0], "one row survives");
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
            "with its whole group, and row 1's element gone"
        );
        assert_eq!(**inner, Tile::Scalar(ColumnValue::ints(vec![1, 2])));
        assert!(validate_tile(&tile), "{tile:?}");
    }

    /// A first start above 0 leaves the elements before it under no parent.
    ///
    /// `level_run` reads a run as `[starts[i], starts[i + 1])`, so nothing reaches them,
    /// and they are neither an empty group nor a removed key ([`Tile::DataFunction`]'s
    /// `row_starts`).
    #[test]
    #[cfg_attr(
        not(debug_assertions),
        ignore = "the constructor's tile check is a `debug_assert!`"
    )]
    #[should_panic(expected = "Invalid collection")]
    fn a_first_start_above_zero_orphans_the_entries_before_it() {
        two_level_uint_int(
            vec![0, 1],
            vec![1, 2],
            vec![10, 11, 12],
            vec![100, 110, 120],
            Predicate::True,
        );
    }

    /// The `Codomain` arm the keys sit under is one wrapper per level, so the innermost
    /// keys of a three-level tile are named two wrappers in. Fewer would hand a consumer
    /// those keys against the middle level's own keys.
    #[test]
    fn to_guard_names_the_innermost_keys_one_codomain_per_level() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![10, 11])),
                Box::new(Tile::grouped(
                    vec![0, 2],
                    Tile::Scalar(ColumnValue::UInts(vec![100, 101, 102, 103])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4]))),
                    // Every group open, so every innermost key is named.
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let mut at = &guard;
        for level in 0..2 {
            at = codomain_arm(at)
                .unwrap_or_else(|| panic!("level {level} carries a codomain arm, got {at:?}"));
        }
        let pred = domain_arm(at).expect("the innermost level names its keys");
        let path = |keys: [u64; 3]| keys.map(Value::UInt);
        assert!(
            pred.contains_path(&path([0, 10, 100])) && pred.contains_path(&path([0, 11, 103])),
            "the arm carries the innermost keys, each under its own path, got {pred:?}"
        );
        assert!(
            !pred.contains_path(&path([0, 10, 103])),
            "a key is named under the group holding it and no other, got {pred:?}"
        );
    }

    /// The `Domain` predicate of a guard, through an `Or` if it is one.
    fn domain_arm(guard: &TileGuard) -> Option<&Predicate> {
        match guard {
            TileGuard::Function(FunctionGuard::Domain(p)) => Some(p),
            TileGuard::Or(arms) => arms.iter().find_map(domain_arm),
            _ => None,
        }
    }

    /// The `Codomain` arm of a guard, through an `Or` if it is one.
    fn codomain_arm(guard: &TileGuard) -> Option<&TileGuard> {
        match guard {
            TileGuard::Function(FunctionGuard::Codomain(inner)) => Some(inner),
            TileGuard::Or(arms) => arms.iter().find_map(codomain_arm),
            _ => None,
        }
    }

    // ── Tile::append_level ────────────────────────────────────────────────────

    /// Two keys per parent, so a level is built without the test restating the layout.
    fn two_keys_per_parent(codomain: Tile) -> Tile {
        let values @ Tile::Scalar(_) = codomain else {
            unreachable!("the test tiles carry scalar codomains")
        };
        let rows = values.len();
        Tile::grouped(
            (0..rows).map(|r| r * 2).collect(),
            Tile::uints_from_rows((0..rows * 2).map(|i| i % 2)),
            Box::new(values.select_indices((0..rows * 2).map(|i| i / 2), rows * 2)),
            Predicate::False,
            BitSet::new(),
        )
    }

    #[test]
    fn append_level_reads_a_one_level_function() {
        let appended = fn_int(vec![7, 8], vec![70, 80], Predicate::False)
            .append_level_held(two_keys_per_parent);
        let levels = appended.key_levels();
        assert_eq!(levels.len(), 2, "the input's keys are the level above");
        assert_eq!(*levels[0].1, Tile::Scalar(ColumnValue::ints(vec![7, 8])));
        assert_eq!(*levels[1].0, vec![0, 2]);
        assert_eq!(
            *levels[1].1,
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1]))
        );
    }

    #[test]
    fn append_level_is_closed_under_its_own_output() {
        let twice = fn_int(vec![7, 8], vec![70, 80], Predicate::False)
            .append_level_held(two_keys_per_parent)
            .append_level_held(two_keys_per_parent);
        let levels = twice.key_levels();
        assert_eq!(levels.len(), 3, "each append adds one level");
        assert_eq!(*levels[1].0, vec![0, 2], "level 0 is untouched");
        assert_eq!(*levels[2].0, vec![0, 2, 4, 6]);
        assert_eq!(levels[2].1.len(), 8);
    }

    #[test]
    fn append_level_keeps_removals_at_the_level_that_named_them() {
        let mut row_gone = BitSet::new();
        row_gone.insert(1);
        let one_level = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![7, 8])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![70, 80]))),
            Predicate::False,
            row_gone.clone(),
        );
        let appended = one_level
            .append_level_held(two_keys_per_parent)
            .append_level_held(two_keys_per_parent);
        let Tile::DataFunction {
            deleted,
            codomain: level1,
            ..
        } = &appended
        else {
            panic!("appending a level leaves a collection, got {appended:?}")
        };
        // The bit names a key of the level that owns it, and appending beneath that key does
        // not move it: each level carries its own removals.
        assert_eq!(*deleted, row_gone);
        let Tile::DataFunction {
            deleted: d1,
            codomain: level2,
            ..
        } = level1.as_ref()
        else {
            panic!("two appends leave three levels")
        };
        let Tile::DataFunction { deleted: d2, .. } = level2.as_ref() else {
            panic!("two appends leave three levels")
        };
        assert!(
            d1.is_empty() && d2.is_empty(),
            "an appended level has removed nothing"
        );
    }

    #[test]
    fn append_level_calls_every_key_present_final() {
        let appended = fn_int(vec![7, 8], vec![70, 80], Predicate::False)
            .append_level_held(two_keys_per_parent);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &appended
        else {
            panic!("appending a level leaves a collection, got {appended:?}")
        };
        // The level is whole for every parent it names, so each key present is done —
        // whether further keys arrive stays the region the input claimed.
        assert!(
            domain_predicate.contains(&Value::int(7)) && domain_predicate.contains(&Value::int(8))
        );
        assert!(!domain_predicate.contains(&Value::int(9)));
    }

    /// A deeper tile's outermost keys own groups a later tile can still add to, so appending
    /// beneath them leaves them as final as the arriving tile said.
    #[test]
    fn append_level_beneath_a_deeper_tile_keeps_its_completeness() {
        let mut two_levels = fn_int(vec![7, 8], vec![70, 80], Predicate::False)
            .append_level_held(two_keys_per_parent);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut two_levels
        else {
            panic!("appending a level leaves a collection, got {two_levels:?}")
        };
        // The groups beneath 7 and 8 are still open.
        *domain_predicate = Predicate::False;
        let three_levels = two_levels.append_level_held(two_keys_per_parent);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &three_levels
        else {
            panic!("appending a level leaves a collection, got {three_levels:?}")
        };
        assert_eq!(*domain_predicate, Predicate::False);
    }

    #[test]
    fn append_level_gives_a_parent_with_no_keys_two_equal_starts() {
        let empty_middle = |codomain: Tile| {
            let values @ Tile::Scalar(_) = codomain else {
                unreachable!("the test tile carries a scalar codomain")
            };
            Tile::grouped(
                vec![0, 1, 1],
                Tile::Scalar(ColumnValue::UInts(vec![0, 0])),
                Box::new(values.select_indices([0, 2].into_iter(), 2)),
                Predicate::False,
                BitSet::new(),
            )
        };
        let appended = fn_int(vec![7, 8, 9], vec![70, 80, 90], Predicate::False)
            .append_level_held(empty_middle);
        let Tile::DataFunction { codomain, .. } = &appended else {
            panic!("appending a level leaves a collection, got {appended:?}")
        };
        let Tile::DataFunction {
            row_starts, domain, ..
        } = codomain.as_ref()
        else {
            panic!("the appended level is a collection")
        };
        assert_eq!(*row_starts, vec![0, 1, 1]);
        assert_eq!(
            domain.len(),
            2,
            "the middle key holds nothing, and is present"
        );
    }

    /// Build a TileGuard for releasing the inner keys described by `pred` from a collection.
    fn inner_release_guard(pred: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
            FunctionGuard::Domain(pred),
        ))))
    }

    // ── Tile::merge ───────────────────────────────────────────────────────────

    /// Three collection levels over int values, from the CSR columns directly: `a ⤇ b ⤇ c ⤇ Int`.
    ///
    /// Three because a level only merges its keys where its values are themselves a
    /// collection — under a scalar a repeated key is a re-delivery, not growth.
    fn three_levels_raw(
        a: Vec<u64>,
        b_starts: Vec<usize>,
        b: Vec<u64>,
        c_starts: Vec<usize>,
        c: Vec<u64>,
        values: Vec<i64>,
    ) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(a)),
            Box::new(Tile::grouped(
                b_starts,
                Tile::Scalar(ColumnValue::UInts(b)),
                Box::new(Tile::grouped(
                    c_starts,
                    Tile::Scalar(ColumnValue::UInts(c)),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// Every element of a three-level tile, as the path that reaches it and its value.
    fn elements(tile: &Tile) -> Vec<(Vec<Value>, i64)> {
        let paths = tile.paths_at(CurryLevel::new(2));
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("a collection")
        };
        let Tile::DataFunction { codomain, .. } = codomain.as_ref() else {
            panic!("two levels")
        };
        let Tile::DataFunction { codomain, .. } = codomain.as_ref() else {
            panic!("three levels")
        };
        let Tile::Scalar(ColumnValue::Ints(values)) = codomain.as_ref() else {
            panic!("int values")
        };
        paths
            .iter()
            .cloned()
            .zip(values.as_small().unwrap().iter().copied())
            .collect()
    }

    /// An arrival that re-states a key whose group grew deeper down is the same key, and
    /// the two runs beneath it are one — whether they abut or repeat.
    ///
    /// A nested drive emits exactly this: it re-states the enclosing path on every pull,
    /// and the keys beneath restart at each of them.
    #[test]
    fn merge_joins_a_repeated_key_with_the_group_it_grew() {
        // `a = 0` over `b = 0, 1`; under `b = 0` the element `c = 0`, under `b = 1` `c = 0`.
        let mut tile = three_levels_raw(
            vec![0],
            vec![0],
            vec![0, 1],
            vec![0, 1],
            vec![0, 0],
            vec![10, 20],
        );
        // The same skeleton again, adding `c = 1` under `b = 0` and nothing under `b = 1`.
        tile.merge(
            three_levels_raw(vec![0], vec![0], vec![0, 1], vec![0, 1], vec![1], vec![11]),
            &Tiling::held_by(&tile),
        );
        let key = |a: u64, b: u64, c: u64| vec![Value::UInt(a), Value::UInt(b), Value::UInt(c)];
        assert_eq!(
            elements(&tile),
            vec![(key(0, 0, 0), 10), (key(0, 0, 1), 11), (key(0, 1, 0), 20),]
        );
    }

    /// An arrival carrying no elements still merges: it re-states the skeleton to carry a
    /// predicate, and re-stating it must not leave the level holding its keys twice.
    #[test]
    fn merge_of_an_empty_arrival_leaves_the_keys_alone() {
        let before = three_levels_raw(
            vec![0],
            vec![0],
            vec![0, 1],
            vec![0, 1],
            vec![0, 0],
            vec![10, 20],
        );
        let mut tile = before.clone();
        tile.merge(
            three_levels_raw(vec![0], vec![0], vec![0, 1], vec![0, 0], vec![], vec![]),
            &Tiling::held_by(&tile),
        );
        assert_eq!(elements(&tile), elements(&before));
    }

    /// Runs that interleave merge into one collection holding each key once, which is what
    /// a drive that revisits an enclosing row produces and what an append alone cannot.
    ///
    /// The result is compared as a set: keys are matched by value, and a row's keys carry no
    /// order — `valid_over` asks for uniqueness within a row and no more.
    #[test]
    fn merge_matches_two_runs_that_interleave() {
        let mut tile = three_levels_raw(
            vec![0],
            vec![0],
            vec![0, 2],
            vec![0, 1],
            vec![0, 0],
            vec![10, 30],
        );
        tile.merge(
            three_levels_raw(
                vec![0],
                vec![0],
                vec![1, 3],
                vec![0, 1],
                vec![0, 0],
                vec![20, 40],
            ),
            &Tiling::held_by(&tile),
        );
        let key = |b: u64| vec![Value::UInt(0), Value::UInt(b), Value::UInt(0)];
        let mut held = elements(&tile);
        held.sort_by_key(|(_, value)| *value);
        assert_eq!(
            held,
            vec![(key(0), 10), (key(1), 20), (key(2), 30), (key(3), 40)]
        );
    }

    /// A tile's cells are its keys at every level and the values beneath them: two groups
    /// `0 ↦ [3]` and `1 ↦ [4, 5]` hold two outer keys, three inner keys and three values.
    #[test]
    fn cell_count_counts_every_level_and_its_values() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4, 5])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 40, 50]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        assert_eq!(tile.cell_count(), 8);
        assert_eq!(Tile::Scalar(ColumnValue::ints(vec![])).cell_count(), 0);
    }

    /// A collection inside a record field is a level at the record's depth, so the statement
    /// it makes beneath a row its parent already calls complete is dropped there too. The
    /// outer key 0 is complete, so the field's statement under `[0]` is covered and only the
    /// one under the open row `[1]` survives.
    #[test]
    fn covered_completion_is_dropped_inside_a_record_field() {
        let under = |row: u64, here: Predicate| {
            Predicate::qualified(Predicate::exactly(&[Value::UInt(row)]), here)
        };
        let open_row = under(1, Predicate::below(Value::UInt(5)));
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::record(HashMap::from([(
                tuple_field(0),
                Tile::grouped(
                    vec![0, 1],
                    Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 40]))),
                    under(0, Predicate::True).union(&open_row),
                    BitSet::new(),
                ),
            )]))),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        tile.drop_covered_completion();
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!("built as a collection")
        };
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            unreachable!("built as a record")
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = &fields[&tuple_field(0)]
        else {
            unreachable!("built as a collection")
        };
        assert_eq!(domain_predicate, &open_row);
    }

    /// A group whose keys sit out of value order, `[0, 2, 1]`, has no prefix ending at its
    /// last key: that prefix would leave the held key 2 unnamed.
    #[test]
    fn a_group_held_out_of_order_names_every_key_it_holds() {
        let tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![0, 2, 1],
            vec![100, 120, 110],
            Predicate::False,
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        for key in [0, 1, 2] {
            assert!(
                guard.covers_path(&[Value::UInt(0), Value::UInt(key)]),
                "key {key} is held but not named: {guard:?}"
            );
        }
    }

    /// Two deliveries that interleave under one outer key merge into the group `[0, 2, 1]`,
    /// and the merge's guard names all three.
    #[test]
    fn a_merge_of_interleaving_deliveries_names_every_key_it_holds() {
        let mut tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![0, 2],
            vec![100, 120],
            Predicate::False,
        );
        tile.merge(
            two_level_uint_int(vec![0], vec![0], vec![1], vec![110], Predicate::False),
            &Tiling::held_by(&tile),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        for key in [0, 1, 2] {
            assert!(
                guard.covers_path(&[Value::UInt(0), Value::UInt(key)]),
                "key {key} is held but not named: {guard:?}"
            );
        }
    }

    #[test]
    fn merge_scalar_empty_takes_other() {
        let mut tile = Tile::Scalar(ColumnValue::ints(vec![]));
        tile.merge(
            Tile::Scalar(ColumnValue::ints(vec![42])),
            &Tiling::held_by(&tile),
        );
        assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![42])));
    }

    #[test]
    fn merge_function_appends_domain_and_codomain() {
        let mut tile = fn_int(vec![1], vec![10], Predicate::False);
        tile.merge(
            fn_int(vec![2], vec![20], Predicate::False),
            &Tiling::held_by(&tile),
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("expected a function tile");
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2])))
        );
        assert_eq!(
            *codomain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20])))
        );
    }

    #[test]
    fn merge_function_unions_predicates() {
        let p1 = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1])));
        let p2 = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![2])));
        let mut tile = fn_int(vec![1], vec![10], p1.clone());
        tile.merge(
            fn_int(vec![2], vec![20], p2.clone()),
            &Tiling::held_by(&tile),
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &tile
        else {
            panic!("expected a function tile");
        };
        assert_eq!(*domain_predicate, p1.union(&p2));
    }

    /// `⊕` rejects a position the tile already holds, whatever value arrives
    /// with it.
    ///
    /// `docs/operational-semantics/semantics.md`, "Integrity properties" makes
    /// compatibility a requirement rather than a consequence: `⊕` is partial, and
    /// a second claim on one position is a combination it does not define. Same
    /// value or not makes no difference — the domain column carries the duplicate
    /// either way, so [`validate_tile`] rejects it and `merge`'s closing
    /// `debug_assert!` fires. Pinned because the alternative reading, that an
    /// identical re-merge is a harmless no-op, holds for no tile shape here: a
    /// `Sum` accumulator would double, and a `Scalar` would grow a second entry.
    #[test]
    #[cfg_attr(
        not(debug_assertions),
        ignore = "the tile check `merge` closes with is a `debug_assert!`"
    )]
    #[should_panic(expected = "Invalid tile")]
    fn merge_rejects_a_repeated_position_carrying_the_same_value() {
        let mut tile = fn_int(vec![1], vec![10], Predicate::False);
        tile.merge(
            fn_int(vec![1], vec![10], Predicate::False),
            &Tiling::held_by(&tile),
        );
    }

    /// A store's changelog rejects a tick it already holds, for the same reason.
    ///
    /// The ticks are strictly ascending, so a repeat is not merely redundant: the
    /// fold that reads the changelog resolves a tick to the latest change at or
    /// below it, and two changes at one tick leave that undefined.
    #[test]
    #[cfg_attr(
        not(debug_assertions),
        ignore = "the tile check `merge` closes with is a `debug_assert!`"
    )]
    #[should_panic(expected = "Invalid tile")]
    fn merge_rejects_a_repeated_commit_tick() {
        let store = || Tile::Store {
            state: Box::new(Tile::record(HashMap::from([(
                "acc".into(),
                Tile::data_function(
                    Tile::Scalar(ColumnValue::UInts(vec![0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))),
                    Predicate::False,
                    BitSet::new(),
                ),
            )]))),
            seed: Box::new(Tile::record(HashMap::from([(
                "acc".into(),
                Tile::Scalar(ColumnValue::ints(vec![0])),
            )]))),
            decided: Box::new(one_row_decided(Tile::Scalar(ColumnValue::UInts(vec![0])))),
            frontier: Box::new(one_row_decided(Tile::Scalar(ColumnValue::UInts(vec![])))),
            closures: StoreClosures::uniform(false),
            attempts: Vec::new(),
        };
        let mut tile = store();
        tile.merge(store(), &Tiling::held_by(&tile));
    }

    #[test]
    fn merging_two_levels_with_disjoint_keys_runs_the_groups_together() {
        // Group 0 (d1=0): d2=[10, 11], cod=[100, 110]
        // Group 1 (d1=1): d2=[12],     cod=[120]
        let mut tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![10, 11],
            vec![100, 110],
            Predicate::False,
        );
        tile.merge(
            two_level_uint_int(vec![1], vec![0], vec![12], vec![120], Predicate::False),
            &Tiling::held_by(&tile),
        );
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![0, 1],
                vec![0, 2], // the second key's group starts at index 2 of the joined keys
                vec![10, 11, 12],
                vec![100, 110, 120],
                Predicate::False,
            )
        );
    }

    #[test]
    fn merge_record_recurses_per_field() {
        let make_record = |_: i64| {
            Tile::record(HashMap::from([(
                "x".into(),
                Tile::Scalar(ColumnValue::ints(vec![])),
            )]))
        };
        let mut tile = Tile::record(HashMap::from([(
            "x".into(),
            Tile::Scalar(ColumnValue::ints(vec![])),
        )]));
        tile.merge(
            Tile::record(HashMap::from([(
                "x".into(),
                Tile::Scalar(ColumnValue::ints(vec![7])),
            )])),
            &Tiling::held_by(&tile),
        );
        assert_eq!(
            tile,
            Tile::record(HashMap::from([(
                "x".into(),
                Tile::Scalar(ColumnValue::ints(vec![7])),
            )]))
        );
        let _ = make_record; // suppress unused warning
    }

    // ── Tile::to_guard ────────────────────────────────────────────────────────

    #[test]
    fn to_guard_scalar_empty_is_empty() {
        assert_eq!(
            Tile::Scalar(ColumnValue::ints(vec![]))
                .to_guard(&Tiling::held_by(&Tile::Scalar(ColumnValue::ints(vec![])))),
            TileGuard::Scalar(Predicate::False)
        );
    }

    #[test]
    fn to_guard_scalar_nonempty_is_universal() {
        assert_eq!(
            Tile::Scalar(ColumnValue::ints(vec![1]))
                .to_guard(&Tiling::held_by(&Tile::Scalar(ColumnValue::ints(vec![1])))),
            TileGuard::Scalar(Predicate::True)
        );
    }

    #[test]
    fn to_guard_one_level_wraps_domain_predicate() {
        let pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1, 2])));
        let tile = fn_int(vec![1, 2], vec![10, 20], pred.clone());
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            TileGuard::Function(FunctionGuard::Domain(pred))
        );
    }

    /// A one-level guard names every held key, whether or not the statement covers it, and
    /// nothing else held.
    #[test]
    fn to_guard_one_level_names_the_held_keys_the_statement_leaves_out() {
        let ints =
            |keys: Vec<i64>| Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(keys)));
        for statement in [Predicate::False, ints(vec![2]), ints(vec![2, 7])] {
            let tile = fn_int(vec![1, 2, 3], vec![10, 20, 30], statement.clone());
            let TileGuard::Function(FunctionGuard::Domain(named)) =
                tile.to_guard(&Tiling::held_by(&tile))
            else {
                panic!("a one-level guard is a domain guard")
            };
            let expected = ints(vec![1, 2, 3]).union(&statement);
            assert!(
                named.subsumes(&expected) && expected.subsumes(&named),
                "the guard of {statement:?} names {named:?}, not {expected:?}"
            );
        }
    }

    /// A single open group holds a prefix of itself, and the guard names it as the path to
    /// its last key rather than as the group's keys under every row.
    #[test]
    fn to_guard_two_levels_names_the_path_to_the_last_inner_key() {
        let tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![0, 1],
            vec![100, 110],
            Predicate::False,
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(0), Value::UInt(1)])
        );
    }

    /// Keys below the first one held may still arrive — a group's keys need not come in
    /// order — so what is held is no prefix, and the guard names the keys held alone.
    #[test]
    fn to_guard_names_no_prefix_over_keys_that_have_not_arrived() {
        let tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![10, 11],
            vec![100, 110],
            Predicate::False,
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        assert!(
            guard.covers_path(&[Value::UInt(0), Value::UInt(11)]),
            "{guard:?}"
        );
        assert!(
            !guard.covers_path(&[Value::UInt(0), Value::UInt(5)]),
            "{guard:?}"
        );
    }

    /// Whole groups before the last one make what is held a prefix, so the guard is the
    /// path through the open group's last key. The groups repeat their keys, which is what
    /// makes the precision observable: naming the open group's keys instead would release
    /// them under the whole group too.
    #[test]
    fn to_guard_two_levels_names_the_path_past_a_whole_group() {
        // Groups 0 and 1, both keyed 0 and 1; the predicate calls group 0 whole.
        let tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![0, 1, 0, 1],
            vec![100, 110, 200, 210],
            Predicate::at_or_below(Value::UInt(0)),
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(1), Value::UInt(1)])
        );
    }

    /// A last group the predicate calls whole is released by its key: the path through its last
    /// inner key would name less than the statement makes releasable.
    #[test]
    fn to_guard_two_levels_releases_a_whole_last_group_by_its_key() {
        let tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![0, 1, 0, 1],
            vec![100, 110, 200, 210],
            Predicate::at_or_below(Value::UInt(1)),
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(1)])
        );
    }

    /// A predicate that calls a key above the last one held complete makes that key
    /// releasable too, so what is held is no prefix ending at the last key.
    #[test]
    fn to_guard_two_levels_names_keys_complete_above_the_last_held() {
        let tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![0, 1, 0, 1],
            vec![100, 110, 200, 210],
            Predicate::at_or_below(Value::UInt(2)),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        for key in 0..=2 {
            assert!(guard.covers_path(&[Value::UInt(key)]), "{key}: {guard:?}");
        }
        assert!(!guard.covers_path(&[Value::UInt(3)]), "{guard:?}");
    }

    /// Under an open outer key, an inner statement naming keys above the last inner key held
    /// makes them releasable: the staircase through the last held one would leave them.
    #[test]
    fn to_guard_names_inner_keys_complete_above_the_last_held() {
        let beneath = Predicate::qualified(
            Predicate::exactly(&[Value::UInt(0)]),
            Predicate::at_or_below(Value::UInt(3)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 110]))),
                beneath,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(0), Value::UInt(3)])
        );
    }

    /// Under an open outer key, a last middle key the qualified statement calls whole is
    /// released by its path, not through the part of its group that is held.
    #[test]
    fn to_guard_releases_a_whole_last_inner_key_by_its_path() {
        let middle = Predicate::qualified(
            Predicate::exactly(&[Value::UInt(0)]),
            Predicate::at_or_below(Value::UInt(1)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                // The last middle key's group holds a prefix of its own, `[0, 1]`, which a
                // staircase through it would name.
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::Scalar(ColumnValue::UInts(vec![0, 0, 1])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                middle,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(0), Value::UInt(1)])
        );
    }

    /// An open outer key 0 over one group of the scalar keys `held`, the group stating
    /// `statement`.
    fn open_group_stating(held: Vec<u64>, statement: Predicate) -> Tile {
        let values = (0..held.len() as i64).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(held)),
                Box::new(Tile::Scalar(ColumnValue::ints(values))),
                Predicate::qualified(Predicate::exactly(&[Value::UInt(0)]), statement),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    fn uints(keys: &[u64]) -> Predicate {
        Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(keys.to_vec())))
    }

    /// The paths `[0..4, 0..8]` that `guard` covers, as `(outer, inner)` pairs.
    fn covered(guard: &TileGuard) -> Vec<(u64, u64)> {
        (0..4)
            .flat_map(|outer| (0..8).map(move |inner| (outer, inner)))
            .filter(|(outer, inner)| guard.covers_path(&[Value::UInt(*outer), Value::UInt(*inner)]))
            .collect()
    }

    /// A group whose statement calls every key complete is whole, so its key ends the
    /// staircase and nothing beneath it stays unreleased.
    #[test]
    fn to_guard_releases_a_group_its_statement_calls_whole_by_its_key() {
        let tile = open_group_stating(vec![0, 2], Predicate::True);
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(0)])
        );
    }

    /// Inner keys that a statement with a gap calls complete above the last key held are
    /// released beside the staircase through that key, and the keys in the gap are not.
    #[test]
    fn to_guard_releases_inner_statement_keys_above_the_last_held_beside_the_staircase() {
        let tile = open_group_stating(vec![0, 2], uints(&[1, 5]));
        let inner: Vec<u64> = covered(&tile.to_guard(&Tiling::held_by(&tile)))
            .into_iter()
            .map(|(outer, inner)| {
                assert_eq!(outer, 0, "only outer key 0 is held");
                inner
            })
            .collect();
        assert_eq!(inner, vec![0, 1, 2, 5]);
    }

    /// An outer statement with a gap above the last outer key, over a last group still open:
    /// the staircase runs through that group, and the statement's keys above it are released
    /// whole beside it.
    #[test]
    fn to_guard_releases_outer_statement_keys_beside_a_staircase_into_an_open_group() {
        let tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![0, 1, 0, 1],
            vec![100, 110, 200, 210],
            uints(&[0, 3]),
        );
        let expected: Vec<(u64, u64)> = (0..8)
            .map(|inner| (0, inner))
            .chain([(1, 0), (1, 1)])
            .chain((0..8).map(|inner| (3, inner)))
            .collect();
        assert_eq!(covered(&tile.to_guard(&Tiling::held_by(&tile))), expected);
    }

    /// Statement arms above the last key held at two levels keep the level and the enclosing
    /// path they were stated at as the staircase continues through both: middle keys `{0, 3}`
    /// under outer key 0, and inner keys `{0, 4}` under the path `[0, 1]`.
    #[test]
    fn to_guard_keeps_statement_arms_at_their_levels_through_two_levels() {
        let at = |path: &[u64]| -> Vec<Value> { path.iter().map(|k| Value::UInt(*k)).collect() };
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::Scalar(ColumnValue::UInts(vec![0, 0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                    Predicate::qualified(Predicate::exactly(&at(&[0, 1])), uints(&[0, 4])),
                    BitSet::new(),
                )),
                Predicate::qualified(Predicate::exactly(&at(&[0])), uints(&[0, 3])),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        let covered: Vec<(u64, u64)> = (0..5)
            .flat_map(|middle| (0..6).map(move |inner| (middle, inner)))
            .filter(|(middle, inner)| guard.covers_path(&at(&[0, *middle, *inner])))
            .collect();
        let expected: Vec<(u64, u64)> = (0..6)
            .map(|inner| (0, inner))
            .chain([(1, 0), (1, 4)])
            .chain((0..6).map(|inner| (3, inner)))
            .collect();
        assert_eq!(covered, expected, "{guard:?}");
    }

    /// A deleted key was delivered, so it still counts as held: a whole last group that was
    /// released already still ends the staircase at its key.
    #[test]
    fn to_guard_ends_at_a_whole_last_key_that_was_deleted() {
        let mut deleted = BitSet::new();
        deleted.insert(1);
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 110, 200, 210]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::at_or_below(Value::UInt(1)),
            deleted,
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            domain_prefix_held(vec![Value::UInt(1)])
        );
    }

    /// A group left open **between** whole ones makes the held region a staircase rather
    /// than a prefix, which is what the codomain arm is for: it names only the open group's
    /// keys, and the whole groups are released by their own keys. A filtered source
    /// completes keys sparsely, so the gap is a shape the drive produces.
    #[test]
    fn to_guard_two_levels_names_only_the_open_groups_keys() {
        // Groups 0, 1 and 2, all keyed 10 and 11; the predicate calls 0 and 2 whole.
        let tile = two_level_uint_int(
            vec![0, 1, 2],
            vec![0, 2, 4],
            vec![10, 11, 10, 11, 10, 11],
            vec![100, 110, 200, 210, 300, 310],
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 2]))),
        );
        let TileGuard::Or(arms) = tile.to_guard(&Tiling::held_by(&tile)) else {
            panic!("expected an Or over the two halves")
        };
        let codomain = arms
            .iter()
            .find_map(|a| match a {
                TileGuard::Function(FunctionGuard::Codomain(inner)) => Some(inner.as_ref()),
                _ => None,
            })
            .expect("the open group contributes a codomain arm");
        let TileGuard::Function(FunctionGuard::Domain(keys)) = codomain else {
            panic!("a codomain arm guards the inner domain, got {codomain:?}")
        };
        // Group 1's keys, named under group 1: groups 0 and 2 are released by their own keys.
        let at = |row: u64, key: u64| keys.contains_path(&[Value::UInt(row), Value::UInt(key)]);
        assert!(at(1, 10) && at(1, 11), "the open group's keys: {keys:?}");
        assert!(
            !at(0, 10) && !at(2, 11),
            "only the open group's keys: {keys:?}"
        );
        assert!(
            arms.iter()
                .any(|a| matches!(a, TileGuard::Function(FunctionGuard::Domain(_)))),
            "the whole group is released by its own key"
        );
    }

    #[test]
    fn to_guard_keeps_a_grouped_input_statement_unqualified() {
        let mut members = Vec::new();
        let mut starts = Vec::new();
        for group in 0..64 {
            starts.push(members.len());
            members.extend([group, group + 64]);
        }
        let complete =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts((0..128).collect())));
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints((0..64).collect())),
            Box::new(Tile::grouped(
                starts,
                Tile::Scalar(ColumnValue::UInts(members)),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1; 128]))),
                complete.clone(),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(complete),
            )))),
        );
    }

    #[test]
    fn to_guard_grouped_members_match_held_keys_and_completion_statements() {
        let keys = |mask: u64| {
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(
                (0..6).filter(|key| mask & (1 << key) != 0).collect(),
            )))
        };
        let mut rng = Lcg(47);
        for _ in 0..200 {
            let held: [u64; 3] = std::array::from_fn(|_| rng.next(64));
            let complete: [u64; 3] = std::array::from_fn(|_| rng.next(64));
            let global = rng.next(64);
            let whole_groups = rng.next(8);
            let mut statements = vec![keys(global)];
            let (mut starts, mut members) = (Vec::new(), Vec::new());
            for (row, mask) in held.iter().enumerate() {
                starts.push(members.len());
                members.extend((0..6).filter(|key| mask & (1 << key) != 0));
                let parent = Predicate::exactly(&[Value::UInt(row as u64)]);
                statements.push(Predicate::qualified(parent, keys(complete[row])));
            }
            let deleted = (0..members.len()).filter(|_| rng.next(3) == 0).collect();
            let inner = Tile::grouped(
                starts,
                Tile::Scalar(ColumnValue::UInts(members.clone())),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1; members.len()]))),
                Predicate::union_all(statements),
                deleted,
            );
            let tile = Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
                Box::new(inner),
                keys(whole_groups),
                BitSet::new(),
            );
            let guard = tile.to_guard(&Tiling::held_by(&tile));
            for row in 0..5 {
                let whole = whole_groups & (1 << row) != 0;
                assert_eq!(
                    guard.covers_path(&[Value::UInt(row)]),
                    whole,
                    "{tile:?}: {guard:?}"
                );
                for key in 0..9 {
                    let expected = whole
                        || global & (1 << key) != 0
                        || row < 3
                            && (held[row as usize] | complete[row as usize]) & (1 << key) != 0;
                    assert_eq!(
                        guard.covers_path(&[Value::UInt(row), Value::UInt(key)]),
                        expected,
                        "row {row}, member {key}: {tile:?}: {guard:?}",
                    );
                }
            }
        }
    }

    /// With every group whole there is nothing left for a codomain arm to name, so the
    /// guard is the domain half alone — which is what lets a consumer recognise it as
    /// universal where the predicate is.
    #[test]
    fn to_guard_two_levels_whole_groups_name_no_keys() {
        let tile = two_level_uint_int(
            vec![0],
            vec![0],
            vec![10, 11],
            vec![100, 110],
            Predicate::True,
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        assert!(
            matches!(
                guard,
                TileGuard::Function(FunctionGuard::Domain(Predicate::True))
            ),
            "expected the domain half alone, got {guard:?}"
        );
    }

    #[test]
    fn to_guard_two_levels_empty_inner_filters_codomain_arm() {
        // When the inner level is empty its guard is Predicate::False (empty).  flatten_or
        // must filter it out, leaving only the outer predicate as a plain Domain guard — not
        // wrapped in an Or.
        let pred = Predicate::at_or_below(Value::UInt(5));
        let tile = two_level_uint_int(vec![], vec![], vec![], vec![], pred.clone());
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        // The codomain arm is empty → filtered; only the domain arm remains.
        let TileGuard::Function(FunctionGuard::Domain(result_pred)) = guard else {
            panic!("expected a single Domain guard, got {guard:?}");
        };
        assert_eq!(result_pred, pred);
    }

    /// A statement two levels down, in a tile holding no key at any level, is named: no held row
    /// reaches it, so the guard reaches it through the statements of every level.
    #[test]
    fn to_guard_names_a_statement_two_levels_beneath_no_held_key() {
        let at = |path: &[u64]| -> Vec<Value> { path.iter().map(|k| Value::UInt(*k)).collect() };
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::grouped(
                vec![],
                Tile::Scalar(ColumnValue::UInts(vec![])),
                Box::new(Tile::grouped(
                    vec![],
                    Tile::Scalar(ColumnValue::UInts(vec![])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                    Predicate::qualified(Predicate::exactly(&at(&[1, 7])), uints(&[2])),
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        assert!(guard.covers_path(&at(&[1, 7, 2])), "{guard:?}");
        assert!(!guard.covers_path(&at(&[1, 7, 3])), "{guard:?}");
        assert!(!guard.covers_path(&at(&[1, 6, 2])), "{guard:?}");
    }

    /// A statement of a collection in a record's field, under an outer key the tile does not
    /// hold, is named through the field.
    #[test]
    fn to_guard_names_a_statement_in_a_record_field_beneath_a_key_not_held() {
        let at = |path: &[u64]| -> Vec<Value> { path.iter().map(|k| Value::UInt(*k)).collect() };
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::record(HashMap::from([(
                "xs".into(),
                Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                    Predicate::qualified(Predicate::exactly(&at(&[1])), uints(&[5])),
                    BitSet::new(),
                ),
            )]))),
            Predicate::False,
            BitSet::new(),
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        assert!(guard.covers_path(&at(&[1, 5])), "{guard:?}");
        assert!(!guard.covers_path(&at(&[1, 4])), "{guard:?}");
        assert!(!guard.covers_path(&at(&[0, 5])), "{guard:?}");
    }

    #[test]
    fn to_guard_record_recurses() {
        let tile = Tile::record(HashMap::from([
            ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
            ("b".into(), Tile::Scalar(ColumnValue::ints(vec![]))),
        ]));
        let TileGuard::Record(guards) = tile.to_guard(&Tiling::held_by(&tile)) else {
            panic!("expected Record guard");
        };
        assert_eq!(guards["a"], TileGuard::Scalar(Predicate::True));
        assert_eq!(guards["b"], TileGuard::Scalar(Predicate::False));
    }

    // ── Tile::Union ───────────────────────────────────────────────────────────

    /// A union over `rows`, each `Some(values)` an arm `some` holding the collection
    /// `{0 ↦ values[0], …}`, complete where `whole`, and each `None` an arm `none` holding `unit`.
    fn options(rows: &[Option<Vec<i64>>], whole: bool) -> Tile {
        let (mut some_rows, mut none_rows) = (Vec::new(), Vec::new());
        let (mut starts, mut keys, mut values) = (Vec::new(), Vec::new(), Vec::new());
        for (row, cell) in rows.iter().enumerate() {
            match cell {
                Some(vs) => {
                    some_rows.push(row);
                    starts.push(keys.len());
                    keys.extend((0..vs.len() as u64).collect::<Vec<_>>());
                    values.extend(vs.iter().copied());
                }
                None => none_rows.push(row),
            }
        }
        let n_none = none_rows.len();
        Tile::Union(TagMap::from_arms(vec![
            (
                crate::ccl::FieldKey::Name("none".into()),
                UnionArm {
                    rows: none_rows,
                    tile: Tile::Scalar(ColumnValue::Units(n_none)),
                },
            ),
            (
                crate::ccl::FieldKey::Name("some".into()),
                UnionArm {
                    rows: some_rows,
                    tile: Tile::grouped(
                        starts,
                        Tile::from_uints(keys),
                        Box::new(Tile::Scalar(ColumnValue::ints(values))),
                        if whole {
                            Predicate::True
                        } else {
                            Predicate::False
                        },
                        BitSet::new(),
                    ),
                },
            ),
        ]))
    }

    /// Rows under a collection follow one another, each landing in the arm of its own tag.
    #[test]
    fn merging_union_rows_appends_each_arm() {
        let mut held = options(&[Some(vec![1]), None], true);
        held.merge_rows(options(&[None, Some(vec![2, 3])], true));
        assert_eq!(
            held,
            options(&[Some(vec![1]), None, None, Some(vec![2, 3])], true)
        );
    }

    /// A gather takes each row from its own arm, as many times as it is named.
    #[test]
    fn selecting_union_rows_gathers_each_from_its_arm() {
        let tile = options(&[Some(vec![1]), None, Some(vec![2])], true);
        assert_eq!(
            tile.select_rows(&[2, 1, 2]),
            options(&[Some(vec![2]), None, Some(vec![2])], true)
        );
    }

    /// A filter keeps each arm's surviving rows, renumbered among those kept.
    #[test]
    fn retaining_union_rows_renumbers_each_arm() {
        let mut tile = options(&[Some(vec![1]), None, Some(vec![2])], true);
        tile.retain_rows(&[true, false, true]);
        assert_eq!(tile, options(&[Some(vec![1]), Some(vec![2])], true));
    }

    /// A whole value is releasable once its tag's payload is complete: the other arm names the
    /// row whole too, since it will never hold anything there.
    #[test]
    fn a_union_is_releasable_once_its_payload_is_complete() {
        assert!(
            options(&[Some(vec![1, 2])], true)
                .to_guard(&Tiling::held_by(&options(&[Some(vec![1, 2])], true)))
                .is_universal()
        );
        assert!(
            !options(&[Some(vec![1, 2])], false)
                .to_guard(&Tiling::held_by(&options(&[Some(vec![1, 2])], false)))
                .is_universal()
        );
    }

    /// A value whose tag holds no collection is releasable whole while the collection arm holds
    /// no row: that arm names nothing of its own, and the row whole, which it will never hold
    /// anything at. The arm's payload is a collection of collections, whose guard reads the row
    /// it stands under, and the arm stands under none.
    #[test]
    fn a_union_whose_nested_collection_arm_holds_no_row_is_releasable() {
        let groups = Tile::grouped(
            Vec::new(),
            Tile::from_uints(Vec::new()),
            Box::new(Tile::grouped(
                Vec::new(),
                Tile::from_uints(Vec::new()),
                Box::new(Tile::Scalar(ColumnValue::ints(Vec::new()))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let tile = Tile::Union(TagMap::from_arms(vec![
            (
                crate::ccl::FieldKey::Name("none".into()),
                UnionArm {
                    rows: vec![0],
                    tile: Tile::Scalar(ColumnValue::Units(1)),
                },
            ),
            (
                crate::ccl::FieldKey::Name("some".into()),
                UnionArm {
                    rows: Vec::new(),
                    tile: groups,
                },
            ),
        ]));
        assert!(
            tile.to_guard(&Tiling::held_by(&tile)).is_universal(),
            "{tile:?}"
        );
    }

    /// Releasing a whole value clears it, tag included.
    #[test]
    fn releasing_a_whole_union_clears_it() {
        let mut tile = options(&[Some(vec![1])], true);
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard, &Tiling::held_by(&tile));
        assert!(tile.is_empty(), "{tile:?}");
    }

    /// A key delivered twice merges what it holds: the two arrivals carry one tag, and the
    /// collection under it grows by the second's keys.
    #[test]
    fn a_union_payload_grows_under_a_repeated_key() {
        let keyed = |payload: Tile| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(payload),
                Predicate::False,
                BitSet::new(),
            )
        };
        let part = |key: u64, value: i64| {
            let Tile::Union(mut arms) = options(&[Some(vec![value])], false) else {
                unreachable!()
            };
            let some = arms
                .get_mut(&crate::ccl::FieldKey::Name("some".into()))
                .unwrap();
            some.tile = Tile::grouped(
                vec![0],
                Tile::from_uints(vec![key]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![value]))),
                Predicate::False,
                BitSet::new(),
            );
            Tile::Union(arms)
        };
        let mut merged = keyed(part(0, 10));
        merged.merge(keyed(part(1, 20)), &Tiling::held_by(&merged));
        let Tile::DataFunction { codomain, .. } = &merged else {
            panic!("a collection stays a collection: {merged:?}")
        };
        let Some((_, arm, slot)) = codomain.union_arm_at(0) else {
            panic!("the key's value carries its tag: {codomain:?}")
        };
        assert_eq!(slot, 0);
        assert_eq!(arm.tile.rows(), 1, "one row, the repeated key's");
        let Tile::DataFunction { domain, .. } = &arm.tile else {
            panic!("the payload is a level")
        };
        assert_eq!(domain.as_ref(), &Tile::from_uints(vec![0, 1]));
    }

    // ── Tile::complete_keys ───────────────────────────────────────────────────

    fn uint(v: u64) -> Value {
        Value::UInt(v)
    }

    /// Whether `key` is a complete key of `tile`, asserting that the
    /// predicate and the membership test agree.
    fn is_complete(tile: &Tile, key: u64) -> bool {
        let stated = tile
            .complete_keys(&Tiling::held_by(tile))
            .contains(&uint(key));
        assert_eq!(
            tile.complete_key_set(&Tiling::held_by(tile))
                .contains(&uint(key)),
            stated,
            "complete_key_set and complete_keys disagree at {key}: {tile:?}"
        );
        stated
    }

    /// A record `{k: Int, items: …}` per row of `rows`, each `(k, items, stated)`: `items` holds
    /// the keys `items` and states `stated` beneath the row's own path, `path` followed by the
    /// row's index.
    fn record_rows(path: &[Value], rows: &[(i64, Vec<u64>, Predicate)]) -> Tile {
        let mut starts = Vec::new();
        let mut keys = Vec::new();
        let mut statement = Predicate::False;
        for (row, (_, items, stated)) in rows.iter().enumerate() {
            starts.push(keys.len());
            keys.extend(items.iter().copied());
            let mut at = path.to_vec();
            at.push(uint(row as u64));
            statement = statement.union(&Predicate::qualified(
                Predicate::exactly(&at),
                stated.clone(),
            ));
        }
        let values = keys.iter().map(|&k| k as i64).collect();
        Tile::record(
            [
                (
                    "k".into(),
                    Tile::Scalar(ColumnValue::ints(rows.iter().map(|r| r.0).collect())),
                ),
                (
                    "items".into(),
                    Tile::grouped(
                        starts,
                        Tile::from_uints(keys),
                        Box::new(Tile::Scalar(ColumnValue::ints(values))),
                        statement,
                        BitSet::new(),
                    ),
                ),
            ]
            .into(),
        )
    }

    /// A held record row whose every field is complete is a complete key although its level
    /// states nothing of it; a row whose collection is open is not; a key the level states is,
    /// held or not.
    #[test]
    fn a_record_row_whole_in_parts_is_a_complete_key() {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(record_rows(
                &[],
                &[
                    (0, vec![0, 1], Predicate::True),
                    (7, vec![0], Predicate::point(uint(0))),
                ],
            )),
            Predicate::point(uint(9)),
            BitSet::new(),
        );
        let complete = tile.complete_keys(&Tiling::held_by(&tile));
        assert!(is_complete(&tile, 0), "row 0 is whole: {complete:?}");
        assert!(
            !is_complete(&tile, 1),
            "row 1's items are open: {complete:?}"
        );
        assert!(
            is_complete(&tile, 9),
            "key 9 is stated absent: {complete:?}"
        );
    }

    /// A statement beneath every key finishes only the rows held: it does not say that a key
    /// which has not arrived never will.
    #[test]
    fn a_statement_beneath_the_keys_completes_only_held_keys() {
        let mut values = record_rows(&[], &[(0, vec![0], Predicate::True)]);
        let Tile::Record { fields, .. } = &mut values else {
            unreachable!("record_rows builds a record")
        };
        let Some(Tile::DataFunction {
            domain_predicate, ..
        }) = fields.get_mut("items")
        else {
            unreachable!("items is a collection")
        };
        *domain_predicate = Predicate::True;
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(values),
            Predicate::False,
            BitSet::new(),
        );
        let complete = tile.complete_keys(&Tiling::held_by(&tile));
        assert!(is_complete(&tile, 0), "{complete:?}");
        assert!(
            !is_complete(&tile, 5),
            "key 5 has not arrived: {complete:?}"
        );
    }

    /// Beneath two collection levels, an outer key is complete once the level beneath states
    /// the rest of its keys and its one held row is whole in parts. With the level beneath
    /// open, it is not.
    #[rstest::rstest]
    fn a_record_row_beneath_two_levels_completes_its_outer_key(
        #[values(false, true)] inner_closed: bool,
    ) {
        let inner_stated = match inner_closed {
            true => Predicate::qualified(
                Predicate::point(uint(0)),
                Predicate::True.minus(&Predicate::point(uint(0))),
            ),
            false => Predicate::False,
        };
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(record_rows(&[uint(0)], &[(1, vec![0, 1], Predicate::True)])),
                inner_stated,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let complete = tile.complete_keys(&Tiling::held_by(&tile));
        assert_eq!(is_complete(&tile, 0), inner_closed, "{complete:?}");
    }

    /// A union-valued row is a complete key once its tag's payload is complete, and a row whose
    /// tag holds no collection once it is held.
    #[rstest::rstest]
    fn a_union_row_is_a_complete_key_once_its_payload_is(#[values(false, true)] whole: bool) {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(options(&[Some(vec![1, 2]), None], whole)),
            Predicate::False,
            BitSet::new(),
        );
        let complete = tile.complete_keys(&Tiling::held_by(&tile));
        assert_eq!(is_complete(&tile, 0), whole, "{complete:?}");
        assert!(
            is_complete(&tile, 1),
            "`none` holds no collection: {complete:?}"
        );
    }

    // ── Tile::complete_paths_at over answers ─────────────────────────────────

    /// `K ⤇ J ⤇ {a: Int, items: L ⤇ Int}` with one outer key 0, the inner keys `inner` beneath
    /// it, each record holding the item 0, and `items` stating `stated(j)` beneath `[0, j]`.
    fn records_beneath_a_key(inner: &[u64], stated: impl Fn(u64) -> Predicate) -> Tile {
        let path = |j: u64| {
            Predicate::qualified(
                Predicate::point(Value::UInt(0)),
                Predicate::point(Value::UInt(j)),
            )
        };
        let items_stated = inner.iter().fold(Predicate::False, |all, &j| {
            all.union(&Predicate::qualified(path(j), stated(j)))
        });
        let n = inner.len();
        let records = Tile::record(
            [
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1; n]))),
                (
                    "items".into(),
                    Tile::grouped(
                        (0..n).collect(),
                        Tile::from_uints(vec![0; n]),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![5; n]))),
                        items_stated,
                        BitSet::new(),
                    ),
                ),
            ]
            .into(),
        );
        Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(inner.to_vec()),
                Box::new(records),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    #[test]
    fn a_nested_record_path_waits_for_its_last_scalar_field() {
        let level = CurryLevel::new(1);
        for (b, ready) in [(vec![], false), (vec![20], true)] {
            let item = Tile::record(
                [
                    ("a".into(), Tile::Scalar(ColumnValue::ints(vec![10]))),
                    ("b".into(), Tile::Scalar(ColumnValue::ints(b))),
                ]
                .into(),
            );
            let items = Tile::grouped(
                vec![0],
                Tile::from_uints(vec![5]),
                Box::new(item),
                Predicate::False,
                BitSet::new(),
            );
            let tile = Tile::data_function(
                Tile::from_uints(vec![7]),
                Box::new(items),
                Predicate::False,
                BitSet::new(),
            );
            let path = [uint(7), uint(5)];
            assert_eq!(
                tile.held_values_complete_at(level, &Tiling::held_by(&tile)),
                [ready]
            );
            let complete = tile.complete_paths_at(level, &Tiling::held_by(&tile));
            assert_eq!(complete.contains_path(&path), ready);
            assert!(!complete.contains_path(&[uint(7), uint(6)]));
            assert!(
                !tile
                    .complete_keys(&Tiling::held_by(&tile))
                    .contains(&uint(7))
            );
        }
    }

    /// Beneath a key, a held record row whose collection is complete is a complete path though
    /// no level states it; one whose collection is open is not.
    #[test]
    fn a_record_row_whole_in_parts_is_a_complete_path_beneath_a_key() {
        let tile = records_beneath_a_key(&[0, 1], |j| match j {
            0 => Predicate::True,
            _ => Predicate::False,
        });
        let complete = tile.complete_paths_at(CurryLevel::new(1), &Tiling::held_by(&tile));
        let at = |j| complete.contains_path(&[Value::UInt(0), Value::UInt(j)]);
        assert!(at(0), "[0, 0]'s items are complete: {complete:?}");
        assert!(!at(1), "[0, 1]'s items are open: {complete:?}");
        assert!(
            !tile
                .complete_keys(&Tiling::held_by(&tile))
                .contains(&Value::UInt(0)),
            "key 0 can still gain inner keys: {tile:?}"
        );
    }

    /// A statement beneath every path finishes only the paths held: it does not say that a path
    /// which has not arrived never will.
    #[test]
    fn a_statement_beneath_the_paths_completes_only_held_paths() {
        let mut tile = records_beneath_a_key(&[0], |_| Predicate::True);
        let Tile::Record { fields, .. } = tile.values_at_mut(CurryLevel::new(2)) else {
            unreachable!("the values beneath two levels are records")
        };
        let Some(Tile::DataFunction {
            domain_predicate, ..
        }) = fields.get_mut("items")
        else {
            unreachable!("items is a collection")
        };
        *domain_predicate = Predicate::True;
        let complete = tile.complete_paths_at(CurryLevel::new(1), &Tiling::held_by(&tile));
        assert!(
            complete.contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "{complete:?}"
        );
        assert!(
            !complete.contains_path(&[Value::UInt(0), Value::UInt(2)]),
            "[0, 2] has not arrived: {complete:?}"
        );
    }

    /// Held scalars beneath a key are complete paths; a path the level states stays one.
    #[test]
    fn held_scalars_beneath_a_key_are_complete_paths() {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![3]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![30]))),
                Predicate::qualified(
                    Predicate::point(Value::UInt(0)),
                    Predicate::point(Value::UInt(9)),
                ),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let complete = tile.complete_paths_at(CurryLevel::new(1), &Tiling::held_by(&tile));
        assert!(
            complete.contains_path(&[Value::UInt(0), Value::UInt(3)]),
            "{complete:?}"
        );
        assert!(
            complete.contains_path(&[Value::UInt(0), Value::UInt(9)]),
            "{complete:?}"
        );
        assert!(
            !complete.contains_path(&[Value::UInt(0), Value::UInt(4)]),
            "{complete:?}"
        );
    }

    /// `K ⤇ J ⤇ L ⤇ M ⤇ Int`, one key 0 at each level, with the deepest level stating
    /// `deepest` and no other level stating anything.
    fn a_chain_of_one_key(deepest: Predicate) -> Tile {
        let level = |inner: Tile, stated: Predicate| {
            Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(inner),
                stated,
                BitSet::new(),
            )
        };
        let ints = Tile::Scalar(ColumnValue::ints(vec![5]));
        level(
            level(
                level(level(ints, deepest), Predicate::False),
                Predicate::False,
            ),
            Predicate::False,
        )
    }

    /// A statement at a deeper level completes the groups beneath it, and leaves every held
    /// ancestor open: an ancestor can still gain a key whose group is empty.
    #[test]
    fn a_statement_at_a_deeper_level_leaves_a_held_ancestor_open() {
        let tile = a_chain_of_one_key(Predicate::True);
        let at = |level: usize, path: &[Value]| {
            tile.complete_paths_at(CurryLevel::new(level), &Tiling::held_by(&tile))
                .contains_path(path)
        };
        let zeros = |n: usize| vec![Value::UInt(0); n];
        assert!(at(3, &zeros(4)), "the deepest key is stated: {tile:?}");
        assert!(
            at(2, &zeros(3)),
            "[0, 0, 0]'s group is stated whole: {tile:?}"
        );
        assert!(
            !at(1, &zeros(2)),
            "[0, 0] can still gain a key whose group is empty: {tile:?}"
        );
        assert!(!is_complete(&tile, 0), "0 can still gain keys: {tile:?}");
    }

    /// Keys `0` and `1`, each holding a one-key group, where the level beneath states only the
    /// group under `0` whole.
    fn two_keys_with_the_first_group_stated(deleted: BitSet) -> Tile {
        Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![5, 6]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            deleted,
        )
    }

    /// A held key whose group the level beneath states whole is stated at its own level, and
    /// a key whose group is open stays unstated. Stating twice states what stating once does.
    #[test]
    fn stating_held_complete_paths_states_a_key_whose_group_is_stated() {
        let mut tile = two_keys_with_the_first_group_stated(BitSet::new());
        assert_eq!(
            tile.unstated_complete_paths(&Tiling::held_by(&tile)),
            Some((CurryLevel::OUTERMOST, vec![vec![Value::UInt(0)]])),
            "key 0's value is complete and unstated: {tile:?}"
        );
        tile.state_held_complete(&Tiling::held_by(&tile));
        let stated = tile.completion_at(CurryLevel::OUTERMOST);
        assert!(stated.contains_path(&[Value::UInt(0)]), "{tile:?}");
        assert!(!stated.contains_path(&[Value::UInt(1)]), "{tile:?}");
        assert_eq!(
            tile.unstated_complete_paths(&Tiling::held_by(&tile)),
            None,
            "{tile:?}"
        );
        let once = tile.clone();
        tile.state_held_complete(&Tiling::held_by(&tile));
        assert_eq!(tile, once);
    }

    #[test]
    fn unstated_nested_values_and_stated_paths_give_the_same_completeness() {
        let mut tile = two_keys_with_the_first_group_stated(BitSet::new());
        for _ in 0..2 {
            assert!(is_complete(&tile, 0), "the first group is complete");
            assert!(!is_complete(&tile, 1), "the second group can grow");
            tile.state_held_complete(&Tiling::held_by(&tile));
        }
    }

    /// A cut that keeps part of a key's group, after `state_held_complete` stated the key, takes
    /// back the key's statement: the answer states complete only the paths it keeps beneath
    /// the key, so stating held complete paths may run before the cut.
    #[test]
    fn a_cut_keeping_part_of_a_stated_group_states_only_the_paths_kept() {
        use crate::ccl::BaseType;
        use crate::interpreter::Projection;
        let uint = Extent::Base(BaseType::UInt);
        let tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![5, 6]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        tile.state_held_complete(&Tiling::held_by(&tile));
        assert!(
            tile.completion_at(CurryLevel::OUTERMOST)
                .contains_path(&[Value::UInt(0)]),
            "key 0's group is stated, so key 0 is: {tile:?}"
        );
        let kept = Predicate::qualified(
            Predicate::point(Value::UInt(0)),
            Predicate::point(Value::UInt(5)),
        );
        tile.restrict_to(&Projection::keys_at(CurryLevel::new(1), kept), &tiling);
        let path = |keys: &[u64]| keys.iter().map(|&k| Value::UInt(k)).collect::<Vec<_>>();
        assert!(
            !tile
                .completion_at(CurryLevel::OUTERMOST)
                .contains_path(&path(&[0])),
            "key 0 holds part of its group: {tile:?}"
        );
        let beneath = tile.completion_at(CurryLevel::new(1));
        assert!(beneath.contains_path(&path(&[0, 5])), "{tile:?}");
        assert!(
            !beneath.contains_path(&path(&[0, 6])),
            "the cut path is not stated: {tile:?}"
        );
        assert_eq!(
            tile.unstated_complete_paths(&Tiling::held_by(&tile)),
            None,
            "{tile:?}"
        );
    }

    /// A deleted key is never stated, whatever its value holds.
    #[test]
    fn stating_held_complete_paths_leaves_a_deleted_key_unstated() {
        let mut tile = two_keys_with_the_first_group_stated(BitSet::from_iter([0]));
        assert!(
            !is_complete(&tile, 0),
            "the deleted row supplies no held value"
        );
        assert_eq!(
            tile.unstated_complete_paths(&Tiling::held_by(&tile)),
            None,
            "{tile:?}"
        );
        tile.state_held_complete(&Tiling::held_by(&tile));
        assert!(
            !tile
                .completion_at(CurryLevel::OUTERMOST)
                .contains_path(&[Value::UInt(0)]),
            "{tile:?}"
        );
    }

    /// A group is complete where its level states every key beneath its path apart from held
    /// keys whose values are complete; a key neither stated nor held leaves it open.
    #[test]
    fn a_group_stated_apart_from_its_held_complete_keys_is_complete() {
        let group = |held: u64| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![held]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))),
                    Predicate::qualified(
                        Predicate::point(Value::UInt(0)),
                        Predicate::True.minus(&Predicate::point(Value::UInt(3))),
                    ),
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let held_three = group(3);
        assert!(
            is_complete(&held_three, 0),
            "3 is held and final: {held_three:?}"
        );
        let held_four = group(4);
        assert!(
            !is_complete(&held_four, 0),
            "3 can still arrive: {held_four:?}"
        );
    }

    /// A variant row is complete where its arm's value is.
    #[test]
    fn a_variant_row_is_complete_where_its_arm_s_value_is() {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Union(
                [
                    (
                        crate::ccl::FieldKey::Name("running".into()),
                        UnionArm {
                            rows: vec![0],
                            tile: Tile::Aggregation {
                                kind: AggregateKind::Sum,
                                accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))),
                                terminal: vec![false],
                            },
                        },
                    ),
                    (
                        crate::ccl::FieldKey::Name("plain".into()),
                        UnionArm {
                            rows: vec![1],
                            tile: Tile::Scalar(ColumnValue::ints(vec![2])),
                        },
                    ),
                ]
                .into_iter()
                .collect(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert!(
            !is_complete(&tile, 0),
            "0's arm holds a running sum: {tile:?}"
        );
        assert!(is_complete(&tile, 1), "1's arm holds a scalar: {tile:?}");
    }

    /// An accumulator is complete once terminal, at the outermost level and beneath a key.
    #[test]
    fn a_running_sum_is_not_complete() {
        let sums = |terminal: Vec<bool>| Tile::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![1; terminal.len()]))),
            terminal,
        };
        let outermost = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(sums(vec![false, true])),
            Predicate::False,
            BitSet::new(),
        );
        assert!(
            !is_complete(&outermost, 0),
            "0's sum is running: {outermost:?}"
        );
        assert!(
            is_complete(&outermost, 1),
            "1's sum is final: {outermost:?}"
        );

        let beneath = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0, 1]),
                Box::new(sums(vec![false, true])),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let complete = beneath.complete_paths_at(CurryLevel::new(1), &Tiling::held_by(&beneath));
        assert!(
            !complete.contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "[0, 0]'s sum is running: {complete:?}"
        );
        assert!(
            complete.contains_path(&[Value::UInt(0), Value::UInt(1)]),
            "[0, 1]'s sum is final: {complete:?}"
        );
    }

    /// Two levels beneath the outermost, a held path whose group the level beneath states
    /// complete under it is a complete path.
    #[test]
    fn a_complete_group_two_levels_down_is_a_complete_path() {
        let path = Predicate::qualified(
            Predicate::qualified(
                Predicate::point(Value::UInt(0)),
                Predicate::point(Value::UInt(0)),
            ),
            Predicate::point(Value::UInt(0)),
        );
        let tile = a_chain_of_one_key(Predicate::qualified(path, Predicate::True));
        let complete = tile.complete_paths_at(CurryLevel::new(2), &Tiling::held_by(&tile));
        let at =
            |last| complete.contains_path(&[Value::UInt(0), Value::UInt(0), Value::UInt(last)]);
        assert!(at(0), "[0, 0, 0]'s group is complete: {complete:?}");
        assert!(!at(1), "[0, 0, 1] has not arrived: {complete:?}");
        assert!(
            !tile
                .complete_paths_at(CurryLevel::new(1), &Tiling::held_by(&tile))
                .contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "[0, 0] can still gain keys: {tile:?}"
        );
    }

    // ── Tile::merge stating rows whole by parts ───────────────────────────────

    /// Key 0 holding `{k: 1, items: [item ↦ item]}`, with `items` stating `items_stated` beneath
    /// key 0 and nothing stated at the outermost level. A part read through `items` alone carries
    /// no `k`.
    pub(super) fn part_of_row_zero(item: u64, items_stated: Predicate, with_k: bool) -> Tile {
        let k = match with_k {
            true => Tile::Scalar(ColumnValue::ints(vec![1])),
            false => Tile::Scalar(ColumnValue::ints(vec![])),
        };
        let absent = match with_k {
            true => HashMap::new(),
            false => [("k".into(), BitSet::from_iter([0]))].into(),
        };
        Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Record {
                fields: [
                    ("k".into(), k),
                    (
                        "items".into(),
                        Tile::grouped(
                            vec![0],
                            Tile::from_uints(vec![item]),
                            Box::new(Tile::Scalar(ColumnValue::ints(vec![item as i64]))),
                            Predicate::qualified(Predicate::point(Value::UInt(0)), items_stated),
                            BitSet::new(),
                        ),
                    ),
                ]
                .into(),
                absent,
            }),
            Predicate::False,
            BitSet::new(),
        )
    }

    fn release_k_only() -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                ("k".into(), TileGuard::Scalar(Predicate::True)),
                (
                    "items".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                ),
            ]
            .into(),
        ))))
    }

    /// A row completed in parts stays complete after its scalar field is released. A gap
    /// in its collection leaves it open both before and after the release.
    #[rstest::rstest]
    fn merging_the_parts_of_a_row_preserves_completion_across_release(
        #[values(false, true)] gap: bool,
    ) {
        let mut merged = part_of_row_zero(0, Predicate::point(Value::UInt(0)), true);
        let rest = match gap {
            false => Predicate::True.minus(&Predicate::point(Value::UInt(0))),
            // Item 1 is held, so it is complete; item 2 is neither held nor stated.
            true => Predicate::True.minus(&Predicate::at_or_below(Value::UInt(2))),
        };
        merged.merge(part_of_row_zero(1, rest, false), &Tiling::held_by(&merged));
        assert_eq!(is_complete(&merged, 0), !gap);
        // Release the scalar field while the enclosing key and its collection remain live.
        merged.remove_guarded(release_k_only(), &Tiling::held_by(&merged));
        merged.compact();
        assert_eq!(merged.paths_at(CurryLevel::OUTERMOST), [vec![uint(0)]]);
        assert_eq!(
            merged.level_statement().contains(&Value::UInt(0)),
            !gap,
            "{merged:?}"
        );
    }

    /// A row whose collection closed before its scalar field arrived is stated once the field
    /// arrives, as it is when the parts arrive the other way round: the field's part carries no
    /// statement.
    #[test]
    fn a_row_completed_by_its_last_field_stays_complete_after_release() {
        let mut merged = part_of_row_zero(0, Predicate::True, false);
        merged.merge(
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::record(
                    [
                        ("k".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
                        (
                            "items".into(),
                            Tile::grouped(
                                vec![0],
                                Tile::from_uints(vec![]),
                                Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                                Predicate::False,
                                BitSet::new(),
                            ),
                        ),
                    ]
                    .into(),
                )),
                Predicate::False,
                BitSet::new(),
            ),
            &Tiling::held_by(&merged),
        );
        assert!(
            merged
                .complete_keys(&Tiling::held_by(&merged))
                .contains(&Value::UInt(0)),
            "{merged:?}"
        );
        merged.remove_guarded(release_k_only(), &Tiling::held_by(&merged));
        merged.compact();
        assert_eq!(merged.paths_at(CurryLevel::OUTERMOST), [vec![uint(0)]]);
        assert!(
            merged.level_statement().contains(&Value::UInt(0)),
            "{merged:?}"
        );
    }

    #[test]
    fn releasing_a_field_preserves_completion_inside_a_record_collection() {
        let path = [uint(0), uint(0)];
        let sub = Tile::grouped(
            vec![0],
            Tile::from_uints(vec![5]),
            Box::new(Tile::from_ints(vec![7])),
            Predicate::qualified(Predicate::exactly(&path), Predicate::True),
            BitSet::new(),
        );
        let item =
            Tile::record([("b".into(), Tile::from_ints(vec![1])), ("sub".into(), sub)].into());
        let items = Tile::grouped(
            vec![0],
            Tile::from_uints(vec![0]),
            Box::new(item),
            Predicate::False,
            BitSet::new(),
        );
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::record(
                [
                    ("k".into(), Tile::from_ints(vec![1])),
                    ("items".into(), items),
                ]
                .into(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let release_b = TileGuard::Record(
            [
                ("b".into(), TileGuard::Scalar(Predicate::True)),
                (
                    "sub".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                ),
            ]
            .into(),
        );
        let beneath = |g| TileGuard::Function(FunctionGuard::Codomain(Box::new(g)));
        tile.remove_guarded(
            beneath(TileGuard::Record(
                [
                    ("k".into(), TileGuard::Scalar(Predicate::False)),
                    ("items".into(), beneath(release_b)),
                ]
                .into(),
            )),
            &Tiling::held_by(&tile),
        );
        tile.compact();
        assert!(
            !tile
                .complete_keys(&Tiling::held_by(&tile))
                .contains(&uint(0))
        );
        // A later delivery closes membership of items. Its only key lost b on release.
        let Tile::Record { fields, .. } = tile.deepest_values_mut() else {
            unreachable!()
        };
        let Some(Tile::DataFunction {
            domain_predicate, ..
        }) = fields.get_mut("items")
        else {
            unreachable!()
        };
        *domain_predicate = domain_predicate.union(&Predicate::qualified(
            Predicate::point(uint(0)),
            Predicate::True.minus(&Predicate::point(uint(0))),
        ));
        assert!(
            tile.complete_keys(&Tiling::held_by(&tile))
                .contains(&uint(0)),
            "{tile:?}"
        );
    }

    /// Beneath an outer key, a record row whose collection is complete is stated at its own
    /// level; the outer key, whose inner keys can still grow, is not.
    #[test]
    fn a_release_preserves_a_complete_record_row_at_its_own_level() {
        let inner_path = Predicate::qualified(
            Predicate::point(Value::UInt(0)),
            Predicate::point(Value::UInt(0)),
        );
        let records = Tile::record(
            [
                ("k".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
                (
                    "items".into(),
                    Tile::grouped(
                        vec![0],
                        Tile::from_uints(vec![0]),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![5]))),
                        Predicate::qualified(inner_path, Predicate::True),
                        BitSet::new(),
                    ),
                ),
            ]
            .into(),
        );
        let mut cache = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(records),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        cache.remove_guarded(
            inner_release_guard(Predicate::point(uint(0))),
            &Tiling::held_by(&cache),
        );
        cache.compact();
        assert!(
            cache
                .completion_at(CurryLevel::new(1))
                .contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "[0, 0]'s items are complete: {cache:?}"
        );
        assert!(
            !cache.level_statement().contains(&Value::UInt(0)),
            "key 0 can still gain inner keys: {cache:?}"
        );
    }

    // ── Tile::remove_guarded ──────────────────────────────────────────────────

    #[test]
    fn remove_guarded_scalar_universal_clears() {
        let mut tile = Tile::Scalar(ColumnValue::ints(vec![42]));
        tile.remove_guarded(TileGuard::Scalar(Predicate::True), &Tiling::held_by(&tile));
        assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![])));
    }

    #[test]
    fn remove_guarded_scalar_empty_is_noop() {
        let mut tile = Tile::Scalar(ColumnValue::ints(vec![42]));
        tile.remove_guarded(TileGuard::Scalar(Predicate::False), &Tiling::held_by(&tile));
        assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![42])));
    }

    #[test]
    fn remove_guarded_one_level_removes_matching_entries() {
        // Logically removes domain value 1 (index 0); physical arrays are unchanged.
        let pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1])));
        let mut tile = fn_int(vec![1, 2], vec![10, 20], Predicate::True);
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Domain(pred)),
            &Tiling::held_by(&tile),
        );
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = &tile
        else {
            panic!("expected a collection tile");
        };
        // Physical arrays are unchanged.
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2])))
        );
        assert_eq!(
            *codomain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20])))
        );
        // Index 0 (key 1) is logically deleted.
        assert!(deleted.contains(0), "index 0 should be deleted");
        assert!(!deleted.contains(1), "index 1 should not be deleted");
    }

    #[test]
    fn release_matches_adjacent_integer_keys_across_machine_boundaries() {
        use crate::int::Int;

        let low = Int::from(i64::MIN);
        let high = Int::from(i64::MAX);
        let bounds = [&low - &Int::ONE, low, high.clone(), &high + &Int::ONE];
        let key_column = |keys: &[Int]| Tile::Scalar(ColumnValue::from_int_values(keys.to_vec()));
        let mut tile = Tile::data_function(
            key_column(&bounds),
            Box::new(Tile::from_ints(vec![10, 20, 30, 40])),
            Predicate::True,
            BitSet::new(),
        );
        for (keys, expected) in [(&bounds[..2], vec![0, 1]), (&bounds[2..], vec![0, 1, 2, 3])] {
            let predicate = Predicate::from_column_value(&key_column(keys));
            let complement = Predicate::True.minus(&predicate);
            for key in &bounds {
                let key = Value::Int(key.clone());
                assert_ne!(predicate.contains(&key), complement.contains(&key));
            }
            tile.remove_guarded(
                TileGuard::Function(FunctionGuard::Domain(predicate)),
                &Tiling::held_by(&tile),
            );
            let Tile::DataFunction { deleted, .. } = &tile else {
                panic!("expected a collection tile");
            };
            assert_eq!(deleted.iter().collect::<Vec<_>>(), expected);
        }
    }

    #[test]
    fn remove_guarded_one_level_full_release_clears() {
        let mut tile = fn_int(vec![1, 2], vec![10, 20], Predicate::True);
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard, &Tiling::held_by(&tile));
        // Physical arrays are unchanged; logical length is 0.
        assert!(tile.is_empty());
    }

    #[test]
    fn remove_guarded_two_levels_removes_matching_inner_keys() {
        // d1=[0,1], offsets=[0,2], d2=[10,11,12], cod=[100,110,120]
        // Logically removes d2=11 (flat index 1); physical arrays are unchanged.
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 12],
            vec![100, 110, 120],
            Predicate::False,
        );
        let pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![11])));
        tile.remove_guarded(inner_release_guard(pred), &Tiling::held_by(&tile));
        let Tile::DataFunction {
            codomain: groups, ..
        } = &tile
        else {
            panic!("expected a collection");
        };
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = groups.as_ref()
        else {
            panic!("expected a collection of collections");
        };
        // Physical arrays unchanged.
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![10, 11, 12])))
        );
        assert_eq!(
            **codomain,
            Tile::Scalar(ColumnValue::ints(vec![100, 110, 120]))
        );
        // Only key 11 is logically deleted.
        assert!(!deleted.contains(0));
        assert!(deleted.contains(1));
        assert!(!deleted.contains(2));
    }

    #[test]
    fn a_released_parent_hides_its_child_but_keeps_the_same_key_in_a_sibling() {
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 1],
            vec![7, 7],
            vec![70, 71],
            Predicate::False,
        );
        let child = |parent| {
            inner_release_guard(Predicate::exactly(&[Value::UInt(parent), Value::UInt(7)]))
        };
        assert!(tile.contains_guarded(&child(0)));
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0)))),
            &Tiling::held_by(&tile),
        );
        assert!(!tile.contains_guarded(&child(0)));
        assert!(tile.contains_guarded(&child(1)));
    }

    #[test]
    fn remove_guarded_two_levels_prunes_empty_group() {
        // d1=[0,1], offsets=[0,2], d2=[10,11,12], cod=[100,110,120]
        // Logically removes d2=10 (idx 0) and d2=11 (idx 1); physical arrays unchanged.
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 12],
            vec![100, 110, 120],
            Predicate::False,
        );
        let pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![10, 11])));
        tile.remove_guarded(inner_release_guard(pred), &Tiling::held_by(&tile));
        let Tile::DataFunction {
            codomain: groups, ..
        } = &tile
        else {
            panic!("expected a collection");
        };
        let Tile::DataFunction { deleted, .. } = groups.as_ref() else {
            panic!("expected a collection of collections");
        };
        assert!(deleted.contains(0));
        assert!(deleted.contains(1));
        assert!(!deleted.contains(2));
    }

    /// A release marks the element the guard names, **at that element's own level**, and
    /// `compact` is what takes its group with it. Marking the entries beneath it instead
    /// would leave a released group and a filtered-empty one the same shape.
    #[test]
    fn remove_guarded_two_levels_domain_marks_the_named_group() {
        // d1=[0,1], offsets=[0,2], d2=[10,11,12], cod=[100,110,120]
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 12],
            vec![100, 110, 120],
            Predicate::False,
        );
        let pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0])));
        tile.remove_guarded(
            TileGuard::Function(FunctionGuard::Domain(pred)),
            &Tiling::held_by(&tile),
        );
        let Tile::DataFunction {
            deleted,
            codomain: groups,
            ..
        } = &tile
        else {
            panic!("expected a collection");
        };
        assert!(deleted.contains(0), "the named group is marked");
        assert!(!deleted.contains(1), "its sibling is not");
        let Tile::DataFunction { deleted: inner, .. } = groups.as_ref() else {
            panic!("expected a collection of collections");
        };
        assert!(
            inner.is_empty(),
            "the entries beneath it are not marked; `compact` takes them"
        );

        tile.compact();
        let Tile::DataFunction {
            domain,
            codomain: groups,
            ..
        } = &tile
        else {
            panic!("expected a collection");
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![1]))),
            "group 0 is gone"
        );
        let Tile::DataFunction {
            row_starts,
            domain: inner_keys,
            ..
        } = groups.as_ref()
        else {
            panic!("expected a collection of collections");
        };
        assert_eq!(
            *inner_keys,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![12]))),
            "with its entries"
        );
        assert_eq!(*row_starts, vec![0]);
    }

    #[test]
    fn remove_guarded_record_recurses() {
        let mut tile = Tile::record(HashMap::from([
            ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
            ("b".into(), Tile::Scalar(ColumnValue::ints(vec![2]))),
        ]));
        tile.remove_guarded(
            TileGuard::Record(HashMap::from([
                ("a".into(), TileGuard::Scalar(Predicate::True)),
                ("b".into(), TileGuard::Scalar(Predicate::False)),
            ])),
            &Tiling::held_by(&tile),
        );
        let Tile::Record { fields, .. } = &tile else {
            panic!()
        };
        assert_eq!(fields["a"], Tile::Scalar(ColumnValue::ints(vec![])));
        assert_eq!(fields["b"], Tile::Scalar(ColumnValue::ints(vec![2])));
    }

    // ── round-trip: to_guard → remove_guarded ────────────────────────────────

    #[test]
    fn round_trip_one_level_full_release() {
        let mut tile = fn_int(vec![1, 2, 3], vec![10, 20, 30], Predicate::True);
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard, &Tiling::held_by(&tile));
        assert_eq!(
            tile.to_guard(&Tiling::held_by(&tile)),
            TileGuard::Function(FunctionGuard::Domain(Predicate::True))
        );
    }

    #[test]
    fn round_trip_two_levels_full_release() {
        // After logical deletion, to_guard() still sees all physical entries, so
        // the guard is unchanged (including deleted entries for complete source releasing).
        let mut tile = two_level_uint_int(
            vec![0, 1],
            vec![0, 2],
            vec![10, 11, 12],
            vec![100, 110, 120],
            Predicate::False,
        );
        let guard = tile.to_guard(&Tiling::held_by(&tile));
        tile.remove_guarded(guard.clone(), &Tiling::held_by(&tile));
        assert_eq!(tile.to_guard(&Tiling::held_by(&tile)), guard);
        // Emptiness is per level, which is the distinction a collection's own keys make.
        // The inner level is empty: every entry it holds is logically deleted. The outer
        // is not: the guard never named its keys, because nothing says their groups are
        // complete, and a collection that still knows its keys still knows something.
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!("a collection stays a collection")
        };
        assert!(
            codomain.is_empty(),
            "every entry is logically deleted: {codomain:?}"
        );
        assert!(!tile.is_empty(), "the outer keys are still data: {tile:?}");
    }

    // ── Tile::retain_keys ─────────────────────────────────────────────────────

    fn three_groups() -> Tile {
        two_level_uint_int(
            vec![10, 20, 30],
            vec![0, 2, 5],
            vec![0, 1, 2, 3, 4, 5],
            vec![100, 110, 200, 210, 220, 300],
            Predicate::False,
        )
    }

    #[test]
    fn retain_keys_keep_all_is_noop() {
        let mut tile = three_groups();
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&[true; 6]);
        assert_eq!(tile, three_groups());
    }

    /// A filter whose predicate has answered every entry it holds withholds none: `withhold`
    /// then drops the rejected keys as `retain_keys` does and leaves the statement as it was.
    #[test]
    fn withhold_nothing_is_retain_keys() {
        let stated = Predicate::at_or_below(Value::UInt(20));
        let keep = [true, false, true];
        let groups = || {
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 2, 5],
                vec![0, 1, 2, 3, 4, 5],
                vec![100, 110, 200, 210, 220, 300],
                stated.clone(),
            )
        };
        let mut withheld_none = groups();
        withheld_none.withhold(
            CurryLevel::OUTERMOST,
            &keep,
            &[],
            &Tiling::held_by(&withheld_none),
        );
        let mut retained = groups();
        retained.retain_keys(&keep);
        assert_eq!(withheld_none, retained);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &withheld_none
        else {
            unreachable!("two_level_uint_int is a collection")
        };
        assert_eq!(*domain_predicate, stated);
    }

    #[test]
    fn retain_keys_keep_none_leaves_every_group_empty() {
        let mut tile = three_groups();
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&[false; 6]);
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 0, 0],
                vec![],
                vec![],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_keep_entire_first_group() {
        let mut tile = three_groups();
        // Keep positions 0,1 (group 10); groups 20 and 30 are left empty.
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| i < 2).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 2, 2],
                vec![0, 1],
                vec![100, 110],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_keep_entire_middle_group() {
        let mut tile = three_groups();
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| (2..5).contains(&i)).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 0, 3],
                vec![2, 3, 4],
                vec![200, 210, 220],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_keep_entire_last_group() {
        let mut tile = three_groups();
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| i == 5).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 0, 0],
                vec![5],
                vec![300],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_drop_entire_middle_group() {
        let mut tile = three_groups();
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| !(2..5).contains(&i)).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 2, 2],
                vec![0, 1, 5],
                vec![100, 110, 300],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_partial_mask_within_group() {
        let mut tile = three_groups();
        // One survivor in each of groups 10 and 20; group 30 keeps nothing.
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| i == 1 || i == 3).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 1, 2],
                vec![1, 3],
                vec![110, 210],
                Predicate::False
            )
        );
    }

    #[test]
    fn retain_keys_partial_mask_empties_the_groups_it_clears() {
        let mut tile = three_groups();
        // Keep d2[2] and d2[4] (both in group 20); groups 10 and 30 are left empty.
        let Tile::DataFunction { codomain, .. } = &mut tile else {
            unreachable!("three_groups is a collection of collections")
        };
        codomain.retain_keys(&(0..6).map(|i| i == 2 || i == 4).collect::<Vec<bool>>());
        assert_eq!(
            tile,
            two_level_uint_int(
                vec![10, 20, 30],
                vec![0, 0, 2],
                vec![2, 4],
                vec![200, 220],
                Predicate::False
            )
        );
    }

    /// `Sum` accumulators, one row per key, each row already terminal.
    fn sums(acc: Vec<i64>) -> Tile {
        let rows = acc.len();
        Tile::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tile::Scalar(ColumnValue::ints(acc))),
            terminal: vec![true; rows],
        }
    }

    /// The accumulator column of the aggregation at `level`.
    fn accumulated(tile: &Tile, level: usize) -> Tile {
        let Tile::Aggregation { accumulator, .. } = tile.values_at(CurryLevel::new(level)) else {
            panic!("expected an aggregation at level {level}: {tile:?}");
        };
        let column @ Tile::Scalar(_) = accumulator.as_ref() else {
            panic!("expected a column accumulator: {accumulator:?}");
        };
        column.clone()
    }

    /// A delivery of new keys over aggregations appends one accumulator per key, and
    /// folds none of them into another.
    #[test]
    fn merging_new_keys_over_aggregations_keeps_one_accumulator_each() {
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(sums(vec![10, 20])),
            Predicate::False,
            BitSet::new(),
        );
        tile.merge(
            Tile::data_function(
                Tile::from_uints(vec![2]),
                Box::new(sums(vec![30])),
                Predicate::False,
                BitSet::new(),
            ),
            &Tiling::held_by(&tile),
        );
        assert!(validate_tile(&tile), "{tile:?}");
        assert_eq!(
            accumulated(&tile, 1),
            Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))
        );
    }

    /// Two outer keys both grown: the inner keys interleave the two sides, `0`'s old and
    /// new keys and then `1`'s, and each aggregation follows its own key.
    #[test]
    fn merging_interleaved_rows_over_aggregations_keeps_each_with_its_key() {
        let two_groups = |inner: u64, acc: Vec<i64>| {
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_uints(vec![inner, inner]),
                    Box::new(sums(acc)),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let mut tile = two_groups(100, vec![1, 3]);
        tile.merge(two_groups(200, vec![2, 4]), &Tiling::held_by(&tile));
        assert!(validate_tile(&tile), "{tile:?}");
        assert_eq!(
            tile.values_at(CurryLevel::new(1))
                .key_paths(&[vec![Value::UInt(0)], vec![Value::UInt(1)]]),
            vec![
                vec![Value::UInt(0), Value::UInt(100)],
                vec![Value::UInt(0), Value::UInt(200)],
                vec![Value::UInt(1), Value::UInt(100)],
                vec![Value::UInt(1), Value::UInt(200)],
            ]
        );
        assert_eq!(
            accumulated(&tile, 2),
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4]))
        );
    }

    /// An aggregation beside a level the delivery grew is one row both sides delivered, at
    /// every key they share, and folds its two contributions by the aggregate's law.
    #[test]
    fn a_regrown_key_folds_the_aggregation_beside_it() {
        let keyed = |xs: u64, acc: Vec<i64>| {
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::record(HashMap::from([
                    ("agg".into(), sums(acc)),
                    (
                        "xs".into(),
                        Tile::grouped(
                            vec![0, 1],
                            Tile::from_uints(vec![xs, xs]),
                            Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                            Predicate::False,
                            BitSet::new(),
                        ),
                    ),
                ]))),
                Predicate::False,
                BitSet::new(),
            )
        };
        let mut tile = keyed(100, vec![1, 10]);
        tile.merge(keyed(200, vec![2, 20]), &Tiling::held_by(&tile));
        assert!(validate_tile(&tile), "{tile:?}");
        let Tile::DataFunction { codomain, .. } = &tile else {
            panic!("expected a collection: {tile:?}");
        };
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            panic!("expected a record: {codomain:?}");
        };
        let Tile::Aggregation { accumulator, .. } = &fields["agg"] else {
            panic!("expected an aggregation: {fields:?}");
        };
        assert_eq!(
            accumulator.as_ref(),
            &Tile::Scalar(ColumnValue::ints(vec![3, 30]))
        );
    }

    /// A key delivered before its value, merged with one delivered with it, leaves the
    /// value column neither empty nor one value per key, which the in-place append refuses
    /// as the key-matching merge does.
    #[test]
    #[should_panic(expected = "neither empty nor one value per row")]
    fn appending_a_value_beside_a_key_without_one_is_refused() {
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::False,
            BitSet::new(),
        );
        tile.merge(
            Tile::data_function(
                Tile::from_uints(vec![1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![5]))),
                Predicate::False,
                BitSet::new(),
            ),
            &Tiling::held_by(&tile),
        );
    }

    /// Groups `0` and `1` holding the keys `3` and `4` beneath them, whose keys follow the level
    /// beneath, with that level stating `beneath`.
    fn groups_following(beneath: Predicate) -> Tile {
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 40]))),
                beneath,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut tile
        else {
            unreachable!("a collection")
        };
        *keys_follow_beneath = KeysFollow::Follows;
        tile
    }

    /// A level whose keys follow the level beneath is complete once the level beneath is
    /// complete under every path, at every key, those not held included; before that it states
    /// what its `domain_predicate` does.
    #[test]
    fn keys_that_follow_the_level_beneath_are_complete_once_it_is() {
        let open = groups_following(Predicate::at_or_below(Value::UInt(3)));
        assert!(open.level_statement().is_false(), "{open:?}");
        assert!(!open.is_terminal(&Tiling::held_by(&open)));
        let whole = groups_following(Predicate::True);
        assert!(whole.level_statement().is_true(), "{whole:?}");
        assert!(whole.is_terminal(&Tiling::held_by(&whole)));
        assert!(
            whole
                .completion_at(CurryLevel::OUTERMOST)
                .contains(&Value::UInt(7))
        );
        assert!(
            whole
                .to_guard(&Tiling::held_by(&whole))
                .whole_keys()
                .contains(&Value::UInt(7))
        );
    }

    /// An operator that replaces the values beneath a following level, such as a per-group
    /// function, sets the flag to `KeysFollow::DoesNot` and keeps what the level stated through
    /// it: a level complete through the flag stays complete, and one that was not gains nothing.
    #[test]
    fn replacing_the_values_beneath_a_following_level_clears_it() {
        let follows = |tile: &Tile| {
            matches!(
                tile,
                Tile::DataFunction {
                    keys_follow_beneath: KeysFollow::Follows,
                    ..
                }
            )
        };
        let mut whole = groups_following(Predicate::True);
        whole.unfollow_values_at(CurryLevel::new(1));
        assert!(!follows(&whole), "{whole:?}");
        assert!(whole.level_statement().is_true(), "{whole:?}");
        let mut open = groups_following(Predicate::at_or_below(Value::UInt(3)));
        open.unfollow_values_at(CurryLevel::new(1));
        assert!(!follows(&open), "{open:?}");
        assert!(open.level_statement().is_false(), "{open:?}");
    }

    /// Withholding a path beneath a key its level states complete keeps every other path beneath
    /// that key complete, although the level beneath states nothing of its own: a merge drops a
    /// statement beneath a path an enclosing level states ([`Tile::drop_covered_completion`]).
    #[test]
    fn withholding_one_path_beneath_a_stated_key_keeps_its_siblings_complete() {
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![1, 2]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        let withheld: &[Value] = &[Value::UInt(0), Value::UInt(1)];
        tile.withhold(
            CurryLevel::new(1),
            &[false, true],
            &[withheld],
            &Tiling::held_by(&tile),
        );
        let path = |keys: &[u64]| keys.iter().map(|&k| Value::UInt(k)).collect::<Vec<_>>();
        assert!(
            !tile
                .completion_at(CurryLevel::OUTERMOST)
                .contains_path(&path(&[0])),
            "key 0 waits for its withheld path: {tile:?}"
        );
        let beneath = tile.completion_at(CurryLevel::new(1));
        assert!(!beneath.contains_path(&path(&[0, 1])), "{tile:?}");
        assert!(
            beneath.contains_path(&path(&[0, 2])) && beneath.contains_path(&path(&[0, 3])),
            "the held sibling and the absent key stay complete: {tile:?}"
        );
    }

    /// The last item completes its row by its value alone. After releasing it the row's
    /// statement still names the row.
    #[test]
    fn a_row_completed_by_its_last_item_stays_complete_when_the_item_is_released() {
        let row = |items: Vec<u64>, values: Vec<i64>, beneath: Predicate| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(items),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    beneath,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let mut cache = row(
            vec![0, 1, 2, 3],
            vec![10, 11, 12, 13],
            Predicate::qualified(
                Predicate::point(Value::UInt(0)),
                Predicate::True.minus(&Predicate::point(Value::UInt(4))),
            ),
        );
        cache.merge(
            row(vec![4], vec![14], Predicate::False),
            &Tiling::held_by(&cache),
        );
        assert!(is_complete(&cache, 0));
        cache.remove_guarded(
            inner_release_guard(Predicate::point(uint(4))),
            &Tiling::held_by(&cache),
        );
        cache.compact();
        assert!(
            cache
                .completion_at(CurryLevel::OUTERMOST)
                .contains(&Value::UInt(0)),
            "item 4 was the last open one, so row 0 is complete: {cache:?}"
        );
        assert_eq!(
            cache.unstated_complete_paths(&Tiling::held_by(&cache)),
            None,
            "{cache:?}"
        );
    }

    #[test]
    fn withholding_one_row_preserves_derived_completion_in_its_sibling() {
        let mut children = groups_following(Predicate::True);
        let Tile::DataFunction { row_starts, .. } = &mut children else {
            unreachable!("the children form a collection")
        };
        *row_starts = vec![0, 1];
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![7, 8]),
            Box::new(children),
            Predicate::False,
            BitSet::new(),
        );
        tile.withhold(
            CurryLevel::OUTERMOST,
            &[true, false],
            &[&[Value::UInt(8)]],
            &Tiling::held_by(&tile),
        );
        let complete = tile.completion_at(CurryLevel::new(1));
        assert!(
            complete.contains_path(&[Value::UInt(7), Value::UInt(0)]),
            "the retained row keeps the completion derived from its children"
        );
        assert!(
            !complete.contains_path(&[Value::UInt(8), Value::UInt(1)]),
            "the withheld row leaves its children open"
        );
    }

    /// A withheld key's prefix is stated incomplete, and the level stops following the level
    /// beneath, whose statement would otherwise widen it back over the key withheld.
    #[test]
    fn withholding_a_key_of_a_following_level_takes_it_out_of_the_statement() {
        let mut tile = groups_following(Predicate::True);
        let withheld: &[Value] = &[Value::UInt(1)];
        tile.withhold(
            CurryLevel::OUTERMOST,
            &[true, false],
            &[withheld],
            &Tiling::held_by(&tile),
        );
        let stated = tile.level_statement();
        assert!(!stated.contains(&Value::UInt(1)), "{tile:?}");
        assert!(stated.contains(&Value::UInt(0)), "{tile:?}");
    }

    /// A cut to some of a following level's keys keeps what the level stated through the flag,
    /// over the keys kept: a key with no group among them is still complete.
    #[test]
    fn a_cut_of_a_following_level_keeps_its_derived_statement() {
        let mut tile = groups_following(Predicate::True);
        tile.restrict_to_paths(
            CurryLevel::OUTERMOST,
            &Predicate::point(Value::UInt(0)).union(&Predicate::point(Value::UInt(7))),
        );
        let stated = tile.level_statement();
        assert!(stated.contains(&Value::UInt(7)), "{tile:?}");
        assert!(!stated.contains(&Value::UInt(1)), "{tile:?}");
    }

    /// Reopening a key also reopens its children. The sibling keeps the completion
    /// it inherited while the parent followed the level beneath.
    #[test]
    fn narrowing_a_following_level_takes_the_region_out_of_its_derived_statement() {
        let mut tile = groups_following(Predicate::True);
        tile.unstate_down(&[Predicate::point(Value::UInt(1))]);
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &tile
        else {
            unreachable!("a collection")
        };
        assert_eq!(*keys_follow_beneath, KeysFollow::DoesNot, "{tile:?}");
        let children = tile.completion_at(CurryLevel::new(1));
        assert!(
            !children.contains_path(&[Value::UInt(1), Value::UInt(4)]),
            "reopening a key clears its child statement"
        );
        assert!(
            children.contains_path(&[Value::UInt(0), Value::UInt(3)]),
            "reopening a key preserves its sibling's child statement"
        );
        let stated = tile.level_statement();
        assert!(!stated.contains(&Value::UInt(1)), "{tile:?}");
        assert!(stated.contains(&Value::UInt(7)), "{tile:?}");
    }

    /// A level's keys follow a collection beneath it, so a flag over values that are no
    /// collection is invalid.
    #[test]
    fn a_level_following_no_collection_is_invalid() {
        let flat = |follows: KeysFollow| Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
            codomain: Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: follows,
        };
        assert!(validate_tile(&flat(KeysFollow::Unstated)));
        assert!(validate_tile(&flat(KeysFollow::DoesNot)));
        assert!(!validate_tile(&flat(KeysFollow::Follows)));
        assert!(validate_tile(&groups_following(Predicate::True)));
    }

    /// A cut keeps a level following the level beneath. A merge keeps it beside a side holding no
    /// key, and drops it beside a side holding keys that does not follow.
    #[test]
    fn a_cut_keeps_a_following_level_and_a_merge_keeps_it_where_both_sides_do() {
        let follows = |tile: &Tile| match tile {
            Tile::DataFunction {
                keys_follow_beneath,
                ..
            } => *keys_follow_beneath == KeysFollow::Follows,
            other => panic!("a collection, got {other:?}"),
        };
        let mut tile = groups_following(Predicate::at_or_below(Value::UInt(3)));
        tile.restrict_to_paths(CurryLevel::new(1), &Predicate::point(Value::UInt(3)));
        assert!(follows(&tile), "{tile:?}");
        let other = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![2])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![5])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![50]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let empty = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::grouped(
                vec![],
                Tile::Scalar(ColumnValue::UInts(vec![])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let mut beside_empty = tile.clone();
        beside_empty.merge(empty.clone(), &Tiling::held_by(&beside_empty));
        assert!(follows(&beside_empty), "{beside_empty:?}");
        let mut reversed = other.clone();
        reversed.merge(tile.clone(), &Tiling::held_by(&reversed));
        assert!(!follows(&reversed), "{reversed:?}");
        let mut empty_first = beside_empty.clone();
        empty_first.merge(other.clone(), &Tiling::held_by(&empty_first));
        let mut empty_last = tile.clone();
        empty_last.merge(other.clone(), &Tiling::held_by(&empty_last));
        empty_last.merge(empty, &Tiling::held_by(&empty_last));
        assert_eq!(
            follows(&empty_first),
            follows(&empty_last),
            "a three-way merge states the same whichever two merge first"
        );
        assert_eq!(empty_first.level_statement(), empty_last.level_statement());
        tile.merge(other, &Tiling::held_by(&tile));
        assert!(!follows(&tile), "{tile:?}");
    }

    /// A merge unites what the sides state, whether a side states its keys through the flag or in
    /// its predicate: a following level complete through the flag, merged with an empty level
    /// that does not follow, stays complete, as the same level with its statement written into its
    /// predicate does, in either order.
    #[test]
    fn a_merge_that_does_not_follow_keeps_what_a_following_side_states() {
        let through_flag = groups_following(Predicate::True);
        let mut in_predicate = through_flag.clone();
        in_predicate.state_derived();
        let not_following = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::grouped(
                vec![],
                Tile::Scalar(ColumnValue::UInts(vec![])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
        .with_keys_follow(CurryLevel::new(0), KeysFollow::DoesNot);
        for side in [through_flag, in_predicate] {
            let mut after = side.clone();
            after.merge(not_following.clone(), &Tiling::held_by(&after));
            let mut before = not_following.clone();
            before.merge(side.clone(), &Tiling::held_by(&before));
            for merged in [after, before] {
                assert!(merged.level_statement().is_true(), "{side:?}: {merged:?}");
            }
        }
    }

    /// A merge of two sides holding no key states what the sides state, in either order. One that
    /// states its keys do not follow keeps the merged level from following, so the level beneath
    /// completes nothing more of it; what a following side states through the flag stays stated.
    /// One that states nothing leaves the other's flag.
    #[test]
    fn an_empty_side_that_does_not_follow_keeps_a_merge_from_following() {
        use KeysFollow::{DoesNot, Follows, Unstated};
        // No key at either level, the level beneath stating `beneath`.
        let empty = |follows: KeysFollow, beneath: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![])),
                Box::new(Tile::grouped(
                    vec![],
                    Tile::Scalar(ColumnValue::UInts(vec![])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
                    beneath,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
            .with_keys_follow(CurryLevel::new(0), follows)
        };
        let follows = |tile: &Tile| match tile {
            Tile::DataFunction {
                keys_follow_beneath,
                ..
            } => *keys_follow_beneath,
            other => panic!("a collection, got {other:?}"),
        };
        let both_orders = |a: Tile, b: Tile| {
            let mut ab = a.clone();
            ab.merge(b.clone(), &Tiling::held_by(&ab));
            let mut ba = b;
            ba.merge(a, &Tiling::held_by(&ba));
            [ab, ba]
        };
        let not_following = empty(DoesNot, Predicate::False);
        for merged in both_orders(not_following.clone(), empty(Follows, Predicate::True)) {
            assert_eq!(follows(&merged), DoesNot, "{merged:?}");
            assert!(merged.level_statement().is_true(), "{merged:?}");
        }
        for merged in both_orders(not_following, empty(Follows, Predicate::False)) {
            assert_eq!(follows(&merged), DoesNot, "{merged:?}");
            assert!(merged.level_statement().is_false(), "{merged:?}");
        }
        for merged in both_orders(
            empty(Unstated, Predicate::False),
            empty(Follows, Predicate::True),
        ) {
            assert_eq!(follows(&merged), Follows, "{merged:?}");
            assert!(merged.level_statement().is_true(), "{merged:?}");
        }
    }
}
