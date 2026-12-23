use std::borrow::Cow;

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use crate::interpreter::{ColumnValue, UnionArm};
#[cfg(test)]
use std::sync::PoisonError;

#[cfg(test)]
use bit_set::BitSet;

use super::materialize::materialize_complete_value;
use super::*;
use crate::interpreter::operator_graph::value;
use crate::{
    ccl::{FieldKey, TagMap, V_NONE, V_SOME},
    interpreter::{
        Consumer, Projection, SubscribeContext, Value, shared_consumer, tiling::FunctionGuard,
        tuple_field,
    },
};

// ---------------------------------------------------------------------------
// CheckedLookup / CheckedLookupProducer
// ---------------------------------------------------------------------------

/// The checked lookup `c[k]` — decide whether `k` is a key of `c`, and answer
/// `` `some(c(k)) `` or `` `none ``.
///
/// A key present in the domain supplies its payload tile, which may still be growing.
/// A missing key supplies `` `none `` once the domain states that position complete.
pub struct CheckedLookup {
    /// Identity and the answer's tiling, one `` {`none | `some{𝑉}} `` per key.
    base: OperatorBase,
    /// Where the collection and the keys come from — see [`LookupSource`].
    source: LookupSource,
}

/// The two ways a lookup's operands reach this operator.
///
/// Which one it is follows from where the lookup sits, not from the collection: `lookup?` is
/// applied to a `(collection, key)` pair, and op-conversion either still has that pair as a
/// term or has already assembled it into a stream of rows.
enum LookupSource {
    /// Both operands still terms, so each compiles as its own source: the collection is read
    /// once and every key answered against it.
    Split {
        collection: Arc<dyn TileOperator>,
        keys: Arc<dyn TileOperator>,
    },
    /// One stream of `(collection, key)` rows, the point-free form of a lookup inside an
    /// iteration. Field 0 carries the collection, either tiled or boxed.
    Paired(Arc<dyn TileOperator>),
}

impl CheckedLookup {
    /// Look keys up in `collection`, with both operands as their own sources. The answer
    /// takes the keys' shape: a scalar for `m[1]`, a stream wherever the keys are one.
    pub fn split(
        collection: Arc<dyn TileOperator>,
        keys: Arc<dyn TileOperator>,
        option_extent: &Extent,
    ) -> Result<Self, String> {
        check_collection(collection.tiling())?;
        let option = Tiling::from_extent(option_extent);
        let tiling = with_values_at(keys.tiling(), CurryLevel::values_of(keys.tiling()), option);
        Ok(Self {
            base: OperatorBase::new(tiling),
            source: LookupSource::Split { collection, keys },
        })
    }

    /// Look each row's key up in that row's collection, over an assembled stream of
    /// `(collection, key)` pairs. The rows are the innermost level of the stream, and the answer
    /// keeps every level above them.
    pub fn paired(pairs: Arc<dyn TileOperator>, option_extent: &Extent) -> Result<Self, String> {
        if !pairs.tiling().is_data_function() {
            return Err(format!(
                "`lookup?` over an assembled pair needs a stream of rows, got {}",
                pairs.tiling()
            ));
        }
        let level = CurryLevel::values_of(pairs.tiling());
        let Tiling::Record(fields) = pairs.tiling().values_at(level) else {
            return Err(format!(
                "`lookup?`'s input rows must be `(collection, key)` pairs, got {}",
                pairs.tiling().values_at(level)
            ));
        };
        let collection = fields
            .get(&tuple_field(0))
            .ok_or_else(|| "`lookup?`'s input rows have no collection field".to_string())?;
        check_collection(collection)?;
        let option = Tiling::from_extent(option_extent);
        match fields.get(&tuple_field(1)) {
            Some(t) if is_materializable_key_tiling(t) => {}
            other => {
                return Err(format!(
                    "`lookup?` needs a key value in field 1, got {}",
                    other.map_or_else(|| "no field".to_string(), Tiling::to_string)
                ));
            }
        }
        let tiling = with_values_at(pairs.tiling(), level, option);
        Ok(Self {
            base: OperatorBase::new(tiling),
            source: LookupSource::Paired(pairs),
        })
    }
}

fn check_collection(tiling: &Tiling) -> Result<(), String> {
    match tiling {
        Tiling::DataFunction { .. } | Tiling::Scalar(Extent::Function { .. }) => Ok(()),
        other => Err(format!("`lookup?` needs a collection, got {other}")),
    }
}

#[cfg(test)]
fn answer_tiling(keys: &Tiling, option_extent: Extent) -> Tiling {
    with_values_at(
        keys,
        CurryLevel::values_of(keys),
        Tiling::from_extent(&option_extent),
    )
}

fn is_materializable_key_tiling(tiling: &Tiling) -> bool {
    match tiling {
        Tiling::Scalar(_) => true,
        Tiling::Record(fields) => fields.values().all(is_materializable_key_tiling),
        Tiling::Union(arms) => arms.values().all(is_materializable_key_tiling),
        Tiling::DataFunction { codomain, .. } => is_materializable_key_tiling(codomain),
        Tiling::Store { .. } | Tiling::Aggregation { .. } => false,
    }
}

impl TileOperator for CheckedLookup {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        match &self.source {
            LookupSource::Split { collection, keys } => {
                visit(value("collection", &**collection));
                visit(value("keys", &**keys));
            }
            LookupSource::Paired(pairs) => visit(value("pairs", &**pairs)),
        }
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let source = match &self.source {
            // Two inputs, so both wake the same consumer. The collection is what decides an
            // absence, so when it settles after the keys it is the input that completes the
            // answer — subscribed with a consumer of its own it would settle with nobody
            // scheduled to read it (see `shared_consumer`).
            LookupSource::Split { collection, keys } => {
                let shared = shared_consumer(consumer);
                // A stream of keys is pulled at the projection, and each answer sits at its key's
                // position; the collection is read whole, since every key is answered against
                // all of it.
                let keys = keys.clone().subscribe(
                    keys.tiling().universal_guard(),
                    consumer_keeping_keys_if(
                        keys.tiling().is_data_function(),
                        forwarding_consumer_keeping_keys(&shared),
                    ),
                    cx,
                );
                let collection = collection.clone().subscribe(
                    collection.tiling().universal_guard(),
                    forwarding_consumer(&shared),
                    cx,
                );
                ProducerSource::Split { collection, keys }
            }
            // One input, carrying both operands, so there is nothing to share.
            LookupSource::Paired(pairs) => ProducerSource::Paired(pairs.clone().subscribe(
                pairs.tiling().universal_guard(),
                // The pairs are pulled at the projection, and each answer sits at its
                // row's position.
                consumer,
                cx,
            )),
        };
        forwarding_subscription(CheckedLookupProducer {
            base: ProducerBase::new(
                CheckedLookupProducer::alloc_id(),
                &self.base.tiling,
                self.clone(),
                cx,
            ),
            source,
        })
    }
}

struct CheckedLookupProducer {
    base: ProducerBase,
    source: ProducerSource,
}

/// [`LookupSource`] after subscription.
enum ProducerSource {
    Split {
        collection: Box<dyn TileProducer>,
        keys: Box<dyn TileProducer>,
    },
    Paired(Box<dyn TileProducer>),
}

/// The extent of the keys of the collection `tiling` tiles: a level, or a map value per row.
fn collection_keys(tiling: &Tiling) -> Extent {
    tiling
        .domain_extent()
        .unwrap_or_else(|| panic!("a lookup reads a collection, which tiles as {tiling}"))
}

/// `` `some(v) `` — the tag a present key answers with.
#[cfg(test)]
fn some_of(v: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(V_SOME),
        inner: Box::new(v),
    }
}

#[cfg(test)]
fn none() -> Value {
    Value::Union {
        tag: FieldKey::Name(V_NONE),
        inner: Box::new(Value::Unit),
    }
}

/// A shared collection has one run. A paired collection has a run per row and
/// inherits completion from the rows above it. A boxed collection is complete on arrival.
enum RowCollection<'a> {
    Tiled {
        tile: &'a Tile,
        per_row: bool,
        complete: Predicate,
    },
    Boxed {
        cells: &'a Tile,
        per_row: bool,
    },
}

/// One query's answer against a [`RowCollection`].
enum Answer {
    /// The key has not arrived, the collection may still gain it, or the value a cell layout
    /// carries at it is not yet materializable: the query is withheld.
    Pending,
    /// The collection states the key's position complete and lacks it: `` `none ``.
    Absent,
    /// A tiled collection holds the key at codomain row `entry`, which `read` places beneath the
    /// query's path: `` `some `` of that entry.
    Present { entry: usize, read: ValueRead },
    /// A boxed collection binds the key to this value: `` `some `` of it.
    Stored(Value),
}

impl<'a> RowCollection<'a> {
    /// Paired input supplies the number of query paths and their completion.
    fn new(tile: &'a Tile, paired: Option<(usize, &Predicate)>) -> Self {
        match tile {
            Tile::Scalar(_) => Self::Boxed {
                cells: tile,
                per_row: paired.is_some(),
            },
            Tile::DataFunction { row_starts, .. } => {
                let mut complete = tile.level_statement();
                let per_row = match paired {
                    Some((rows, above)) if row_starts.len() == rows => {
                        complete = above.descend(1).union(&complete);
                        true
                    }
                    // A run count that differs from the row count reads the input as one
                    // collection shared by every row, which only one run can be.
                    _ => {
                        assert!(
                            row_starts.len() <= 1,
                            "lookup needs one run per row or one shared run, got {} runs for {} \
                             rows",
                            row_starts.len(),
                            paired.map_or(0, |(rows, _)| rows)
                        );
                        false
                    }
                };
                Self::Tiled {
                    tile,
                    per_row,
                    complete,
                }
            }
            other => panic!("checked lookup needs a collection, got {other:?}"),
        }
    }

    fn answer(&self, row: usize, path: &[Value], key: Value, layout: &Tiling) -> Answer {
        match self {
            Self::Boxed { cells, per_row } => {
                match cells.value_at(if *per_row { row } else { 0 }) {
                    Some(Value::Function(bindings)) => bindings
                        .into_iter()
                        .find(|b| b.input == key)
                        .map_or(Answer::Absent, |b| Answer::Stored(b.output)),
                    Some(other) => panic!("checked lookup needs a collection, got {other:?}"),
                    None => Answer::Pending,
                }
            }
            Self::Tiled {
                tile,
                per_row,
                complete,
            } => {
                let Tile::DataFunction {
                    domain,
                    codomain,
                    row_starts,
                    ..
                } = tile
                else {
                    unreachable!()
                };
                let group = if *per_row { row } else { 0 };
                let found = row_starts.get(group).and_then(|_| {
                    let (start, end) = tile.row_run(group);
                    (start..end).find(|&i| domain.index_at(i) == key)
                });
                let mut from = if *per_row { path.to_vec() } else { Vec::new() };
                from.push(key);
                let settled = complete.contains_path(&from);
                match found {
                    Some(entry)
                        if entry < codomain.rows()
                            && (!layout.is_cell_layout()
                                || codomain.has_materializable_row(entry)) =>
                    {
                        Answer::Present {
                            entry,
                            read: ValueRead {
                                from,
                                rows: Predicate::exactly(path),
                                complete: settled,
                            },
                        }
                    }
                    Some(_) => Answer::Pending,
                    None if settled => Answer::Absent,
                    None => Answer::Pending,
                }
            }
        }
    }

    /// Build the union over the answered rows and identify the paths still growing. `key_at`
    /// gives each row's key, and `keys` is the extent of the collection's keys: a value no key
    /// is, such as a negative list index, answers `none` at once ([`Value::is_key_of`]).
    fn assemble(
        &self,
        keys: &Extent,
        paths: &[Vec<Value>],
        arms: &TagMap<Tiling>,
        mut key_at: impl FnMut(usize, &[Value]) -> Option<Value>,
    ) -> (Tile, Vec<bool>, Vec<bool>) {
        let some = FieldKey::Name(V_SOME);
        let none = FieldKey::Name(V_NONE);
        let layout = arms.get(&some).expect("Option has a some arm");
        let mut keep = Vec::with_capacity(paths.len());
        let mut growing = Vec::with_capacity(paths.len());
        let mut some_rows = Vec::new();
        let mut none_rows = Vec::new();
        let mut entries = Vec::new();
        let mut reads = Vec::new();
        let mut stored = Vec::new();
        let mut stored_paths = Vec::new();
        let mut open_payloads = Vec::new();
        let mut answered = 0;
        for (row, path) in paths.iter().enumerate() {
            let answer = key_at(row, path).map_or(Answer::Pending, |key| {
                if key.is_key_of(keys) {
                    self.answer(row, path, key, layout)
                } else {
                    Answer::Absent
                }
            });
            let (held, open) = match answer {
                Answer::Pending => (false, true),
                Answer::Absent => {
                    none_rows.push(answered);
                    (true, false)
                }
                Answer::Present { entry, read } => {
                    if !read.complete && !layout.is_cell_layout() {
                        open_payloads.push((row, entries.len()));
                    }
                    some_rows.push(answered);
                    entries.push(entry);
                    reads.push(read);
                    (true, false)
                }
                Answer::Stored(value) => {
                    some_rows.push(answered);
                    stored.push(value);
                    stored_paths.push(Predicate::exactly(path));
                    (true, false)
                }
            };
            answered += usize::from(held);
            keep.push(held);
            growing.push(open);
        }

        let payload = match self {
            _ if some_rows.is_empty() => layout.empty_at_no_rows(),
            Self::Tiled { tile, .. } => {
                let selected = tile.values_at(CurryLevel::new(1)).select_rows(&entries);
                let mut payload = column_value_to_tile(selected, layout);
                payload.state_derived();
                payload.map_level_predicates(&mut |depth, pred| {
                    restate_value_reads(pred, depth, &reads, Predicate::False)
                });
                payload
            }
            Self::Boxed { .. } => {
                let mut payload = stored_value_tile(stored, &layout.extent());
                let rows = Predicate::union_all(stored_paths);
                payload.map_level_predicates(&mut |depth, pred| pred.qualified_by(&rows, depth));
                payload
            }
        };
        for (row, slot) in open_payloads {
            let mut value = payload.select_rows(&[slot]);
            value.map_level_predicates(&mut |depth, pred| pred.within(&paths[row], depth));
            growing[row] = !value.is_terminal();
        }
        let union = Tile::Union(TagMap::from_arms(vec![
            (
                none,
                UnionArm {
                    tile: Tile::Scalar(ColumnValue::Units(none_rows.len())),
                    rows: none_rows,
                },
            ),
            (
                some,
                UnionArm {
                    rows: some_rows,
                    tile: payload,
                },
            ),
        ]));
        (union, keep, growing)
    }
}

impl TileProducer for CheckedLookupProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        match &self.source {
            ProducerSource::Split { collection, keys } => {
                visit("collection", &**collection);
                visit("keys", &**keys);
            }
            ProducerSource::Paired(pairs) => visit("pairs", &**pairs),
        }
    }

    /// Pull the query positions named by the projection. A shared collection is read whole.
    /// A single query is read whole and its answer is cut to the projection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let level = self.level();
        assert!(
            level != CurryLevel::OUTERMOST || !matches!(projection, Projection::Keys { .. }),
            "{} answers one key, which has no keys to project: {projection_guard:?}",
            self.name()
        );
        let input_projection = match level.enclosing() {
            Some(_) => projection.above(level).rows(),
            None => Projection::Everything,
        };
        let mut answer = self.lookup(&input_projection, level);
        answer.remove_guarded(self.obsolete_guard());
        answer.restrict_to(&projection, self.tiling());
        answer
    }

    fn restates(&self) -> Restates {
        Restates::Above(self.level())
    }

    fn obsolete_guard(&self) -> TileGuard {
        let queries = match &self.source {
            ProducerSource::Split { keys, .. } => keys,
            ProducerSource::Paired(pairs) => pairs,
        };
        released_over_keys(self, &**queries, self.level().index())
    }

    fn forward_release(&self, guard: TileGuard) {
        release_over_keys(self, guard, self.level().index());
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let (keys, shared) = match &self.source {
            ProducerSource::Split { collection, keys } => (&**keys, Some(&**collection)),
            ProducerSource::Paired(pairs) => (&**pairs, None),
        };
        let released_keys = crate::interpreter::tiling::through_shared_levels(
            obsolete_guard,
            self.level().index(),
            keys.tiling(),
        );
        if !released_keys.is_empty() {
            keys.release(released_keys);
        }
        if let Some(collection) = shared
            && keys.obsolete_guard().is_universal()
        {
            collection.release(collection.tiling().universal_guard());
        }
    }
}

impl CheckedLookupProducer {
    fn level(&self) -> CurryLevel {
        match &self.source {
            ProducerSource::Split { keys, .. } => CurryLevel::values_of(keys.tiling()),
            ProducerSource::Paired(pairs) => CurryLevel::values_of(pairs.tiling()),
        }
    }

    fn lookup(&self, projection: &Projection, level: CurryLevel) -> Tile {
        let empty = || self.tiling().empty_tile();
        if self.obsolete_guard().is_universal() {
            let mut tile = empty();
            tile.map_level_predicates(&mut |_, _| Predicate::True);
            return tile;
        }
        let Tiling::Union(arms) = self.tiling().values_at(level) else {
            unreachable!("checked lookup returns options");
        };
        // Compact each input before positional reads: a release or a filter marks rows deleted
        // rather than removing them (`Tile::remove_guarded`, `Tile::reject_keys`), and a deleted
        // row can have released cells. A dropped row needs no release of its own
        // ([`compact_answer`]): the answers state a dropped key complete where the keys did, and
        // the collection is released whole once every key is.
        let (mut input, answer, keep, growing, paths) = match &self.source {
            ProducerSource::Split { collection, keys } => {
                let mut input = keys.get(projection.guard(keys.tiling()));
                compact_answer(&mut input, || keys.withheld_guard());
                let mut coll = collection.get(collection.tiling().universal_guard());
                compact_answer(&mut coll, || collection.withheld_guard());
                let paths = match level.enclosing() {
                    None => vec![Vec::new()],
                    Some(rows) => input.paths_at(rows),
                };
                let keys = input.values_at(level);
                let (answer, keep, growing) = RowCollection::new(&coll, None).assemble(
                    &collection_keys(collection.tiling()),
                    &paths,
                    arms,
                    |row, _| keys.value_at(row),
                );
                (input, answer, keep, growing, paths)
            }
            ProducerSource::Paired(pairs) => {
                let mut input = pairs.get(projection.guard(pairs.tiling()));
                compact_answer(&mut input, || pairs.withheld_guard());
                let rows = level
                    .enclosing()
                    .expect("assembled pairs stand beneath a level of rows");
                if !reaches(&input, level) {
                    return empty();
                }
                let paths = input.paths_at(rows);
                let complete = input.completion_at(rows);
                let Tile::Record { fields, absent } = input.values_at(level) else {
                    unreachable!("checked lookup was constructed over pairs");
                };
                assert_no_absent_cells(absent);
                let collection =
                    RowCollection::new(&fields[&tuple_field(0)], Some((paths.len(), &complete)));
                let keys = &fields[&tuple_field(1)];
                let nested = keys.holds_a_level();
                let Tiling::Record(pair) = pairs.tiling().values_at(level) else {
                    unreachable!("checked lookup was constructed over pairs");
                };
                let coll_keys = collection_keys(&pair[&tuple_field(0)]);
                let (answer, keep, growing) =
                    collection.assemble(&coll_keys, &paths, arms, |row, path| {
                        if !nested {
                            return keys.value_at(row);
                        }
                        let group = (row < keys.rows())
                            .then(|| keys.group_under(row, path, complete.contains_path(path)))?;
                        materialize_complete_value(Cow::Owned(group))
                    });
                (input, answer, keep, growing, paths)
            }
        };
        if let Some(rows) = level.enclosing() {
            input.unfollow_values_at(level);
            if growing.contains(&true) {
                let withheld = paths
                    .iter()
                    .zip(growing)
                    .filter(|(_, open)| *open)
                    .map(|(path, _)| path.as_slice())
                    .collect::<Vec<_>>();
                input.withhold(rows, &keep, &withheld);
            }
            *input.values_at_mut(level) = answer;
            input
        } else {
            answer
        }
    }
}

// ---------------------------------------------------------------------------
// Lookup / LookupProducer
// ---------------------------------------------------------------------------

/// The total lookup `c(k)`: each row's key read in that row's own collection.
///
/// `apply` over a collection is this lookup. Its type keeps the key inside the collection's
/// domain, so the answer is a value rather than an option, and a row is answered as soon as
/// its key arrives in its collection: a value at a key never changes, and no row waits on a
/// decided absence the way [`CheckedLookup`] does. A row whose key has not arrived yet is
/// withheld until the collection answers it.
///
/// The rows stand at `level`, each a `(key, collection)` pair. The collection is a level
/// beneath its row, one run of keys per row, which is how a collection computed from each row
/// arrives: the collection a dependent loop's source gives at each enclosing position, say.
///
/// The value read takes the pair's place under its row, whatever it tiles as: a column, a
/// record of columns, or a collection a level beneath the key. A value holding levels of its
/// own is a group moved from beneath `(row, key)` to beneath `row`, so its predicates are
/// restated as `src/interpreter/design-operators.md`, "Restating a moved group" says.
pub struct Lookup {
    /// The input's tiling with the pair at `level` replaced by the value read.
    base: OperatorBase,
    input: Arc<dyn TileOperator>,
    level: CurryLevel,
}

impl Lookup {
    /// Read each row's key in its collection, for the `(key, collection)` rows at `level`.
    pub fn new_at(input: Arc<dyn TileOperator>, level: CurryLevel) -> Result<Self, String> {
        let Tiling::Record(fields) = input.tiling().values_at(level) else {
            return Err(format!(
                "`apply` reads a key in a collection, so its rows are `(key, collection)` \
                 pairs; got {}",
                input.tiling().values_at(level)
            ));
        };
        match fields.get(&tuple_field(0)) {
            Some(t) if t.is_scalar() => {}
            other => {
                return Err(format!(
                    "`apply`'s rows carry one key each at field 0; got {}",
                    other.map_or_else(|| "no field".to_string(), Tiling::to_string)
                ));
            }
        }
        let value = match fields.get(&tuple_field(1)) {
            Some(Tiling::DataFunction { codomain, .. }) => (**codomain).clone(),
            other => {
                return Err(format!(
                    "`apply` compiles where its function is a collection, which field 1 tiles \
                     as; got {}",
                    other.map_or_else(|| "no field".to_string(), Tiling::to_string)
                ));
            }
        };
        let tiling = with_values_at(input.tiling(), level, value);
        Ok(Self {
            base: OperatorBase::new(tiling),
            input,
            level,
        })
    }
}

impl TileOperator for Lookup {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        forwarding_subscription(LookupProducer {
            base: ProducerBase::new(LookupProducer::alloc_id(), self.tiling(), self.clone(), cx),
            input: self.input.clone().subscribe(
                self.input.tiling().universal_guard(),
                consumer,
                cx,
            ),
            level: self.level,
        })
    }
}

struct LookupProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    level: CurryLevel,
}

/// Whether `tile` holds a collection at every level above `level`, so that its rows there
/// can be read. An input that has produced nothing yet may not.
fn reaches(tile: &Tile, level: CurryLevel) -> bool {
    let mut node = tile;
    for _ in 0..level.index() {
        let Tile::DataFunction { codomain, .. } = node else {
            return false;
        };
        node = codomain;
    }
    matches!(node, Tile::Record { .. })
}

impl TileProducer for LookupProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// Each answer keeps the keys above its `(key, collection)` row.
    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    /// Read only the requested rows, each carrying its own key and collection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let rows_level = self.level.enclosing();
        // At the outermost level the input is one `(key, collection)` record, which has no keys
        // a projection could name, so it is read whole and the answer cut after.
        let input_guard = match rows_level {
            Some(_) => projection.guard(self.input.tiling()),
            None => self.input.tiling().universal_guard(),
        };
        let mut tile = self.input.get(input_guard);
        // A released row can still carry its collection after its scalar key is gone.
        // Drop deleted rows before indexing the packed key column.
        tile.compact();
        if !reaches(&tile, self.level) {
            return self.tiling().empty_tile();
        }
        // Each row's path through the levels above it. The outermost level is one row, reached
        // by the empty path.
        let paths = match rows_level {
            Some(rows) => tile.paths_at(rows),
            None => vec![Vec::new()],
        };
        // A key is complete in its row's collection where the collection calls it complete or
        // knows it absent, or a level above calls its row complete, completeness closing
        // downward: what `Tile::completion_at` would say one level further down.
        let rows_complete = match rows_level {
            Some(rows) => tile.completion_at(rows).descend(1),
            None => Predicate::False,
        };
        let (found, pending, value) = {
            let Tile::Record { fields, absent } = tile.values_at(self.level) else {
                unreachable!("checked by `reaches`")
            };
            assert_no_absent_cells(absent);
            let (Some(key_tile), Some(collection)) =
                (fields.get(&tuple_field(0)), fields.get(&tuple_field(1)))
            else {
                panic!("Lookup: rows carry a key at .0 and a collection at .1; got {fields:?}")
            };
            let keys = key_tile;
            let Tile::DataFunction {
                domain, codomain, ..
            } = collection
            else {
                panic!("Lookup: each row's collection is a level beneath it; got {collection:?}")
            };
            assert_eq!(
                collection.rows(),
                keys.len(),
                "Lookup: each row holds its own collection, one run of keys per row"
            );
            let found: Vec<Option<usize>> = (0..keys.len())
                .map(|row| {
                    let key = keys.index_at(row);
                    let (from, to) = collection.row_run(row);
                    (from..to).find(|&i| domain.index_at(i) == key)
                })
                .collect();
            // A key its collection states complete settles its row.
            let complete = rows_complete.union(&collection.level_statement());
            let pending: Vec<bool> = paths
                .iter()
                .zip(&found)
                .enumerate()
                .map(|(row, (path, at))| {
                    let mut key_path = path.clone();
                    key_path.push(keys.index_at(row));
                    at.is_none() && !complete.contains_path(&key_path)
                })
                .collect();
            let reads: Vec<ValueRead> = paths
                .iter()
                .zip(&found)
                .filter_map(|(path, at)| {
                    let mut entry = path.clone();
                    entry.push(domain.index_at((*at)?));
                    Some(ValueRead {
                        complete: complete.contains_path(&entry),
                        rows: if rows_level.is_none() {
                            Predicate::True
                        } else {
                            Predicate::exactly(path)
                        },
                        from: entry,
                    })
                })
                .collect();
            let picked: Vec<usize> = found.iter().flatten().copied().collect();
            let groups: Vec<_> = picked.into_iter().map(|row| vec![row]).collect();
            let mut value = gather_applied(codomain, &groups);
            value.map_level_predicates(&mut |depth, pred| moved_beneath_rows(pred, depth, &reads));
            (found, pending, value)
        };
        let Some(rows_level) = rows_level else {
            return match found.first().copied().flatten() {
                Some(_) => {
                    let mut value = value;
                    value.restrict_to(&projection, self.tiling());
                    value
                }
                None => self.tiling().empty_tile(),
            };
        };
        let keep: Vec<bool> = found.iter().map(Option::is_some).collect();
        if !keep.iter().all(|&held| held) {
            let withheld: Vec<&[Value]> = paths
                .iter()
                .zip(&pending)
                .filter(|(_, pending)| **pending)
                .map(|(path, _)| path.as_slice())
                .collect();
            tile.withhold(rows_level, &keep, &withheld);
        }
        tile.replace_values_at(self.level, value);
        tile.restrict_to(&projection, self.tiling());
        tile
    }

    fn obsolete_guard(&self) -> TileGuard {
        released_over_keys(self, &*self.input, self.level.index())
    }
    fn forward_release(&self, guard: TileGuard) {
        release_over_keys(self, guard, self.level.index());
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        // The answer keeps the input's keys at every level above the rows, and each row's
        // pair goes with its row. A region of a row's answer is the same region beneath every
        // key of that row's collection: its own key, whose value the answer holds, and the
        // others, which this lookup never reads.
        let level = self.level.index();
        let Tiling::Record(pair) = self.input.tiling().values_at(self.level) else {
            unreachable!("`Lookup::new_at` reads `(key, collection)` rows")
        };
        let key_kept = pair[&tuple_field(0)].empty_guard();
        let input_guard = crate::interpreter::tiling::through_standing_levels(
            obsolete_guard,
            level,
            self.input.tiling(),
            &mut |answer| {
                let beneath_every_key = answer.map_level_predicates(&mut |depth, pred| {
                    pred.with_level_inserted(level + depth, level)
                });
                TileGuard::Record(HashMap::from([
                    (tuple_field(0), key_kept.clone()),
                    (
                        tuple_field(1),
                        TileGuard::Function(FunctionGuard::Codomain(Box::new(beneath_every_key))),
                    ),
                ]))
            },
        );
        self.input.release(input_guard);
    }
}

/// `pred`, stated over the input's paths `depth` levels into the values the rows read,
/// restated over the answer's: each value taken out from beneath its entry
/// ([`Predicate::within`]) and placed beneath its row ([`Predicate::beneath`]), which the
/// outermost level, one row on the empty path, does not need. An unqualified statement names
/// its keys beneath every entry, the read ones among them, so it reads the same over the
/// answer's paths. A value whose entry is complete is complete throughout.
fn moved_beneath_rows(pred: &Predicate, depth: usize, reads: &[ValueRead]) -> Predicate {
    let arms: Vec<&Predicate> = match pred {
        Predicate::Or(arms) => arms.iter().collect(),
        one => vec![one],
    };
    let (qualified, everywhere): (Vec<&Predicate>, Vec<&Predicate>) =
        arms.into_iter().partition(|arm| arm.qualifies());
    let everywhere = everywhere.into_iter().cloned().collect::<Predicate>();
    let qualified = qualified.into_iter().cloned().collect::<Predicate>();
    restate_value_reads(&qualified, depth, reads, everywhere)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::TagMap;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{ReleaseSpy, TestTileProducer};

    fn int() -> Extent {
        Extent::Base(BaseType::Int)
    }

    fn uint() -> Extent {
        Extent::UInt
    }

    fn option_of_int() -> Extent {
        Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name(V_NONE), Extent::Base(BaseType::Unit)),
            (FieldKey::Name(V_SOME), int()),
        ]))
    }

    /// Two rows holding a group of two keys each, `[1, 9]` and `[2, 10]`, as a correlated
    /// comprehension's key binder arrives: the rows final, the groups beneath them whole.
    fn grouped_keys() -> (Tile, Tiling) {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 9, 2, 10]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        (tile, tiling)
    }

    /// The map `{1: 10, 2: 20}`, with its domain decided or not.
    fn collection(decided: bool) -> (Tile, Tiling) {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            if decided {
                Predicate::True
            } else {
                Predicate::False
            },
            BitSet::new(),
        );
        (tile, Tiling::data_function(int(), Tiling::cells(int())))
    }

    fn lookup_over(keys: (Tile, Tiling), coll: (Tile, Tiling)) -> CheckedLookupProducer {
        let tiling = answer_tiling(&keys.1, option_of_int());
        CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
            source: ProducerSource::Split {
                collection: Box::new(TestTileProducer::new(coll.0, coll.1)),
                keys: Box::new(TestTileProducer::new(keys.0, keys.1)),
            },
        }
    }

    #[test]
    fn releasing_a_bare_lookups_active_arm_retires_its_tag() {
        let some = FieldKey::Name(V_SOME);
        let none = FieldKey::Name(V_NONE);
        for (key, active, inactive) in [(1, &some, &none), (9, &none, &some)] {
            let mut lookup = lookup_over(
                (Tile::from_ints(vec![key]), Tiling::cells(int())),
                collection(true),
            );
            let all = lookup.tiling().universal_guard();
            let arm_guard = |tag: &FieldKey| {
                let mut guard = Tiling::cells(option_of_int()).empty_guard();
                let TileGuard::Union(arms) = &mut guard else {
                    unreachable!()
                };
                *arms.get_mut(tag).unwrap() = TileGuard::Scalar(Predicate::True);
                guard
            };
            let first = lookup.read_in_pipeline(all.clone());
            assert!(first.contains_guarded(&arm_guard(active)));
            assert!(
                completeness_violation(
                    "lookup",
                    &first,
                    &Tiling::cells(option_of_int()).empty_tile(),
                    &arm_guard(inactive)
                )
                .is_some(),
                "an inactive arm release still binds the active tag"
            );
            // Releasing just the active arm leaves the inactive arm unrequested.
            lookup.release(arm_guard(active));
            assert!(!lookup.obsolete_guard().is_universal());
            let next = lookup.read_in_pipeline(all);
            assert!(next.is_empty());
            assert!(!next.contains_guarded(&arm_guard(inactive)));
        }
    }

    #[test]
    fn checked_lookup_keeps_a_partial_payload_and_releases_only_delivered_keys() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let payload = Tiling::data_function(uint(), Tiling::cells(int()));
        let collection = Tiling::data_function(int(), payload.clone());
        let snapshot = |values: Vec<i64>, complete| {
            let keys = Tile::from_uints((0..values.len() as u64).collect());
            let completion = if complete {
                Predicate::True
            } else {
                Predicate::exactly(&[Value::int(1), Value::UInt(0)])
            };
            Tile::data_function(
                Tile::Scalar(ColumnValue::Ints(crate::interpreter::IntColumn::small(
                    vec![1],
                ))),
                Box::new(Tile::data_function(
                    keys,
                    Box::new(Tile::Scalar(ColumnValue::Ints(
                        crate::interpreter::IntColumn::small(values),
                    ))),
                    completion,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (collection, next) = ScriptedProducer::new(snapshot(vec![10], false), collection);
        let query_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let query = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::Ints(
                crate::interpreter::IntColumn::small(vec![1, 1]),
            ))),
            Predicate::True,
            BitSet::new(),
        );
        let Extent::Union(arms) = option_of_int() else {
            unreachable!()
        };
        let option = Extent::Union(arms.map(|tag, extent| {
            if *tag == FieldKey::Name(V_SOME) {
                payload.extent()
            } else {
                extent.clone()
            }
        }));
        let tiling = answer_tiling(&query_tiling, option);
        let mut lookup = CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
            source: ProducerSource::Split {
                collection: Box::new(collection),
                keys: Box::new(TestTileProducer::new(query, query_tiling)),
            },
        };
        let guard = tiling.universal_guard();
        let first = lookup.read_in_pipeline(guard.clone());
        assert!(!first.is_terminal());
        let some = FieldKey::Name(V_SOME);
        let arm = |tile: &Tile| {
            let Tile::Union(arms) = tile.values_at(CurryLevel::new(1)) else {
                panic!("checked lookup must emit options")
            };
            let selected = arms.get(&some).unwrap();
            assert_eq!(selected.rows(), &[0, 1]);
            let Tile::DataFunction { domain, .. } = selected.values() else {
                panic!("some must hold a function tile")
            };
            (**domain).clone()
        };
        assert_eq!(arm(&first), Tile::from_uints(vec![0, 0]));
        lookup.release(first.to_guard());

        *next.write().unwrap_or_else(PoisonError::into_inner) = snapshot(vec![10, 20], true);
        let mut second = lookup.read_in_pipeline(guard);
        second.compact();
        assert_eq!(arm(&second), Tile::from_uints(vec![1, 1]));
        assert!(second.is_terminal());
    }

    fn nested_pair_tiling() -> Tiling {
        Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Record(HashMap::from([
                    (
                        tuple_field(0),
                        Tiling::data_function(int(), Tiling::cells(int())),
                    ),
                    (tuple_field(1), Tiling::cells(int())),
                ])),
            ),
        )
    }

    /// Parents 4 and 6 both ask at position 0 for the same key in different maps.
    /// Parent 5 is empty. At (4, 1) the query asks for a missing key.
    fn nested_pairs(key: i64, complete: Predicate) -> Tile {
        let maps = Tile::grouped(
            vec![0, 1, 1],
            Tile::from_ints(vec![7, 7]),
            Box::new(Tile::from_ints(vec![10, 20])),
            Predicate::False,
            BitSet::new(),
        );
        let pairs = Tile::record(HashMap::from([
            (tuple_field(0), maps),
            (tuple_field(1), Tile::from_ints(vec![key, 9, key])),
        ]));
        let rows = Tile::grouped(
            vec![0, 2, 2],
            Tile::from_uints(vec![0, 1, 0]),
            Box::new(pairs),
            Predicate::False,
            BitSet::new(),
        );
        Tile::data_function(
            Tile::from_uints(vec![4, 5, 6]),
            Box::new(rows),
            complete,
            BitSet::new(),
        )
    }

    fn nested_lookup(input: Tile) -> (Box<dyn TileProducer>, Arc<RwLock<Tile>>) {
        let (pairs, next) = test_helpers::ScriptedOp::new(input, nested_pair_tiling());
        let op = CheckedLookup::paired(Arc::new(pairs), &option_of_int()).unwrap();
        let all = op.tiling().universal_guard();
        (
            Arc::new(op).subscribe(all, Box::new(|| {}), &mut SubscribeContext::new()),
            next,
        )
    }

    #[test]
    fn nested_paired_lookup_preserves_parents_and_settles_a_missing_key() {
        let (mut lookup, next) = nested_lookup(nested_pairs(7, Predicate::False));
        let all = lookup.tiling().universal_guard();
        let rows = CurryLevel::new(1);
        let path = |p, i| vec![Value::UInt(p), Value::UInt(i)];
        let answers = |t: &Tile| scalar_tile_to_column_value(t.deepest_values().clone());
        let first = lookup.read_in_pipeline(all.clone());
        assert_eq!(first.paths_at(rows), [path(4, 0), path(6, 0)]);
        assert_eq!(
            answers(&first),
            Tile::from_values(
                vec![some_of(Value::int(10)), some_of(Value::int(20))],
                &option_of_int()
            )
        );
        assert!(!first.completion_at(rows).contains_path(&path(4, 1)));
        assert_eq!(lookup.read_in_pipeline(all.clone()), first);

        // Only the outer level announces completion. It settles the missing
        // key beneath parent 4 without changing either answer at position 0.
        *next.write().unwrap() = nested_pairs(7, Predicate::True);
        let complete = lookup.read_in_pipeline(all);
        let levels = complete.key_levels();
        assert_eq!(*levels[0].1, Tile::from_uints(vec![4, 5, 6]));
        assert_eq!(*levels[1].0, vec![0, 2, 2]);
        assert_eq!(
            complete.paths_at(rows),
            [path(4, 0), path(4, 1), path(6, 0)]
        );
        assert_eq!(
            answers(&complete),
            Tile::from_values(
                vec![some_of(Value::int(10)), none(), some_of(Value::int(20))],
                &option_of_int()
            )
        );
        assert!(complete.is_terminal());
    }

    #[test]
    fn nested_paired_lookup_settles_absence_only_beneath_the_completed_parent() {
        let (mut lookup, _) = nested_lookup(nested_pairs(9, Predicate::point(Value::UInt(4))));
        let result = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let rows = CurryLevel::new(1);
        let path = |p, i| vec![Value::UInt(p), Value::UInt(i)];
        assert_eq!(result.paths_at(rows), [path(4, 0), path(4, 1)]);
        assert_eq!(
            scalar_tile_to_column_value(result.deepest_values().clone()),
            Tile::from_values(vec![none(), none()], &option_of_int())
        );
        let complete = result.completion_at(rows);
        assert!(complete.contains_path(&path(4, 0)));
        assert!(!complete.contains_path(&path(6, 0)));
        assert!(!result.is_terminal());
    }

    #[test]
    fn nested_paired_lookup_distinguishes_empty_from_waiting() {
        let (mut lookup, next) = nested_lookup(nested_pair_tiling().empty_tile());
        let all = lookup.tiling().universal_guard();
        let waiting = lookup.read_in_pipeline(all.clone());
        assert!(waiting.is_empty() && !waiting.is_terminal());
        next.write()
            .unwrap()
            .map_level_predicates(&mut |_, _| Predicate::True);
        let empty = lookup.read_in_pipeline(all);
        assert!(empty.is_empty() && empty.is_terminal());
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "withdrew completion")]
    fn nested_paired_lookup_rejects_retracted_completion() {
        let (mut lookup, next) = nested_lookup(nested_pairs(7, Predicate::True));
        let all = lookup.tiling().universal_guard();
        lookup.read_in_pipeline(all.clone());
        *next.write().unwrap() = nested_pairs(7, Predicate::False);
        lookup.read_in_pipeline(all);
    }

    #[test]
    fn nested_paired_lookup_releases_a_rejected_path() {
        use crate::interpreter::tile_operators::test_helpers::assert_release_replays;
        let rejected = [Value::UInt(4), Value::UInt(0)];
        let pending = [Value::UInt(4), Value::UInt(1)];
        let released = assert_release_replays(|| {
            let mut input = nested_pairs(7, Predicate::False);
            let Tile::DataFunction {
                deleted,
                domain_predicate,
                ..
            } = input.values_at_mut(CurryLevel::new(1))
            else {
                unreachable!()
            };
            deleted.insert(0);
            *domain_predicate = Predicate::exactly(&rejected);
            let tiling = nested_pair_tiling();
            let output = answer_tiling(&tiling, option_of_int());
            let (pairs, log) = ReleaseSpy::new(input, tiling);
            let lookup = CheckedLookupProducer {
                base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &output),
                source: ProducerSource::Paired(Box::new(pairs)),
            };
            (Box::new(lookup), vec![log])
        });
        assert!(released[0].iter().any(|g| g.covers_path(&rejected)));
        assert!(!released[0].iter().any(|g| g.covers_path(&pending)));
    }

    #[test]
    fn paired_lookup_waits_for_a_complete_key_and_streams_its_payload() {
        for nested in [false, true] {
            check_paired_payload(nested);
        }
    }

    fn check_paired_payload(nested: bool) {
        use crate::interpreter::FuncBinding;
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let list = Tiling::data_function(uint(), Tiling::cells(int()));
        let key_extent = list.extent();
        let list_value = |items: &[i64]| {
            Value::Function(
                items
                    .iter()
                    .enumerate()
                    .map(|(i, &item)| FuncBinding {
                        input: Value::uint_from_row(i),
                        output: Value::int(item),
                    })
                    .collect(),
            )
        };
        let path = if nested {
            vec![Value::UInt(4), Value::UInt(0)]
        } else {
            vec![Value::UInt(0)]
        };
        let rows = CurryLevel::new(path.len() - 1);
        let values = CurryLevel::new(path.len());
        let snapshot = |key: Vec<i64>, key_complete, payload: Vec<i64>, row_complete| {
            let query = Tile::data_function(
                Tile::uints_from_rows(0..key.len()),
                Box::new(Tile::from_ints(key)),
                if key_complete {
                    Predicate::True.beneath(&path, 0)
                } else {
                    Predicate::False
                },
                BitSet::new(),
            );
            let collection = Tile::data_function(
                Tile::from_values(vec![list_value(&[1]), list_value(&[1, 2])], &key_extent),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::uints_from_rows([0].into_iter().chain(0..payload.len())),
                    Box::new(Tile::from_ints([10].into_iter().chain(payload).collect())),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            );
            let pairs = Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::record(HashMap::from([
                    (tuple_field(0), collection),
                    (tuple_field(1), query),
                ]))),
                if row_complete {
                    Predicate::True
                } else {
                    Predicate::False
                },
                BitSet::new(),
            );
            if nested {
                Tile::data_function(
                    Tile::from_uints(vec![4]),
                    Box::new(pairs),
                    if row_complete {
                        Predicate::True
                    } else {
                        Predicate::False
                    },
                    BitSet::new(),
                )
            } else {
                pairs
            }
        };
        let pair_tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (
                    tuple_field(0),
                    Tiling::data_function(key_extent.clone(), list.clone()),
                ),
                (tuple_field(1), list.clone()),
            ])),
        );
        let output = Tiling::data_function(
            uint(),
            Tiling::Union(TagMap::from_arms(vec![
                (
                    FieldKey::Name(V_NONE),
                    Tiling::cells(Extent::Base(BaseType::Unit)),
                ),
                (FieldKey::Name(V_SOME), list),
            ])),
        );
        let over_parent = |t| {
            if nested {
                Tiling::data_function(uint(), t)
            } else {
                t
            }
        };
        let output = over_parent(output);
        let pair_tiling = over_parent(pair_tiling);
        let (pairs, next) =
            ScriptedProducer::new(snapshot(vec![1], false, vec![20], false), pair_tiling);
        let mut lookup = CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &output),
            source: ProducerSource::Paired(Box::new(pairs)),
        };
        let all = output.universal_guard();

        let waiting = lookup.read_in_pipeline(all.clone());
        assert!(waiting.paths_at(rows).is_empty());
        assert!(!waiting.completion_at(rows).contains_path(&path));

        let payload_values = |answer: &Tile| {
            let Tile::Union(arms) = answer.values_at(values) else {
                panic!("checked lookup must emit options");
            };
            let selected = arms.get(&FieldKey::Name(V_SOME)).unwrap();
            assert_eq!(selected.rows(), &[0]);
            let Tile::DataFunction { codomain, .. } = selected.values() else {
                panic!("some must hold a function tile");
            };
            (**codomain).clone()
        };
        *next.write().unwrap_or_else(PoisonError::into_inner) =
            snapshot(vec![1, 2], true, vec![20], false);
        let partial = lookup.read_in_pipeline(all.clone());
        assert_eq!(payload_values(&partial), Tile::from_ints(vec![20]));
        assert!(!partial.is_terminal());
        lookup.release(partial.to_guard());

        *next.write().unwrap_or_else(PoisonError::into_inner) =
            snapshot(vec![1, 2], true, vec![20, 30], true);
        let mut complete = lookup.read_in_pipeline(all);
        complete.compact();
        assert_eq!(payload_values(&complete), Tile::from_ints(vec![30]));
        assert!(complete.is_terminal());
    }

    /// A group of keys per row answers one option per key where its key sits, the grouping
    /// carried through: `9` and `10` are absent from a decided collection.
    #[test]
    fn a_group_of_keys_per_row_answers_each_key_in_place() {
        let mut lookup = lookup_over(grouped_keys(), collection(true));
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let levels = out.key_levels();
        assert_eq!(*levels[0].1, Tile::Scalar(ColumnValue::UInts(vec![0, 1])));
        assert_eq!(*levels[1].0, vec![0, 2]);
        assert_eq!(
            *levels[1].1,
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1]))
        );
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::from_values(
                vec![
                    some_of(Value::int(10)),
                    none(),
                    some_of(Value::int(20)),
                    none()
                ],
                &option_of_int()
            )
        );
    }

    /// **What the collection has decided goes out now.** `9` and `10` are neither present nor
    /// decided absent, so each group loses that key and keeps its answered one, and neither
    /// row, nor either missing key under it, is called complete. Every other path stays as
    /// complete as the keys said.
    #[test]
    fn an_undecided_key_leaves_its_group_and_the_rest_goes_out() {
        let mut lookup = lookup_over(grouped_keys(), collection(false));
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let levels = out.key_levels();
        assert_eq!(
            *levels[0].1,
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            "both rows stand"
        );
        assert_eq!(*levels[1].0, vec![0, 1], "one key each");
        assert_eq!(*levels[1].1, Tile::Scalar(ColumnValue::UInts(vec![0, 0])));
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::from_values(
                vec![some_of(Value::int(10)), some_of(Value::int(20))],
                &option_of_int()
            )
        );
        let Tile::DataFunction {
            domain_predicate: rows,
            codomain,
            ..
        } = &out
        else {
            panic!("the answer tiles as a collection: {out:?}")
        };
        let Tile::DataFunction {
            domain_predicate: keys,
            ..
        } = codomain.as_ref()
        else {
            panic!("a group per row: {out:?}")
        };
        let row = |r: u64| vec![Value::UInt(r)];
        let key = |r: u64, k: u64| vec![Value::UInt(r), Value::UInt(k)];
        assert!(!rows.contains_path(&row(0)) && !rows.contains_path(&row(1)));
        assert!(
            rows.contains_path(&row(2)),
            "a row the keys lack stays decided absent"
        );
        assert!(!keys.contains_path(&key(0, 1)) && !keys.contains_path(&key(1, 1)));
        assert!(!out.is_terminal());
    }

    /// A key stream `[1, 9, 2]` at positions `0, 1, 2` whose position 1 a filter rejected.
    fn rejected_key_stream() -> (Tile, Tiling) {
        let mut keys = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::from_ints(vec![1, 9, 2])),
            Predicate::False,
            BitSet::new(),
        );
        keys.reject_keys(&[true, false, true]);
        (
            keys,
            Tiling::data_function(Extent::UInt, Tiling::cells(int())),
        )
    }

    /// A position the keys rejected is dropped from what the lookup reads and stays stated
    /// complete, so a release of the answer reaches the keys there, and a fresh lookup releases
    /// it the same.
    #[test]
    fn a_split_lookup_releases_a_position_its_keys_reject() {
        use crate::interpreter::tile_operators::test_helpers::assert_release_replays;
        let released = assert_release_replays(|| {
            let (keys, keys_tiling) = rejected_key_stream();
            let tiling = answer_tiling(&keys_tiling, option_of_int());
            let (keys, keys_log) = ReleaseSpy::new(keys, keys_tiling);
            let (coll, coll_tiling) = collection(true);
            let (coll, coll_log) = ReleaseSpy::new(coll, coll_tiling);
            let lookup: Box<dyn TileProducer> = Box::new(CheckedLookupProducer {
                base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
                source: ProducerSource::Split {
                    collection: Box::new(coll),
                    keys: Box::new(keys),
                },
            });
            (lookup, vec![coll_log, keys_log])
        });
        assert!(
            released[1].iter().any(|g| g.covers_path(&[Value::UInt(1)])),
            "the keys' position 1 is released: {released:?}"
        );
    }

    /// The same over assembled `(collection, key)` rows: a row the pairs rejected is released
    /// through the answer's statement, read or not.
    #[test]
    fn a_paired_lookup_releases_a_row_its_pairs_reject() {
        use crate::interpreter::tile_operators::test_helpers::assert_release_replays;
        let collection_tiling = Tiling::data_function(int(), Tiling::cells(int()));
        let pairs_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::Record(HashMap::from([
                (tuple_field(0), collection_tiling),
                (tuple_field(1), Tiling::cells(int())),
            ])),
        );
        let released = assert_release_replays(|| {
            // Each row holds the map `{1: 10, 2: 20}` and a key.
            let collections = Tile::grouped(
                vec![0, 2, 4],
                Tile::from_ints(vec![1, 2, 1, 2, 1, 2]),
                Box::new(Tile::from_ints(vec![10, 20, 10, 20, 10, 20])),
                Predicate::True,
                BitSet::new(),
            );
            let mut pairs = Tile::data_function(
                Tile::from_uints(vec![0, 1, 2]),
                Box::new(Tile::record(HashMap::from([
                    (tuple_field(0), collections),
                    (tuple_field(1), Tile::from_ints(vec![1, 9, 2])),
                ]))),
                Predicate::False,
                BitSet::new(),
            );
            pairs.reject_keys(&[true, false, true]);
            let tiling = answer_tiling(
                &Tiling::data_function(Extent::UInt, Tiling::cells(int())),
                option_of_int(),
            );
            let (pairs, pairs_log) = ReleaseSpy::new(pairs, pairs_tiling.clone());
            let lookup: Box<dyn TileProducer> = Box::new(CheckedLookupProducer {
                base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
                source: ProducerSource::Paired(Box::new(pairs)),
            });
            (lookup, vec![pairs_log])
        });
        assert!(
            released[0].iter().any(|g| g.covers_path(&[Value::UInt(1)])),
            "the pairs' row 1 is released: {released:?}"
        );
    }

    /// A collection's release of a group's keys under a row still growing is a region of the
    /// keys too, and reaches them.
    #[test]
    fn a_release_beneath_a_growing_row_reaches_the_keys() {
        let (keys, keys_tiling) = grouped_keys();
        let (spy, released) = ReleaseSpy::new(keys, keys_tiling.clone());
        let (coll, coll_tiling) = collection(false);
        let tiling = answer_tiling(&keys_tiling, option_of_int());
        let mut lookup = CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
            source: ProducerSource::Split {
                collection: Box::new(TestTileProducer::new(coll, coll_tiling)),
                keys: Box::new(spy),
            },
        };
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let taken = out.to_guard();
        assert!(
            matches!(
                &taken,
                TileGuard::Function(FunctionGuard::Codomain(_)) | TileGuard::Or(_)
            ),
            "the rows are open, so what they hold is named beneath them: {taken:?}"
        );
        lookup.release(taken.clone());
        assert!(lookup.base().local_release.get().is_none());
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![taken]
        );
    }

    /// A **one-level** stream is the same rule at depth zero: an undecided key's row is left
    /// out, and only that row is uncalled.
    #[test]
    fn an_undecided_key_in_a_flat_stream_leaves_only_its_row_open() {
        let keys = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 9]))),
            Predicate::True,
            BitSet::new(),
        );
        let keys_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let mut lookup = lookup_over((keys, keys_tiling), collection(false));
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &out
        else {
            panic!("the answer tiles as a collection: {out:?}")
        };
        assert_eq!(*domain, Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))));
        assert!(domain_predicate.contains(&Value::UInt(0)));
        assert!(!domain_predicate.contains(&Value::UInt(1)));
    }

    /// **Absence is decided where the collection states its domain complete.** The map
    /// `{1: 10, 2: 20, 7: 70}` states the keys at or below `5` complete. `3` is absent there
    /// and answers `none`. `9` lies beyond the statement and is withheld, while `7`, present
    /// beyond it, answers.
    #[test]
    fn absence_is_decided_under_a_prefix_completeness_statement() {
        let collection = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 7])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 70]))),
            Predicate::at_or_below(Value::int(5)),
            BitSet::new(),
        );
        let keys = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3, 9, 7]))),
            Predicate::True,
            BitSet::new(),
        );
        let mut lookup = lookup_over(
            (keys, Tiling::data_function(uint(), Tiling::cells(int()))),
            (
                collection,
                Tiling::data_function(int(), Tiling::cells(int())),
            ),
        );
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &out
        else {
            panic!("the answer tiles as a collection: {out:?}")
        };
        assert_eq!(**domain, Tile::Scalar(ColumnValue::UInts(vec![0, 1, 3])));
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::from_values(
                vec![some_of(Value::int(20)), none(), some_of(Value::int(70))],
                &option_of_int()
            )
        );
        assert!(domain_predicate.contains(&Value::UInt(1)));
        assert!(!domain_predicate.contains(&Value::UInt(2)));
        assert!(!out.is_terminal());
    }

    /// Two rows, each a key and its own collection: row 0 reads `2` in `{1: 10, 2: 20}` and
    /// row 1 reads `second_key` in `{1: 30}`. Without `complete`, row 1's `2` may still arrive;
    /// with it, row 1's collection settles that it holds no `2`.
    fn keyed_rows(second_key: i64, complete: bool) -> LookupProducer {
        let record = Tile::Record {
            fields: HashMap::from([
                (
                    tuple_field(0),
                    Tile::Scalar(ColumnValue::ints(vec![2, second_key])),
                ),
                (
                    tuple_field(1),
                    Tile::grouped(
                        vec![0, 2],
                        Tile::Scalar(ColumnValue::ints(vec![1, 2, 1])),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
                        if complete {
                            Predicate::True
                        } else {
                            Predicate::False
                        },
                        BitSet::new(),
                    ),
                ),
            ]),
            absent: HashMap::new(),
        };
        // Completion applies to both the rows and the collections they hold.
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(record),
            if complete {
                Predicate::True
            } else {
                Predicate::False
            },
            BitSet::new(),
        );
        let tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (
                    tuple_field(1),
                    Tiling::data_function(int(), Tiling::cells(int())),
                ),
            ])),
        );
        let out = Tiling::data_function(uint(), Tiling::cells(int()));
        LookupProducer {
            base: ProducerBase::unowned(LookupProducer::alloc_id(), &out),
            input: Box::new(TestTileProducer::new(tile, tiling)),
            level: CurryLevel::new(1),
        }
    }

    #[test]
    fn lookup_skips_a_deleted_pair_whose_key_cell_was_released() {
        let mut lookup = keyed_rows(1, true);
        let ty = lookup.input.tiling().clone();
        let mut input = lookup.input.get(ty.universal_guard());
        let row = Predicate::point(Value::UInt(0));
        let key_field = Projection::within(
            CurryLevel::OUTERMOST,
            row.clone(),
            Projection::of_field(&tuple_field(0), Projection::Everything),
        );
        input.remove_guarded(key_field.guard(&ty));
        input.remove_guarded(Projection::admitting(row).guard(&ty));
        lookup.input = Box::new(TestTileProducer::new(input, ty));
        let answer = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        assert_eq!(test_helpers::int_entries(&answer), [(1, 30)]);
        assert!(answer.level_statement().contains(&Value::UInt(0)));
    }

    #[test]
    fn a_lookup_morsel_reads_only_its_rows_and_keeps_the_next_row() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, keys_between};

        let mut lookup = keyed_rows(1, false);
        let tiling = lookup.input.tiling().clone();
        let tile = lookup.input.get(tiling.universal_guard());
        let (input, pulled, _) = ProjectionSpy::new(tile, tiling);
        lookup.input = Box::new(input);

        for (position, value) in [(0, 20), (1, 30)] {
            let guard = keys_between(position, position);
            let out = lookup.read_in_pipeline(guard.clone());
            assert_eq!(
                *out.key_levels()[0].1,
                Tile::Scalar(ColumnValue::UInts(vec![position]))
            );
            assert_eq!(
                scalar_tile_to_column_value(out.deepest_values().clone()),
                Tile::Scalar(ColumnValue::ints(vec![value])),
            );
            lookup.release(guard);
        }
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(0, 0), keys_between(1, 1)]
        );
    }

    /// Each row's key is read in that row's own collection, not in one every row shares.
    #[test]
    fn each_row_reads_its_key_in_its_own_collection() {
        let mut lookup = keyed_rows(1, false);
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        assert_eq!(
            *out.key_levels()[0].1,
            Tile::Scalar(ColumnValue::UInts(vec![0, 1]))
        );
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::Scalar(ColumnValue::ints(vec![20, 30]))
        );
    }

    /// A row whose key has not arrived in its collection is withheld and not called complete,
    /// while the row whose key has arrived goes out.
    #[test]
    fn a_row_whose_key_has_not_arrived_is_withheld() {
        let mut lookup = keyed_rows(2, false);
        let out = lookup.read_in_pipeline(lookup.tiling().universal_guard());
        assert_eq!(
            *out.key_levels()[0].1,
            Tile::Scalar(ColumnValue::UInts(vec![0]))
        );
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::Scalar(ColumnValue::ints(vec![20]))
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &out
        else {
            panic!("the answer tiles as a collection: {out:?}")
        };
        assert!(!domain_predicate.contains_path(&[Value::UInt(1)]));
    }

    #[test]
    fn a_key_absent_from_a_complete_row_leaves_no_unfinished_output() {
        let lookup = keyed_rows(2, true);
        let output = lookup.get(lookup.tiling().universal_guard());
        assert_eq!(
            *output.key_levels()[0].1,
            Tile::Scalar(ColumnValue::UInts(vec![0]))
        );
        assert_eq!(
            scalar_tile_to_column_value(output.deepest_values().clone()),
            Tile::Scalar(ColumnValue::ints(vec![20]))
        );
        assert!(output.is_terminal());
    }

    /// An outermost lookup reads its one `(key, collection)` record whole and cuts the value
    /// at the key to the projection: `{1: [10, 20], 2: [30]}` read at `1`, pulled at key `0`.
    #[test]
    fn an_outermost_collection_valued_read_is_cut_to_the_projection() {
        let collection = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let tile = Tile::Record {
            fields: HashMap::from([
                (tuple_field(0), Tile::Scalar(ColumnValue::ints(vec![1]))),
                (tuple_field(1), collection),
            ]),
            absent: HashMap::new(),
        };
        let value = Tiling::data_function(uint(), Tiling::cells(int()));
        let tiling = Tiling::Record(HashMap::from([
            (tuple_field(0), Tiling::cells(int())),
            (tuple_field(1), Tiling::data_function(int(), value.clone())),
        ]));
        let (spy, _) = ReleaseSpy::new(tile, tiling);
        let lookup = LookupProducer {
            base: ProducerBase::unowned(LookupProducer::alloc_id(), &value),
            input: Box::new(spy),
            level: CurryLevel::OUTERMOST,
        };
        let out = lookup.get(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(0)),
        )));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &out
        else {
            panic!("the answer is the collection at the key: {out:?}")
        };
        assert_eq!(**domain, Tile::Scalar(ColumnValue::UInts(vec![0])));
        assert_eq!(**codomain, Tile::Scalar(ColumnValue::ints(vec![10])));
    }

    /// Three rows, each reading a key in its own collection whose values are `(key, group)`
    /// records, the group a collection beneath each entry. Row 0 reads `2` in
    /// `{1: (1, [5]), 2: (2, [6, 7])}`, rows 1 and 2 read `1` in `{1: (1, [8])}` and
    /// `{1: (1, [9])}`.
    ///
    /// Each read group is complete a different way: row 0's because the group's own level
    /// calls it complete, row 1's because its collection calls the entry complete, and row 2's
    /// not at all. The rows themselves are still growing.
    fn rows_reading_groups() -> (LookupProducer, Arc<RwLock<Vec<TileGuard>>>) {
        let groups = Tile::grouped(
            vec![0, 1, 3, 4],
            Tile::Scalar(ColumnValue::UInts(vec![0, 0, 1, 0, 0])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![5, 6, 7, 8, 9]))),
            Predicate::True.beneath(&[Value::UInt(0), Value::int(2)], 0),
            BitSet::new(),
        );
        let entries = Tile::Record {
            fields: HashMap::from([
                (
                    tuple_field(0),
                    Tile::Scalar(ColumnValue::ints(vec![1, 2, 1, 1])),
                ),
                (tuple_field(1), groups),
            ]),
            absent: HashMap::new(),
        };
        let record = Tile::Record {
            fields: HashMap::from([
                (
                    tuple_field(0),
                    Tile::Scalar(ColumnValue::ints(vec![2, 1, 1])),
                ),
                (
                    tuple_field(1),
                    Tile::grouped(
                        vec![0, 2, 3],
                        Tile::Scalar(ColumnValue::ints(vec![1, 2, 1, 1])),
                        Box::new(entries),
                        Predicate::exactly(&[Value::UInt(1), Value::int(1)]),
                        BitSet::new(),
                    ),
                ),
            ]),
            absent: HashMap::new(),
        };
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(record),
            Predicate::False,
            BitSet::new(),
        );
        let entry = Tiling::Record(HashMap::from([
            (tuple_field(0), Tiling::cells(int())),
            (
                tuple_field(1),
                Tiling::data_function(uint(), Tiling::cells(int())),
            ),
        ]));
        let tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (tuple_field(1), Tiling::data_function(int(), entry.clone())),
            ])),
        );
        let (spy, released) = ReleaseSpy::new(tile, tiling);
        let out = Tiling::data_function(uint(), entry);
        let lookup = LookupProducer {
            base: ProducerBase::unowned(LookupProducer::alloc_id(), &out),
            input: Box::new(spy),
            level: CurryLevel::new(1),
        };
        (lookup, released)
    }

    /// A value that is a record holding a collection is read whole: each row gets its entry's
    /// record, and the group in it moves from beneath the entry to beneath the row, complete
    /// exactly where the input called it complete.
    #[test]
    fn a_value_holding_a_collection_moves_beneath_its_row() {
        let (lookup, _) = rows_reading_groups();
        let out = lookup.get(lookup.tiling().universal_guard());
        let Tile::DataFunction {
            domain, codomain, ..
        } = &out
        else {
            panic!("the answer tiles as a collection: {out:?}")
        };
        assert_eq!(**domain, Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])));
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            panic!("each row holds its entry's record: {codomain:?}")
        };
        assert_eq!(
            fields[&tuple_field(0)],
            Tile::Scalar(ColumnValue::ints(vec![2, 1, 1]))
        );
        let group = &fields[&tuple_field(1)];
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            ..
        } = group
        else {
            panic!("each row's group is a level beneath it: {group:?}")
        };
        assert_eq!(*row_starts, vec![0, 2, 3]);
        assert_eq!(**domain, Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 0])));
        assert_eq!(
            **codomain,
            Tile::Scalar(ColumnValue::ints(vec![6, 7, 8, 9]))
        );
        let at = |row: u64, key: u64| {
            domain_predicate.contains_path(&[Value::UInt(row), Value::UInt(key)])
        };
        assert!(
            at(0, 0) && at(0, 1),
            "row 0's group is complete: {domain_predicate:?}"
        );
        assert!(at(1, 0), "row 1's entry is complete: {domain_predicate:?}");
        assert!(
            !at(2, 0),
            "nothing calls row 2's group complete: {domain_predicate:?}"
        );
        let rows = out.completion_at(CurryLevel::OUTERMOST);
        assert!(
            rows.contains_path(&[Value::UInt(0)]) && rows.contains_path(&[Value::UInt(1)]),
            "rows 0 and 1 hold complete groups, so the answer states them: {rows:?}"
        );
        assert!(
            !rows.contains_path(&[Value::UInt(2)]),
            "row 2's group is open: {rows:?}"
        );
    }

    /// Releasing part of a row's group releases the same part beneath every key of that row's
    /// collection, the row's key and the collection's keys staying.
    #[test]
    fn releasing_part_of_a_read_group_releases_it_beneath_the_keys() {
        let (lookup, released) = rows_reading_groups();
        lookup.get(lookup.tiling().universal_guard());
        let first_of_row_0 = Predicate::qualified(
            Predicate::exactly(&[Value::UInt(0)]),
            Predicate::point(Value::UInt(0)),
        );
        let group_part = |pred: Predicate| {
            TileGuard::Record(HashMap::from([
                (tuple_field(0), TileGuard::Scalar(Predicate::False)),
                (
                    tuple_field(1),
                    TileGuard::Function(FunctionGuard::Domain(pred)),
                ),
            ]))
        };
        lookup.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
            group_part(first_of_row_0),
        ))));
        let beneath_every_key = Predicate::qualified(
            Predicate::qualified(Predicate::exactly(&[Value::UInt(0)]), Predicate::True),
            Predicate::point(Value::UInt(0)),
        );
        let expected = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                (tuple_field(0), TileGuard::Scalar(Predicate::False)),
                (
                    tuple_field(1),
                    TileGuard::Function(FunctionGuard::Codomain(Box::new(group_part(
                        beneath_every_key,
                    )))),
                ),
            ]),
        ))));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![expected]
        );
    }
}

#[cfg(test)]
mod empty_lookup_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::TestTileProducer;

    #[test]
    fn bare_lookup_waits_for_its_input() {
        let extent = Extent::Base(crate::interpreter::BaseType::Int);
        let input_tiling = Tiling::tuple(&[
            Tiling::cells(extent.clone()),
            Tiling::data_function(extent.clone(), Tiling::cells(extent.clone())),
        ]);
        let out = Tiling::cells(extent);
        let lookup = LookupProducer {
            base: ProducerBase::unowned(LookupProducer::alloc_id(), &out),
            input: Box::new(TestTileProducer::new(
                input_tiling.empty_at_no_rows(),
                input_tiling,
            )),
            level: CurryLevel::OUTERMOST,
        };
        assert!(lookup.get(out.universal_guard()).is_empty());
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::ccl::TagMap;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, TestTileProducer, assert_conforms, indices_between,
    };

    const ROWS: u64 = 8;

    fn int() -> Extent {
        Extent::Base(BaseType::Int)
    }

    fn option_of_int() -> Extent {
        Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name(V_NONE), Extent::Base(BaseType::Unit)),
            (FieldKey::Name(V_SOME), int()),
        ]))
    }

    fn key_stream_tiling() -> Tiling {
        Tiling::data_function(Extent::uint_range(ROWS), Tiling::cells(int()))
    }

    /// `[m[k] for k in ks]` over the keys `0..ROWS`, against the decided map `{0: 100, 2: 102,
    /// 4: 104, 6: 106}`, with the pulls of the key stream and of the collection logged.
    fn lookup_over_streams() -> (CheckedLookupProducer, GuardLog, GuardLog) {
        let keys: Vec<i64> = (0..ROWS as i64).collect();
        let (key_stream, key_pulls, _) = ProjectionSpy::new(
            Tile::data_function(
                Tile::from_indices(0..ROWS),
                Box::new(Tile::Scalar(ColumnValue::ints(keys))),
                Predicate::True,
                BitSet::new(),
            ),
            key_stream_tiling(),
        );
        let collection_tiling = Tiling::data_function(int(), Tiling::cells(int()));
        let (collection, collection_pulls, _) = ProjectionSpy::new(
            Tile::data_function(
                Tile::Scalar(ColumnValue::ints(vec![0, 2, 4, 6])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 102, 104, 106]))),
                Predicate::True,
                BitSet::new(),
            ),
            collection_tiling,
        );
        let tiling = answer_tiling(&key_stream_tiling(), option_of_int());
        let lookup = CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
            source: ProducerSource::Split {
                collection: Box::new(collection),
                keys: Box::new(key_stream),
            },
        };
        (lookup, key_pulls, collection_pulls)
    }

    fn answers(tile: &Tile) -> Vec<(u64, Value)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a stream of answers, got {tile:?}")
        };
        let values = scalar_tile_to_column_value((**codomain).clone());
        (0..domain.len())
            .map(|i| (domain.index_at(i).as_position(), values.index_at(i)))
            .collect()
    }

    /// A morsel of the key stream answers the morsel's keys against the whole collection:
    /// the keys leg is pulled at the morsel, the collection is not narrowed, and the rows
    /// outside the morsel are not answered.
    #[test]
    fn a_morsel_of_keys_is_answered_against_the_whole_collection() {
        let (mut lookup, key_pulls, collection_pulls) = lookup_over_streams();
        let morsel = lookup.read_in_pipeline(indices_between(2, 5));
        assert_eq!(
            answers(&morsel),
            vec![
                (2, some_of(Value::int(102))),
                (3, none()),
                (4, some_of(Value::int(104))),
                (5, none()),
            ]
        );
        assert_eq!(
            *key_pulls.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(2, 5)]
        );
        let universal = Tiling::data_function(int(), Tiling::cells(int())).universal_guard();
        assert_eq!(
            *collection_pulls
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            vec![universal]
        );
    }

    /// Consecutive morsels, with the first released before the second is taken, as a worker
    /// that owns the morsel does.
    #[test]
    fn consecutive_morsels_are_answered_in_turn() {
        let (mut lookup, key_pulls, _) = lookup_over_streams();
        lookup.read_in_pipeline(indices_between(0, 3));
        lookup.release(indices_between(0, 3));
        let next = lookup.read_in_pipeline(indices_between(4, 7));
        assert_eq!(
            answers(&next),
            vec![
                (4, some_of(Value::int(104))),
                (5, none()),
                (6, some_of(Value::int(106))),
                (7, none()),
            ]
        );
        assert_eq!(
            key_pulls.read().unwrap_or_else(PoisonError::into_inner)[1],
            indices_between(4, 7)
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [
            indices_between(0, 3),
            indices_between(2, 5),
            indices_between(5, 5),
        ] {
            assert_conforms(|| Box::new(lookup_over_streams().0), guard);
        }
    }

    #[test]
    fn asking_for_nothing_reads_nothing() {
        let (mut lookup, key_pulls, collection_pulls) = lookup_over_streams();
        let tile = lookup.read_in_pipeline(lookup.tiling().empty_guard());
        assert!(answers(&tile).is_empty());
        assert!(
            key_pulls
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && collection_pulls
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }

    /// One key answers one value, which has no keys to project.
    #[test]
    #[should_panic(expected = "answers one key")]
    fn a_single_key_rejects_a_key_projection() {
        let tiling = answer_tiling(&Tiling::cells(int()), option_of_int());
        let mut lookup = CheckedLookupProducer {
            base: ProducerBase::unowned(CheckedLookupProducer::alloc_id(), &tiling),
            source: ProducerSource::Split {
                collection: Box::new(TestTileProducer::new(
                    Tile::data_function(
                        Tile::Scalar(ColumnValue::ints(vec![1])),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![10]))),
                        Predicate::True,
                        BitSet::new(),
                    ),
                    Tiling::data_function(int(), Tiling::cells(int())),
                )),
                keys: Box::new(TestTileProducer::new(
                    Tile::Scalar(ColumnValue::ints(vec![1])),
                    Tiling::cells(int()),
                )),
            },
        };
        lookup.read_in_pipeline(indices_between(0, 1));
    }
}
