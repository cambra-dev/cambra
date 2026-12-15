#[cfg(test)]
use crate::interpreter::ColumnValue;
use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
#[cfg(test)]
use std::sync::PoisonError;

use bit_set::BitSet;

use super::*;
use crate::interpreter::operator_graph::value;
use crate::{
    ccl::FieldKey,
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
/// **Membership is decided here, not read off an empty tile.** A collection is a total
/// function on its own domain, so applying it at a key outside that domain is not an
/// operation the type system offers; what `c[k]` returns is a tagged sum, and producing
/// one means deciding the predicate. An empty tile cannot stand in for that decision,
/// because it means "no rows known here" — which covers a key genuinely absent *and* a
/// producer that has not converged. Reading `` `none `` off it would make the answer a
/// function of how far the source had run rather than of the collection's value, so a
/// lookup on a live source would answer `` `none `` and later `` `some ``.
///
/// Terminality is therefore the **readiness** condition rather than the answer: until the
/// domain is decided this operator emits nothing, exactly as any operator awaiting its
/// input does.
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
    /// iteration. Field 0 carries either a nested function tile — one collection shared by
    /// every row — or a scalar column of materialized map values, one per row.
    Paired(Arc<dyn TileOperator>),
}

impl CheckedLookup {
    /// Look keys up in `collection`, with both operands as their own sources. The answer
    /// takes the keys' shape: a scalar for `m[1]`, a stream wherever the keys are one.
    pub fn split(
        collection: Arc<dyn TileOperator>,
        keys: Arc<dyn TileOperator>,
        option_extent: Extent,
    ) -> Self {
        let tiling = answer_tiling(keys.tiling(), option_extent);
        Self {
            base: OperatorBase::new(tiling),
            source: LookupSource::Split { collection, keys },
        }
    }

    /// Look each row's key up in that row's collection, over an assembled stream of
    /// `(collection, key)` pairs. The answer's domain is the stream's own.
    pub fn paired(pairs: Arc<dyn TileOperator>, option_extent: Extent) -> Result<Self, String> {
        let Tiling::DataFunction { domain, codomain } = pairs.tiling() else {
            return Err(format!(
                "`lookup?` over an assembled pair needs a stream of rows, got {}",
                pairs.tiling()
            ));
        };
        let Tiling::Record(fields) = codomain.as_ref() else {
            return Err(format!(
                "`lookup?`'s input rows must be `(collection, key)` pairs, got {codomain}"
            ));
        };
        // Field 0 is the collection. A nested function tiling is either one collection shared
        // by every row or a collection per row, one run beneath each row; the tiling does not
        // tell them apart, and the producer does, by the level's run count. A scalar is a
        // materialized map value per row. Anything else is a collection whose values are
        // themselves collections, which has no answer shape.
        let collection = fields
            .get(&tuple_field(0))
            .ok_or_else(|| "`lookup?`'s input rows have no collection field".to_string())?;
        match collection {
            Tiling::DataFunction { codomain, .. } if !codomain.holds_a_level() => {}
            Tiling::Scalar(Extent::Function { .. }) => {}
            other => {
                return Err(format!(
                    "`c[k]` over a collection whose values are themselves collections is not \
                     supported yet: the answer would carry a collection as its `some` \
                     payload, and its tiling is {other}"
                ));
            }
        }
        // Field 1 is the key. A key is one value, spread over a column per field where it is
        // a product, so the runtime pivots it to one column and searches with that.
        match fields.get(&tuple_field(1)) {
            Some(t) if is_key_tiling(t) => {}
            other => {
                return Err(format!(
                    "`lookup?`'s input rows carry one key each, so field 1 tiles as a scalar \
                     or as a record of them; got {}",
                    other.map_or_else(|| "no field".to_string(), Tiling::to_string)
                ));
            }
        }
        let tiling = Tiling::DataFunction {
            domain: domain.clone(),
            codomain: Box::new(Tiling::cells(option_extent)),
        };
        Ok(Self {
            base: OperatorBase::new(tiling),
            source: LookupSource::Paired(pairs),
        })
    }
}

/// The answer's tiling for a given key tiling: one option per key, in the keys' own shape.
///
/// A key is one value however many columns carry it, so a **product** key — a tuple or
/// record, which tiles as a record of columns — takes the scalar shape
/// ([`is_key_tiling`], which is what decides it here too).
fn answer_tiling(keys: &Tiling, option_extent: Extent) -> Tiling {
    if is_key_tiling(keys) {
        return Tiling::cells(option_extent);
    }
    match keys {
        // One key per row at one level, and a **collection of keys per row** deeper — what
        // a correlated comprehension's key binder is, one group of keys per outer row. The
        // answer keeps the shape either way: one answer per key, where its key sits.
        keys @ Tiling::DataFunction { .. } => {
            change_tiling_result(keys, |_| Tiling::cells(option_extent))
        }
        other => panic!("CheckedLookup keys must be a scalar or a stream, got {other}"),
    }
}

/// Whether `tiling` carries **one key**: a scalar column, or a record of them.
///
/// A product key is spread over a column per field, while a collection's domain holds it as
/// one `Records` column — two presentations of one value, which
/// [`scalar_tile_to_column_value`] converts between. Recursive, because a record whose
/// fields are not themselves keys is not a key, and the converter faults on one.
fn is_key_tiling(tiling: &Tiling) -> bool {
    tiling.is_scalar()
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
                // An answer exists once both have delivered (`AlignedInputs`).
                use crate::interpreter::notifications::{AlignedInputs, InputRows};
                let aligned = AlignedInputs::new(CurryLevel::OUTERMOST, 2);
                let rows = match keys.tiling().is_data_function() {
                    true => InputRows::Keys,
                    false => InputRows::Whole,
                };
                let keys = keys.clone().subscribe(
                    keys.tiling().universal_guard(),
                    aligned.consumer(0, rows, forwarding_consumer_keeping_keys(&shared)),
                    cx,
                );
                let collection = collection.clone().subscribe(
                    collection.tiling().universal_guard(),
                    aligned.consumer(
                        1,
                        InputRows::Whole,
                        forwarding_consumer_keeping_keys(&shared),
                    ),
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

/// `` `some(v) `` — the tag a present key answers with.
fn some_of(v: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(crate::ccl::V_SOME),
        inner: Box::new(v),
    }
}

/// `` `none `` — the tag a decided absence answers with.
fn none() -> Value {
    Value::Union {
        tag: FieldKey::Name(crate::ccl::V_NONE),
        inner: Box::new(Value::Unit),
    }
}

/// The answer for one key against a **materialized** map value.
///
/// A map value is a binding list, so it carries its own keys: it is complete wherever it is
/// present, and absence needs no terminality wait. This is how a mutable collection's
/// mutable variable holds its collection, at one store key.
fn answer_in_value(key: &Value, m: &Value) -> Value {
    match m {
        Value::Function(bindings) => bindings
            .iter()
            .find(|b| &b.input == key)
            .map_or_else(none, |b| some_of(b.output.clone())),
        other => panic!("CheckedLookup: collection is not a map value: {other:?}"),
    }
}

/// The answer for one key against a collection tile, or `None` while it is still deciding.
///
/// A **streamed** collection carries its keys in the domain column, so an absent key is only
/// an answer once that domain is decided. A **materialized** one is a single map value and
/// answers immediately ([`answer_in_value`]).
fn answer_for(key: &Value, coll: &Tile) -> Option<Value> {
    match coll {
        Tile::DataFunction { domain, .. } => {
            answer_in_run(key, coll, 0..domain.len(), || coll.is_terminal())
        }
        col @ Tile::Scalar(_) if !col.is_empty() => Some(answer_in_value(key, &col.index_at(0))),
        // A materialized collection that has not arrived yet.
        Tile::Scalar(_) => None,
        other => panic!("CheckedLookup: collection is not a collection: {other:?}"),
    }
}

/// `key`'s answer in the run `run` of the streamed collection `coll`: `some` of the value
/// there, `none` where the run lacks it and `decided` says the run is complete, and nothing
/// while it is still open.
fn answer_in_run(
    key: &Value,
    coll: &Tile,
    run: std::ops::Range<usize>,
    decided: impl FnOnce() -> bool,
) -> Option<Value> {
    let Tile::DataFunction {
        domain, codomain, ..
    } = coll
    else {
        unreachable!("a streamed collection is a function tile: {coll:?}")
    };
    assert!(
        !codomain.holds_a_level(),
        "a streamed collection maps keys to values, so its keys are one level"
    );
    match run.into_iter().find(|&i| &domain.index_at(i) == key) {
        Some(i) => codomain.value_at(i).map(some_of),
        None if decided() => Some(none()),
        None => None,
    }
}

/// A stream of keys answered against `coll`, one option per key where the key sits: the
/// keys' own levels, with the answer in place of each key.
///
/// **What the collection has decided goes out now.** A key it has not decided yet is withheld from
/// its group rather than holding the group back ([`Tile::remove_except_reopening`]): the groups
/// re-offset, the levels above keep their rows, and no level calls the key's path complete, since a
/// row missing a key will gain it. A consumer releases what it has taken by path
/// (`Tile::to_guard`), so a row delivered in part is released in part and the rest arrives beneath
/// it later.
fn answer_key_stream(keys: &Tile, coll: &Tile, out_extent: &Extent) -> Tile {
    let depth = keys
        .innermost_depth()
        .unwrap_or_else(|| unreachable!("a key stream is a collection: {keys:?}"));
    let key_col = keys.deepest_values();
    let answers: Vec<Option<Value>> = (0..key_col.len())
        .map(|i| key_col.value_at(i).and_then(|key| answer_for(&key, coll)))
        .collect();
    let mut out = keys.clone();
    let decided = (0..answers.len())
        .map(|i| answers[i].is_some())
        .collect::<Vec<bool>>();
    if !decided.iter().all(|&d| d) {
        let paths = keys.paths_at(CurryLevel::new(depth));
        let withheld: Vec<&[Value]> = paths
            .iter()
            .zip(&answers)
            .filter(|(_, answer)| answer.is_none())
            .map(|(path, _)| path.as_slice())
            .collect();
        out.remove_except_reopening(CurryLevel::new(depth), &decided, &withheld);
    }
    *out.deepest_values_mut() =
        Tile::from_values(answers.into_iter().flatten().collect(), out_extent);
    out
}

/// `key`'s answer in run `row` of `level`, the collection of the row at `position`, which is
/// decided once `complete` calls `[position, key]` decided ([`answer_in_run`]).
fn answer_in_row(
    position: &Value,
    key: &Value,
    level: &Tile,
    row: usize,
    complete: &Predicate,
) -> Option<Value> {
    let (start, end) = level.row_run(row);
    answer_in_run(key, level, start..end, || {
        complete.contains_path(&[position.clone(), key.clone()])
    })
}

/// How the rows of an assembled `(collection, key)` stream supply their collection.
enum RowCollection<'a> {
    /// One collection shared by every row — the collection leg was closed in the iteration,
    /// so `zip` fanned it in as a constant and it arrives as a nested function tile with one
    /// run.
    Shared(&'a Tile),
    /// One collection per row, a level beneath the rows with one run each, as a transaction's
    /// snapshot of a collection-valued variable gives. `complete` is which `[position, key]`
    /// paths are decided: the level's own statement, and every path beneath a row the stream
    /// calls complete, since completeness closes downward.
    Level { tile: &'a Tile, complete: Predicate },
    /// One materialized map value per row, as a mutable collection's mutable variable gives.
    PerRow(&'a Tile),
}

impl CheckedLookupProducer {
    /// The rows' answers, paired with the domain positions they were answered at.
    ///
    /// A key the collection has not decided yet contributes no row, so the answer is a
    /// *prefix* of the key stream and grows with it. Keeping the rows aligned means carrying
    /// each answered key's own domain position.
    fn answer_rows(
        domain: &Tile,
        keys: &Tile,
        collection: &RowCollection<'_>,
    ) -> (Vec<Value>, Vec<Value>) {
        let mut kept = Vec::with_capacity(domain.len());
        let mut answers = Vec::with_capacity(domain.len());
        for i in 0..domain.len() {
            let answer = match collection {
                RowCollection::Shared(tile) => answer_for(&keys.index_at(i), tile),
                RowCollection::Level { tile, complete } => {
                    answer_in_row(&domain.index_at(i), &keys.index_at(i), tile, i, complete)
                }
                RowCollection::PerRow(col) => {
                    Some(answer_in_value(&keys.index_at(i), &col.index_at(i)))
                }
            };
            if let Some(v) = answer {
                kept.push(domain.index_at(i));
                answers.push(v);
            }
        }
        (kept, answers)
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

    /// The answers sit at the keys' own positions, so a stream of keys, or of
    /// `(collection, key)` rows, is pulled at the projection while the collection is read whole:
    /// every key is answered against all of it. One answer for one key is a scalar and has no
    /// keys to project.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        assert!(
            matches!(self.tiling(), Tiling::DataFunction { .. })
                || projection == Projection::Everything,
            "{} answers one key, which has no keys to project: {projection_guard:?}",
            self.name()
        );

        let mut result = self.lookup(&projection);
        self.base.remove_locally_released(&mut result);
        result
    }

    fn obsolete_guard(&self) -> TileGuard {
        let positions = match &self.source {
            ProducerSource::Split { keys, .. } => keys,
            ProducerSource::Paired(pairs) => pairs,
        };
        released_over_keys(self, &**positions, self.tiling().levels())
    }

    fn forward_release(&self, guard: TileGuard) {
        release_over_keys(self, guard, self.tiling().levels());
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let levels = self.tiling().levels();
        match &self.source {
            ProducerSource::Split { collection, keys } => {
                let key_release = crate::interpreter::tiling::through_shared_levels(
                    obsolete_guard,
                    levels,
                    keys.tiling(),
                );
                keys.release(key_release);
                // All lookups share the collection. Complementary key releases can finish it.
                if keys.obsolete_guard().is_universal() {
                    collection.release(collection.tiling().universal_guard());
                }
            }
            ProducerSource::Paired(pairs) => {
                pairs.release(crate::interpreter::tiling::through_shared_levels(
                    obsolete_guard,
                    levels,
                    pairs.tiling(),
                ))
            }
        }
    }
}

impl CheckedLookupProducer {
    /// The answer to the keys `projection` names.
    fn lookup(&self, projection: &Projection) -> Tile {
        let out_extent = match self.tiling() {
            value if value.is_scalar() => value.extent(),
            // One answer per row at one level, and a collection of answers per row —
            // one per key of that row's group — deeper. Either way the answers sit where
            // the keys do.
            t @ Tiling::DataFunction { .. } => t.deepest_values().extent(),
            other => panic!("CheckedLookup tiling is a scalar or a stream, got {other}"),
        };
        // What an answer with nothing in it tiles as: an empty column where one key is
        // answered, an empty collection where a stream of them is.
        let empty = self.tiling().empty_tile();
        // Every leg is searched by position, and a release or a filter marks rows deleted rather
        // than removing them (`Tile::remove_guarded`, `Tile::mark_deleted_except`), so a tile still
        // carrying deletions answers a released or filtered-out key as present. A deleted key
        // that a release already names is dropped ([`compact_answer`]). The answers sit where
        // the keys do, so every other deleted key is taken out before the search and carried
        // into the answer marked deleted, for the consumer to release. The collection is read
        // whole and released whole once every key is, so its deleted rows are dropped.
        let key_levels = CurryLevel::new(self.tiling().levels());
        let carried;
        let mut answer = match &self.source {
            ProducerSource::Split { collection, keys } => {
                let mut key_tile = keys.get(projection.guard(keys.tiling()));
                compact_answer(&mut key_tile, || keys.withheld_guard());
                carried = key_tile.take_deleted_keys(key_levels);
                let mut coll = collection.get(collection.tiling().universal_guard());
                compact_answer(&mut coll, || collection.withheld_guard());
                coll.compact_closed();
                match key_tile {
                    // One key: the scalar form `m[k]`, the key pivoted to one column where
                    // it is a product. An empty column is a key that has not arrived, so
                    // there is nothing to answer.
                    Tile::Scalar(_) | Tile::Record { .. } | Tile::Union(_) => key_tile
                        .value_at(0)
                        .and_then(|key| answer_for(&key, &coll))
                        .map_or(empty, |value| Tile::from_values(vec![value], &out_extent)),
                    // A stream of keys, each answered against the same collection — read
                    // once, not lifted into every row. One key per row at one level, and a
                    // group of keys per row deeper, which is what a correlated
                    // comprehension's key binder is.
                    ref tile @ Tile::DataFunction { .. } => {
                        answer_key_stream(tile, &coll, &out_extent)
                    }
                    other => {
                        panic!("CheckedLookup keys tile as a scalar or a stream, got {other:?}")
                    }
                }
            }
            // An assembled stream of `(collection, key)` rows.
            ProducerSource::Paired(pairs) => {
                let mut tile = pairs.get(projection.guard(pairs.tiling()));
                compact_answer(&mut tile, || pairs.withheld_guard());
                carried = tile.take_deleted_keys(key_levels);
                // Not a shape error: a stream that has produced nothing yet answers with an
                // empty tile, and this operator does the same until its rows arrive.
                let Tile::DataFunction {
                    ref domain,
                    ref codomain,
                    ref domain_predicate,
                    ..
                } = tile
                else {
                    return empty;
                };
                // The row shape, on the other hand, `Self::paired` has already checked.
                let Tile::Record { fields, absent } = codomain.as_ref() else {
                    panic!(
                        "CheckedLookup: input rows are `(collection, key)` pairs; got {codomain:?}"
                    )
                };
                assert_no_absent_cells(absent);
                let (Some(coll_tile), Some(key_tile)) =
                    (fields.get(&tuple_field(0)), fields.get(&tuple_field(1)))
                else {
                    panic!(
                        "CheckedLookup: input rows carry a collection at .0 and one key at .1; got {codomain:?}"
                    )
                };
                let collection = match coll_tile {
                    col @ Tile::Scalar(_) => RowCollection::PerRow(col),
                    // One run per row is a collection per row: answering a key against the
                    // whole level would find it in another row's collection, and would ask
                    // for the whole level's completion where this row's is what decides.
                    Tile::DataFunction {
                        row_starts,
                        domain_predicate: level,
                        ..
                    } if row_starts.len() == domain.len() => RowCollection::Level {
                        tile: coll_tile,
                        complete: domain_predicate.descend(1).union(level),
                    },
                    shared => {
                        // A per-row level whose runs fell out of step with the rows would land
                        // here and answer each key against every row's runs at once.
                        if let Tile::DataFunction { row_starts, .. } = shared {
                            debug_assert!(
                                row_starts.len() <= 1,
                                "CheckedLookup: a nested collection is one shared collection, one \
                                 run, or one run per row; got {} runs for {} rows",
                                row_starts.len(),
                                domain.len()
                            );
                        }
                        RowCollection::Shared(shared)
                    }
                };
                let (kept, answers) = Self::answer_rows(domain, key_tile, &collection);
                self.stream_tile(kept, answers, domain, domain_predicate, &out_extent)
            }
        };
        answer.carry_deleted(self.tiling(), &carried);
        answer
    }

    /// Assemble the answered rows into this producer's own stream tiling.
    ///
    /// `domain` is the input's domain column, which `kept` is a subsequence of.
    fn stream_tile(
        &self,
        kept: Vec<Value>,
        answers: Vec<Value>,
        domain: &Tile,
        domain_predicate: &Predicate,
        out_extent: &Extent,
    ) -> Tile {
        let Tiling::DataFunction {
            domain: dom_ext, ..
        } = self.tiling()
        else {
            panic!("CheckedLookup answers a stream when its keys are one")
        };
        // A key the collection has not decided is a *missing* row, not a decided absence, so
        // the answer states the input's completeness less those rows, the rule
        // [`answer_key_stream`] applies at every level.
        let kept = Tile::from_values(kept, dom_ext);
        let domain_predicate = if kept.len() == domain.len() {
            domain_predicate.clone()
        } else {
            let missing =
                Predicate::from_column_value(domain).minus(&Predicate::from_column_value(&kept));
            domain_predicate.minus(&missing)
        };
        Tile::data_function(
            kept,
            Box::new(Tile::from_values(answers, out_extent)),
            domain_predicate,
            BitSet::new(),
        )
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
/// withheld, the rule [`answer_key_stream`] applies to an undecided key.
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
            Some(t) if is_key_tiling(t) => {}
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

impl LookupProducer {
    /// [`TileProducer::get_impl`] over the input's live rows. The deleted rows of the input
    /// that no release names yet are pushed to `carried`, for `get_impl` to carry into the
    /// answer marked (`src/interpreter/design-operators.md`,
    /// "A deleted row is stated complete, withheld, or carried").
    fn get_live(&self, projection_guard: TileGuard, carried: &mut Vec<Vec<Value>>) -> Tile {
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
        // Drop deleted rows before indexing the packed key column: a row a release names is
        // dropped, and every other one is carried around the lookup.
        compact_answer(&mut tile, || self.input.withheld_guard());
        *carried = tile.take_deleted_keys(self.level);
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
            tile.remove_except_reopening(rows_level, &keep, &withheld);
        }
        tile.replace_values_at(self.level, value);
        tile.restrict_to(&projection, self.tiling());
        tile
    }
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
        let mut carried = Vec::new();
        let mut answer = self.get_live(projection_guard, &mut carried);
        answer.carry_deleted(self.tiling(), &carried);
        answer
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
        Extent::Base(BaseType::UInt)
    }

    fn option_of_int() -> Extent {
        Extent::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name(crate::ccl::V_NONE),
                Extent::Base(BaseType::Unit),
            ),
            (FieldKey::Name(crate::ccl::V_SOME), int()),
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
        let some = FieldKey::Name(crate::ccl::V_SOME);
        let none = FieldKey::Name(crate::ccl::V_NONE);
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
        keys.mark_deleted_except(&[true, false, true]);
        (
            keys,
            Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(int())),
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
            Extent::Base(BaseType::UInt),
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
            pairs.mark_deleted_except(&[true, false, true]);
            let tiling = answer_tiling(
                &Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(int())),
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

    /// An outermost read of a key a filter rejected and nothing states answers nothing: the
    /// rejected entry's value is no answer.
    #[test]
    fn an_outermost_read_of_a_rejected_key_answers_nothing() {
        let collection = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            [0].into_iter().collect(),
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
        let mut out = lookup.get(value.universal_guard());
        out.compact();
        assert!(out.is_empty(), "{out:?}");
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
        GuardLog, ProjectionSpy, TestTileProducer, assert_conforms, keys_between,
    };

    const ROWS: u64 = 8;

    fn int() -> Extent {
        Extent::Base(BaseType::Int)
    }

    fn option_of_int() -> Extent {
        Extent::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name(crate::ccl::V_NONE),
                Extent::Base(BaseType::Unit),
            ),
            (FieldKey::Name(crate::ccl::V_SOME), int()),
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
                Tile::from_uints((0..ROWS).collect()),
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
            .map(|i| match domain.index_at(i) {
                Value::UInt(key) => (key, values.index_at(i)),
                other => panic!("a position key, got {other:?}"),
            })
            .collect()
    }

    /// A morsel of the key stream answers the morsel's keys against the whole collection:
    /// the keys leg is pulled at the morsel, the collection is not narrowed, and the rows
    /// outside the morsel are not answered.
    #[test]
    fn a_morsel_of_keys_is_answered_against_the_whole_collection() {
        let (mut lookup, key_pulls, collection_pulls) = lookup_over_streams();
        let morsel = lookup.read_in_pipeline(keys_between(2, 5));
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
            vec![keys_between(2, 5)]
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
        lookup.read_in_pipeline(keys_between(0, 3));
        lookup.release(keys_between(0, 3));
        let next = lookup.read_in_pipeline(keys_between(4, 7));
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
            keys_between(4, 7)
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [keys_between(0, 3), keys_between(2, 5), keys_between(5, 5)] {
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
        lookup.read_in_pipeline(keys_between(0, 1));
    }
}
