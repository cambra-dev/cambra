//! [`TestSink`]: a sink that keeps what a program wrote to it, readable as a [`Value`].
//!
//! It reads a tile of any shape and reports one it cannot read as a [`SinkReadError`].

use smol_str::SmolStr;
use std::sync::Mutex;

use crate::interpreter::{DataSink, FuncBinding, Tile, Tiling, Value, validate_tile};

/// Why a sink could not state what the program wrote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SinkReadError {
    /// Nothing has been written yet.
    NothingWritten,
    /// Written, but the value is still growing: some part of it is undecided.
    ///
    /// Distinct from [`Self::NothingWritten`], and both are distinct from an empty
    /// collection, which is a complete value.
    Incomplete,
    /// An aggregation in progress or a transactional store arrived at the sink. A program
    /// writes out the value either is folded into, so this is a compiler bug.
    NotASinkTiling(String),
    /// The tile contradicts its own shape (a column shorter than its row count, a
    /// `row_starts` that runs backwards, a key delivered twice): a broken invariant upstream.
    Malformed(String),
}

impl std::fmt::Display for SinkReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NothingWritten => write!(f, "nothing was written to this sink"),
            Self::Incomplete => write!(f, "the written value is not yet complete"),
            Self::NotASinkTiling(m) => write!(f, "{m} reached a sink, which cannot happen"),
            Self::Malformed(m) => write!(f, "malformed tile: {m}"),
        }
    }
}

/// A [`DataSink`] that accumulates what is written to it.
///
/// [`crate::interpreter::sinks::SinkConsumer`] releases each tile after handing it over, so
/// successive tiles carry disjoint parts of one value and this accumulates them with
/// [`Tile::merge`], the tiling's own combining operation. `merge` validates its result only
/// in a debug build, so [`Self::value`] validates the accumulated tile before reading it.
/// The tiles arrive in the order their morsels land, which with more than one worker is not
/// key order, so the value read is in key order ([`Value::in_key_order`]).
///
/// A sink outlives a version, so a reload's replacement keeps writing to the same one and it
/// accumulates across the reload (`a_sink_accumulates_across_a_reload`).
#[derive(Default)]
pub struct TestSink {
    // shared-state-ok: the I/O boundary, not the operator graph. A sink is a
    // terminal consumer — nothing reads this back into the graph, so no value crosses it
    // between operators — and `DataSink::process` takes `&self`, so a cell is what lets a
    // sink hold what it was handed. Same category as the HTTP sink's pending map.
    /// The accumulated tile, with the tiling of the last tile merged into it.
    accumulated: Mutex<Option<(Tile, Tiling)>>,
}

impl TestSink {
    /// Rows received so far, including values from an unfinished stream.
    #[cfg(test)]
    pub(crate) fn written_so_far(&self) -> Result<Value, SinkReadError> {
        let guard = self.accumulated.lock().unwrap();
        let (tile, _) = guard.as_ref().ok_or(SinkReadError::NothingWritten)?;
        if !validate_tile(tile) {
            return Err(SinkReadError::Malformed(format!("{tile:?}")));
        }
        Ok(tile_rows(tile, 1)?.remove(0).in_key_order())
    }

    /// What the program wrote, once it is complete.
    pub fn value(&self) -> Result<Value, SinkReadError> {
        let guard = self.accumulated.lock().unwrap();
        let (tile, tiling) = guard.as_ref().ok_or(SinkReadError::NothingWritten)?;
        if !tile.is_terminal(tiling) {
            return Err(SinkReadError::Incomplete);
        }
        if !validate_tile(tile) {
            return Err(SinkReadError::Malformed(format!("{tile:?}")));
        }
        Ok(tile_rows(tile, 1)?.remove(0).in_key_order())
    }
}

impl DataSink for TestSink {
    fn process(&self, tile: &Tile, tiling: &Tiling) {
        debug_assert!(
            !tile.holds_deleted_rows(),
            "a sink is handed only live rows (`sinks::live_rows`), so no level of a tile it is \
             handed marks a row deleted: {tile:?}"
        );
        let mut slot = self.accumulated.lock().unwrap();
        match slot.as_mut() {
            None => *slot = Some((tile.clone(), tiling.clone())),
            Some((acc, held)) => {
                acc.merge(tile.clone(), tiling);
                *held = tiling.clone();
            }
        }
    }
}

/// Read a tile as `rows` values. A tile is a value of its type vectorized over its rows: one
/// at the top level, and a collection's key count beneath one.
fn tile_rows(tile: &Tile, rows: usize) -> Result<Vec<Value>, SinkReadError> {
    match tile {
        cv @ Tile::Scalar(_) => {
            // An empty column is one that has not arrived ("not ready" in `valid_over`),
            // not one that contradicts its row count.
            if cv.is_empty() && rows > 0 {
                return Err(SinkReadError::Incomplete);
            }
            if cv.len() != rows {
                return Err(SinkReadError::Malformed(format!(
                    "scalar column holds {} entries over {rows} rows",
                    cv.len()
                )));
            }
            Ok((0..rows).map(|i| cv.index_at(i)).collect())
        }

        // One sub-tile per field at the same row count; the value of row `i` takes field
        // `f` from sub-tile `f`'s row `i`. A field with no cell at some row has not arrived
        // there, as an empty column has not.
        Tile::Record { fields, absent } => {
            if absent.values().any(|rows| !rows.is_empty()) {
                return Err(SinkReadError::Incomplete);
            }
            let mut columns: Vec<(&SmolStr, Vec<Value>)> = Vec::with_capacity(fields.len());
            for (name, sub) in fields {
                columns.push((name, tile_rows(sub, rows)?));
            }
            Ok((0..rows)
                .map(|i| {
                    Value::Record(
                        columns
                            .iter()
                            .map(|(n, vs)| ((*n).clone(), vs[i].clone()))
                            .collect(),
                    )
                })
                .collect())
        }

        // Each row carries one tag, and its value is that arm's payload at the row's slot. A
        // union with no row has not arrived.
        Tile::Union(arms) => {
            let held: usize = arms.values().map(|arm| arm.rows.len()).sum();
            if held == 0 && rows > 0 {
                return Err(SinkReadError::Incomplete);
            }
            if held != rows {
                return Err(SinkReadError::Malformed(format!(
                    "union holds {held} rows over {rows} rows"
                )));
            }
            let mut out: Vec<Option<Value>> = vec![None; rows];
            for (tag, arm) in arms.iter() {
                for (row, value) in arm.rows.iter().zip(tile_rows(&arm.tile, arm.rows.len())?) {
                    out[*row] = Some(Value::Union {
                        tag: tag.clone(),
                        inner: Box::new(value),
                    });
                }
            }
            Ok(out
                .into_iter()
                .map(|v| v.expect("a union's arms cover its rows"))
                .collect())
        }

        // A collection groups rather than pairing: row `r` owns the key run
        // `row_starts[r] .. row_starts[r + 1]`, and the values tile is one row per key.
        Tile::DataFunction {
            domain, codomain, ..
        } => {
            if tile.rows() != rows {
                return Err(SinkReadError::Malformed(format!(
                    "row_starts holds {} entries over {rows} rows",
                    tile.rows()
                )));
            }
            let value_rows = tile_rows(codomain, domain.len())?;
            Ok((0..rows)
                .map(|r| {
                    let (start, end) = tile.row_run(r);
                    let bindings = (start..end)
                        .map(|k| FuncBinding {
                            input: domain.index_at(k),
                            output: value_rows[k].clone(),
                        })
                        .collect();
                    Value::Function(bindings)
                })
                .collect())
        }

        // A program writes out the value an aggregation or a store is read into, never either
        // one itself.
        Tile::Aggregation { .. } => Err(SinkReadError::NotASinkTiling(
            "an aggregation accumulator".to_string(),
        )),
        Tile::Store { .. } => Err(SinkReadError::NotASinkTiling(
            "a transactional store".to_string(),
        )),
    }
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use super::*;
    use crate::interpreter::Predicate;

    fn read(tile: Tile) -> Result<Value, SinkReadError> {
        let sink = TestSink::default();
        sink.process(&tile, &Tiling::held_by(&tile));
        sink.value()
    }

    fn ints(v: Vec<i64>) -> Box<Tile> {
        Box::new(Tile::from_ints(v))
    }

    /// A collection of collections: row `r` of the inner level owns the key run its
    /// `row_starts` entry opens.
    #[test]
    fn a_nested_collection_reads_each_row_s_run() {
        let inner = Tile::grouped(
            vec![0, 2],
            Tile::from_uints(vec![0, 1, 0]),
            ints(vec![10, 11, 20]),
            Predicate::True,
            BitSet::new(),
        );
        let outer = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(inner),
            Predicate::True,
            BitSet::new(),
        );
        assert_eq!(
            read(outer).expect("a value").to_string(),
            "Function [ Function [ 10, 11 ], Function [ 20 ] ]"
        );
    }

    /// A tile handed to the sink without passing `sinks::live_rows` fails at the hand-off in a
    /// debug build, before any read.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "a sink is handed only live rows")]
    fn a_deleted_key_reaching_the_sink_panics() {
        let mut deleted = BitSet::new();
        deleted.insert(1);
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            ints(vec![1, 2, 3]),
            Predicate::True,
            deleted,
        );
        TestSink::default().process(&tile, &Tiling::held_by(&tile));
    }

    /// A column that has not arrived is incomplete, at the top level and beneath keys that
    /// may still gain values. Beneath settled keys an empty column is no tile at all
    /// (`valid_over_settled`).
    #[test]
    fn values_that_have_not_arrived_are_incomplete() {
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            ints(vec![]),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(read(tile), Err(SinkReadError::Incomplete));
        assert_eq!(read(*ints(vec![])), Err(SinkReadError::Incomplete));
    }

    /// An aggregation or a store reaching a sink is refused as one, at the top level and as
    /// a collection's values alike.
    #[test]
    fn a_fold_or_a_store_is_not_a_sink_tiling() {
        let aggregation = || Tile::Aggregation {
            kind: crate::ccl::AggregateKind::Sum,
            accumulator: ints(vec![6]),
            terminal: vec![true; 1],
        };
        let store = crate::interpreter::commit_operator::full_store_tiling(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            std::collections::HashMap::new(),
        )
        .empty_tile();
        assert!(matches!(
            tile_rows(&aggregation(), 1),
            Err(SinkReadError::NotASinkTiling(_))
        ));
        assert!(matches!(
            tile_rows(&store, 1),
            Err(SinkReadError::NotASinkTiling(_))
        ));
        let nested = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(aggregation()),
            Predicate::True,
            BitSet::new(),
        );
        assert!(matches!(
            tile_rows(&nested, 1),
            Err(SinkReadError::NotASinkTiling(_))
        ));
    }

    #[test]
    fn a_column_longer_than_its_rows_is_malformed() {
        // Built as the literal: the checked constructors refuse this tile.
        let tile = Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::from_uints(vec![0])),
            codomain: ints(vec![1, 2]),
            domain_predicate: Predicate::True,
            deleted: BitSet::new(),
            keys_follow_beneath: crate::interpreter::tiling::KeysFollow::Unstated,
        };
        assert!(matches!(read(tile), Err(SinkReadError::Malformed(_))));
    }
}
