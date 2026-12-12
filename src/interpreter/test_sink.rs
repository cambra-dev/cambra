//! [`TestSink`]: a sink that keeps what a program wrote to it, readable as a [`Value`].
//!
//! It reads a tile of any shape and reports one it cannot read as a [`SinkReadError`].

use std::sync::Mutex;

use crate::interpreter::{
    DataSink, Tile, Value,
    tile_read::{SinkReadError, tile_rows},
    validate_tile,
};

/// A [`DataSink`] that accumulates what is written to it.
///
/// [`crate::interpreter::sinks::SinkConsumer`] releases each tile after handing it over, so
/// successive tiles carry disjoint parts of one value and this accumulates them with
/// [`Tile::merge`], the tiling's own combining operation. `merge` validates its result only
/// in a debug build, so [`Self::value`] validates the accumulated tile before reading it.
/// The tiles arrive in the order their packages land, which with more than one worker is not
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
    accumulated: Mutex<Option<Tile>>,
}

impl TestSink {
    /// Rows received so far, including values from an unfinished stream.
    #[cfg(test)]
    pub(crate) fn written_so_far(&self) -> Result<Value, SinkReadError> {
        let guard = self.accumulated.lock().unwrap();
        let tile = guard.as_ref().ok_or(SinkReadError::NothingWritten)?;
        if !validate_tile(tile) {
            return Err(SinkReadError::Malformed(format!("{tile:?}")));
        }
        Ok(tile_rows(tile, 1)?.remove(0).in_key_order())
    }

    /// What the program wrote, once it is complete.
    pub fn value(&self) -> Result<Value, SinkReadError> {
        let guard = self.accumulated.lock().unwrap();
        let tile = guard.as_ref().ok_or(SinkReadError::NothingWritten)?;
        if !tile.is_terminal() {
            return Err(SinkReadError::Incomplete);
        }
        if !validate_tile(tile) {
            return Err(SinkReadError::Malformed(format!("{tile:?}")));
        }
        Ok(tile_rows(tile, 1)?.remove(0).in_key_order())
    }
}

impl DataSink for TestSink {
    fn process(&self, tile: &Tile) {
        debug_assert!(
            !tile.holds_deleted_rows(),
            "a sink is handed only live rows (`sinks::live_rows`), so no level of a tile it is \
             handed marks a row deleted: {tile:?}"
        );
        let mut slot = self.accumulated.lock().unwrap();
        match slot.as_mut() {
            None => *slot = Some(tile.clone()),
            Some(acc) => acc.merge(tile.clone()),
        }
    }
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use super::*;
    use crate::interpreter::Predicate;

    fn read(tile: Tile) -> Result<Value, SinkReadError> {
        let sink = TestSink::default();
        sink.process(&tile);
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
        TestSink::default().process(&tile);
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
