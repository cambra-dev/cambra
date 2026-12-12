//! Reading a tile as the [`Value`] it holds.
//!
//! A sink that states what a program wrote reads its tiles here: the test sink
//! (`test_sink.rs`) and an embedding host's printer (`src/embed.rs`). A tile of any shape is
//! read, and one that cannot be is reported as a [`SinkReadError`].

use smol_str::SmolStr;

use crate::interpreter::{FuncBinding, Tile, Value};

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

/// The rows `tile` holds, which may be a part of a value still arriving.
pub(crate) fn read_rows(tile: &Tile) -> Result<Value, SinkReadError> {
    Ok(tile_rows(tile, 1)?.remove(0).in_key_order())
}

/// Read a tile as `rows` values. A tile is a value of its type vectorized over its rows: one
/// at the top level, and a collection's key count beneath one.
pub(crate) fn tile_rows(tile: &Tile, rows: usize) -> Result<Vec<Value>, SinkReadError> {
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
