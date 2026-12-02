//! Cross-cluster free functions shared by the tile operator submodules.
//!
//! These are the tile-shape transformations (column ↔ tile conversions,
//! function-tile application, codomain rewriting) that several operator
//! clusters reuse.  They carry the `pub(crate)` visibility needed to reach
//! across submodule boundaries; `scalar_tile_to_column_value` is `pub`
//! because it is part of the crate-public surface re-exported from
//! `tile_operators`.

use smol_str::SmolStr;
use std::collections::HashMap;

use super::{Predicate, Tile, TilePathStep, Tiling};
use crate::interpreter::{
    ColumnValue, Extent, FuncBinding, UnionArm, UnionArmTile, Value, bindings_are_list,
    transform_hashmap_values,
};

/// A column of values as the tile [`Tiling::from_extent`] gives `extent`: each map value
/// opened into its row's group, at every depth, and a record holding one as a record of its
/// fields' tiles (`src/interpreter/design-operators.md`, "A collection inside a value stays a
/// tile"). The inverse of [`materialize_collections`].
///
/// A store holds one value per key per tick, so a collection-valued variable is read out of
/// it as a column of maps.
///
/// Keys are sorted within each row, which is the invariant
/// [`Tile::DataFunction`](crate::interpreter::Tile::DataFunction) states of its `keys`.
pub(crate) fn open_collections(cells: &ColumnValue, extent: &Extent) -> Tile {
    match extent {
        Extent::Function { domain, codomain } => {
            let mut starts = Vec::with_capacity(cells.len());
            let mut keys: Vec<Value> = Vec::new();
            let mut values: Vec<Value> = Vec::new();
            for row in 0..cells.len() {
                starts.push(keys.len());
                let cell = cells.index_at(row);
                let Value::Function(mut bindings) = cell else {
                    panic!("a collection-valued cell holds a map, got {cell:?}")
                };
                bindings.sort_by(|a, b| {
                    a.input
                        .partial_cmp(&b.input)
                        .expect("a collection's keys are one extent's values, so they compare")
                });
                for binding in bindings {
                    keys.push(binding.input);
                    values.push(binding.output);
                }
            }
            Tile::grouped(
                starts,
                ColumnValue::from_values(keys, domain),
                Box::new(open_collections(
                    &ColumnValue::from_values(values, codomain),
                    codomain,
                )),
                // The row's whole map arrives at once, so nothing more is coming under these
                // keys.
                Predicate::True,
                bit_set::BitSet::new(),
            )
        }
        Extent::Record(fields) if extent.holds_a_collection() => {
            let ColumnValue::Records(columns) = cells else {
                panic!("a record-valued column holds one column per field, got {cells:?}")
            };
            Tile::record(
                fields
                    .iter()
                    .map(|(name, field_extent)| {
                        let column = columns.get(name).unwrap_or_else(|| {
                            panic!("a record-valued column is missing field {name}")
                        });
                        (name.clone(), open_collections(column, field_extent))
                    })
                    .collect(),
            )
        }
        // Each arm's payloads open into their own tile, over the rows carrying the arm.
        Extent::Union(arm_extents) if extent.holds_a_collection() => {
            let ColumnValue::Union(arms) = cells else {
                panic!("a variant-valued column is a union column, got {cells:?}")
            };
            Tile::Union(arm_extents.map(|tag, arm_extent| match arms.get(tag) {
                Some(arm) => UnionArmTile {
                    rows: arm.rows().to_vec(),
                    tile: open_collections(arm.values(), arm_extent),
                },
                None => UnionArmTile {
                    rows: Vec::new(),
                    tile: Tiling::from_extent(arm_extent).empty_at_no_rows(),
                },
            }))
        }
        _ => Tile::Scalar(cells.clone()),
    }
}

/// One stored value per position, opened by [`open_collections`] into the shape
/// [`Tiling::from_extent`] declares.
pub(crate) fn stored_value_tile(values: Vec<Value>, value_extent: &Extent) -> Tile {
    let tile = open_collections(
        &ColumnValue::from_values(values, value_extent),
        value_extent,
    );
    debug_assert!(
        tile.check_from(&Tiling::from_extent(value_extent)),
        "a store read's values take the tiling of their extent: {tile:?} vs {value_extent}"
    );
    tile
}

/// Rows that are already tiles, run together into the column they stand in.
///
/// The tile-side counterpart of [`stored_value_tile`]: that one opens a column of
/// map values into the tile [`Tiling::from_extent`] gives, and this one takes
/// rows already in that shape. An operator that gains and releases its rows one at a time
/// — a driver's window — holds each as a one-row tile and renders its column here, so a
/// row holding a collection never becomes a map value that something has to open again.
///
/// `tiling` is what says the shape when there are no rows, which the rows cannot.
pub(crate) fn column_of_rows(rows: impl Iterator<Item = Tile>, tiling: &Tiling) -> Tile {
    rows.reduce(|mut column, row| {
        column.merge_rows(row);
        column
    })
    .unwrap_or_else(|| tiling.empty_at_no_rows())
}

/// Repeat a whole value's tile `len` times along the domain axis.
///
/// Used by [`MapResultToConstProducer`] to broadcast a constant value across all
/// domain elements: `Tile::Scalar(cv)` → `Tile::Scalar(cv.repeat(len))`;
/// a record → each field repeated; a collection, one row
/// holding its keys, → one group per element, each a copy of that row's.
pub(crate) fn repeat_tile(tile: Tile, len: usize) -> Tile {
    match tile {
        Tile::Scalar(cv) => Tile::Scalar(cv.repeat(len)),
        Tile::Record { fields: m, absent } => Tile::record({
            assert_no_absent_cells(&absent);
            m.into_iter()
                .map(|(k, t)| (k, repeat_tile(t, len)))
                .collect()
        }),
        collection @ Tile::DataFunction { .. } => {
            assert_eq!(
                collection.rows(),
                1,
                "a broadcast collection is one whole value, its one row's group"
            );
            collection.select_rows(&vec![0; len])
        }
        variant @ Tile::Union(_) => {
            assert_eq!(
                variant.rows(),
                1,
                "a broadcast variant is one whole value, at its one row"
            );
            variant.select_rows(&vec![0; len])
        }
        other => panic!("repeat_tile: unsupported tile shape {other:?}"),
    }
}

/// A column reader takes a record's fields one value per row, which a field holding no cell
/// at some rows does not give; reaching one is a reader this representation has not been
/// taught.
pub(crate) fn assert_no_absent_cells(absent: &HashMap<SmolStr, bit_set::BitSet>) {
    assert!(
        absent.is_empty(),
        "a record holding no cell of a field at some rows reached a reader taking one value \
         per row: {absent:?}"
    );
}

/// Converts a Scalar tile or Record of Scalars to its underlying [`ColumnValue`].
pub fn scalar_tile_to_column_value(tile: Tile) -> ColumnValue {
    try_scalar_tile_to_column_value(tile).expect("Not scalar")
}

/// The same conversion, answering `None` for a shape that is not a scalar or a record
/// of them.
///
/// For a caller holding a tile whose shape is **data** rather than a compiler
/// invariant — a seed drained from a producer, where a record with a collection-valued
/// field is a program the store cannot seed. Such a caller reports it; only a caller
/// whose tile shape is an invariant may take the panicking form.
pub fn try_scalar_tile_to_column_value(tile: Tile) -> Option<ColumnValue> {
    match tile {
        Tile::Scalar(cv) => Some(cv),
        Tile::Record { fields: m, absent } => {
            assert_no_absent_cells(&absent);
            let mut fields = HashMap::with_capacity(m.len());
            for (name, field) in m {
                fields.insert(name, try_scalar_tile_to_column_value(field)?);
            }
            Some(ColumnValue::Records(fields))
        }
        Tile::Union(arms) => arms
            .into_iter()
            .map(|(tag, arm)| {
                Some((
                    tag,
                    UnionArm::new(arm.rows, try_scalar_tile_to_column_value(arm.tile)?),
                ))
            })
            .collect::<Option<_>>()
            .map(ColumnValue::Union),
        _ => None,
    }
}

/// Apply a function tile over a column of input values, producing a column of outputs.
///
/// Handles three function tile representations:
/// - [`Tile::Scalar`] wrapping a [`Value::ComputableFunction`]: calls `f.apply` directly.
/// - [`Tile::Scalar`] wrapping a [`Value::Function`] (bindings table): maps each element
///   through the table.
/// - A one-level [`Tile::DataFunction`]: a point-lookup table keyed by domain value.
///
/// `output_extent` types the output column for the bindings-table case and for an empty
/// scalar; it is unused for `ComputableFunction`, which determines its own output type, and
/// for a collection, whose values carry their own.
pub(crate) fn apply_function_tile(
    function_tile: Tile,
    mut input: ColumnValue,
    input_extent: &Extent,
    output_extent: &Extent,
) -> ColumnValue {
    match function_tile {
        Tile::Scalar(func) => match func.as_single() {
            Some(Value::ComputableFunction(f)) => f.apply_at(input, input_extent),
            Some(Value::Function(bindings)) => {
                if bindings_are_list(&bindings) {
                    // Inputs are sequential u0, u1, … so input holds raw indices.
                    let table = ColumnValue::from_values(
                        bindings.into_iter().map(|b| b.output).collect(),
                        output_extent,
                    );
                    input.transform_by_list(table)
                } else {
                    let (keys, values) = bindings.into_iter().map(|b| (b.input, b.output)).unzip();
                    let keys = ColumnValue::from_values(keys, input_extent);
                    let values = ColumnValue::from_values(values, output_extent);
                    input.transform_by_map(keys, values)
                }
            }
            None => ColumnValue::from_values(Vec::new(), output_extent),
            _ => panic!("apply_function_tile: Scalar tile is not a function value"),
        },
        Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } => {
            assert_eq!(
                row_starts.len(),
                1,
                "apply_function_tile pairs one collection's keys with its values"
            );
            input.transform_by_map(domain, scalar_tile_to_column_value(*codomain))
        }
        tile => panic!("apply_function_tile: not a function tile: {tile:?}"),
    }
}
/// A tile as a column, turning each collection it holds into one map value per row, for the
/// places one value is required: a store write is one value per key. Collections and
/// aggregates must be complete; aggregates extract their terminal accumulator. The inverse of
/// [`open_collections`] on value-shaped tiles.
///
/// Distinct from [`scalar_tile_to_column_value`], which refuses a collection held as a tile:
/// boxing one is a defect wherever the tile was the point, so the two are separate functions
/// rather than one that always obliges.
pub(crate) fn materialize_collections(tile: Tile) -> ColumnValue {
    match tile {
        Tile::Scalar(cv) => cv,
        Tile::Aggregation {
            kind,
            accumulator,
            terminal,
        } => {
            assert!(
                terminal
                    .as_bools()
                    .expect("aggregation terminality is Boolean")
                    .iter()
                    .all(|v| *v),
                "a materialized aggregate is complete"
            );
            materialize_collections(kind.extract(*accumulator))
        }

        Tile::Record { fields: m, absent } => ColumnValue::Records({
            assert_no_absent_cells(&absent);
            m.into_iter()
                .map(|(name, field)| (name, materialize_collections(field)))
                .collect()
        }),
        tile @ Tile::DataFunction { .. } => {
            let runs: Vec<(usize, usize)> = tile.row_runs().collect();
            let Tile::DataFunction {
                domain,
                codomain,
                deleted,
                ..
            } = tile
            else {
                unreachable!("matched as a collection")
            };
            let inner = materialize_collections(*codomain);
            ColumnValue::Variants(
                runs.into_iter()
                    .map(|(from, to)| {
                        Value::Function(
                            (from..to)
                                .filter(|i| !deleted.contains(*i))
                                .map(|i| FuncBinding {
                                    input: domain.index_at(i),
                                    output: inner.index_at(i),
                                })
                                .collect(),
                        )
                    })
                    .collect(),
            )
        }
        Tile::Union(arms) => ColumnValue::Union(arms.map(|_, arm| {
            UnionArm::new(arm.rows.clone(), materialize_collections(arm.tile.clone()))
        })),
        other => panic!("materialize_collections: not a value-shaped tile: {other:?}"),
    }
}

/// A **one-row** tile as the one value it holds.
///
/// [`materialize_collections`] at a single row, for the places a tile's row has to be read
/// as what a store holds: a store keeps one value per key per tick, so an accumulator's
/// seed and a snapshot slot are values however the producer that supplied them was shaped.
pub(crate) fn materialized_row(tile: Tile) -> Value {
    materialize_collections(tile).index_at(0)
}

/// Inverse of [`scalar_tile_to_column_value`]: reconstructs a [`Tile`] from a
/// [`ColumnValue`] using the given [`Tiling`] to determine the output shape.
///
/// - `Tiling::Scalar` → `Tile::Scalar(cv)`
/// - `Tiling::Record` → a [`Tile::Record`] whose fields are each rebuilt recursively
///
/// Open a fully materialized value. Nested collections are complete for every supplied row;
/// a caller fetching only some source rows qualifies their completion by those fetched rows.
pub(crate) fn column_value_to_tile(mut cv: ColumnValue, tiling: &Tiling) -> Tile {
    match tiling {
        Tiling::Scalar(extent) => {
            cv.retain_scalar_tile_fields(extent);
            Tile::Scalar(cv)
        }
        Tiling::Record(fields) => {
            let ColumnValue::Records(mut cv_fields) = cv else {
                panic!(
                    "column_value_to_tile: expected Records ColumnValue for Record tiling, got {cv:?}"
                );
            };
            Tile::record(
                fields
                    .iter()
                    .map(|(k, t)| {
                        let field_cv = cv_fields
                            .remove(k)
                            .unwrap_or_else(|| panic!("column_value_to_tile: missing field {k}"));
                        (k.clone(), column_value_to_tile(field_cv, t))
                    })
                    .collect(),
            )
        }
        Tiling::Union(arm_tilings) => {
            let ColumnValue::Union(arms) = cv else {
                panic!(
                    "column_value_to_tile: expected a union column for a union tiling, got {cv:?}"
                );
            };
            Tile::Union(arm_tilings.map(|tag, tiling| match arms.get(tag) {
                Some(arm) => UnionArmTile {
                    rows: arm.rows().to_vec(),
                    tile: column_value_to_tile(arm.values().clone(), tiling),
                },
                None => UnionArmTile {
                    rows: Vec::new(),
                    tile: tiling.empty_at_no_rows(),
                },
            }))
        }
        Tiling::DataFunction { .. } => open_collections(&cv, &tiling.extent()),
        other => panic!("column_value_to_tile: unsupported tiling {other:?}"),
    }
}

/// Creates a new tiling based on the input tiling and a transformation of the deepest codomain
/// of the input (i.e. the "result" of the tiling).
pub(crate) fn change_tiling_result(
    input_tiling: &Tiling,
    transformation: impl FnOnce(&Extent) -> Tiling,
) -> Tiling {
    match input_tiling {
        Tiling::Scalar(e) => transformation(e),
        Tiling::Record(fields) => {
            transformation(&Extent::Record(transform_hashmap_values(fields, |t| {
                t.extent()
            })))
        }
        tiling @ Tiling::Union(_) => transformation(&tiling.extent()),
        Tiling::DataFunction { domain, codomain } => Tiling::DataFunction {
            domain: domain.clone(),
            codomain: Box::new(change_tiling_result(codomain, transformation)),
        },
        _ => panic!("Cannot apply Map to {input_tiling}"),
    }
}

/// Apply the given transformation to the ColumnValue that is the deepest codomain of the
/// provided nested function tile (i.e. the "result" of the tile).
pub(crate) fn process_tile_result(
    input_tiling: &Tiling,
    input_tile: Tile,
    transformation: impl FnOnce(ColumnValue) -> ColumnValue,
) -> Tile {
    match input_tile {
        Tile::Scalar(t) => column_value_to_tile(transformation(t), input_tiling),
        value @ (Tile::Record { .. } | Tile::Union(_)) => column_value_to_tile(
            transformation(scalar_tile_to_column_value(value)),
            input_tiling,
        ),
        Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            deleted,
            keys_follow_beneath,
        } => Tile::DataFunction {
            row_starts,
            domain,
            codomain: Box::new(process_tile_result(
                &input_tiling.codomain().unwrap_or_else(|| unreachable!()),
                *codomain,
                transformation,
            )),
            domain_predicate,
            deleted,
            keys_follow_beneath,
        },
        _ => panic!("Cannot apply Map to {input_tile:?}"),
    }
}
pub(crate) fn extract_predicate(pred: &Predicate, path: &[TilePathStep]) -> Predicate {
    if path.is_empty() || pred.as_bool().is_some() {
        return pred.clone();
    };

    if let Predicate::Or(arms) = pred {
        return Predicate::flatten_or(
            arms.iter()
                .map(|arm| extract_predicate(arm, path))
                .collect(),
        );
    }

    match &path[0] {
        TilePathStep::Record(f) => {
            if let Predicate::Record(fields) = pred {
                // If we see a Record predicate with our field where all other fields are false, then
                // return our field.  Correlated predicates don't give us any information about the
                // requested field in isolation, so return false.
                if fields.iter().all(|(field, p)| field == f || p.is_true()) {
                    extract_predicate(&fields[f], &path[1..])
                } else {
                    Predicate::False
                }
            } else {
                panic!("Expected record predicate, got {pred:?}");
            }
        }
        _ => todo!("We don't support correlated function preds yet"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::BaseType;

    #[test]
    fn a_scalar_tile_keeps_its_row_oriented_record_buffer() {
        let extent = Extent::Record(HashMap::from([("a".into(), Extent::Base(BaseType::Int))]));
        let rows = vec![Value::Record(HashMap::from([("a".into(), Value::Int(7))]))];
        let buffer = rows.as_ptr();
        let tile = column_value_to_tile(ColumnValue::Variants(rows), &Tiling::Scalar(extent));
        let Tile::Scalar(ColumnValue::Variants(rows)) = tile else {
            panic!("expected row-oriented records");
        };
        assert_eq!(rows.as_ptr(), buffer);
    }

    #[test]
    fn row_records_drop_surplus_fields_inside_same_width_rows() {
        let tag = crate::ccl::FieldKey::Name("r".into());
        let payload = Extent::Record([("a".into(), Extent::Base(BaseType::Int))].into());
        let tagged = Extent::Union([(tag.clone(), payload)].into_iter().collect());
        let extent = Extent::Record([("v".into(), Extent::restricted(tagged))].into());
        let row = |wide: bool| {
            let mut fields = HashMap::from([("a".into(), Value::Int(7))]);
            if wide {
                fields.insert("w".into(), Value::Int(99));
            }
            let v = Value::Union {
                tag: tag.clone(),
                inner: Box::new(Value::Record(fields)),
            };
            Value::Record([("v".into(), v)].into())
        };
        let rows = ColumnValue::Variants(vec![row(false), row(true)]);
        let tile = column_value_to_tile(rows, &Tiling::Scalar(extent));
        assert_eq!(
            tile,
            Tile::Scalar(ColumnValue::Variants(vec![row(false), row(false)]))
        );
    }

    #[test]
    fn a_function_reads_a_field_from_a_row_oriented_scalar_tile() {
        let int = Extent::Base(BaseType::Int);
        let domain = Extent::Record([("a".into(), int.clone())].into());
        let rows = [3, 1].map(|n| Value::Record([("a".into(), Value::Int(n))].into()));
        let input = column_value_to_tile(
            ColumnValue::Variants(rows.into()),
            &Tiling::Scalar(domain.clone()),
        );
        let function = Tile::Scalar(ColumnValue::single(Value::ComputableFunction(
            crate::interpreter::FunctionDef::RecordField("a".into()),
        )));
        assert_eq!(
            apply_function_tile(function, scalar_tile_to_column_value(input), &domain, &int),
            ColumnValue::Ints(vec![3, 1])
        );
    }

    fn map_value(bindings: Vec<(Value, Value)>) -> Value {
        Value::Function(
            bindings
                .into_iter()
                .map(|(input, output)| FuncBinding { input, output })
                .collect(),
        )
    }

    fn list_value(elements: &[i64]) -> Value {
        map_value(
            elements
                .iter()
                .enumerate()
                .map(|(i, e)| (Value::uint_from_row(i), Value::Int(*e)))
                .collect(),
        )
    }

    fn function(domain: Extent, codomain: Extent) -> Extent {
        Extent::Function {
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    /// Opens `cells` at `extent`, checks the tile against [`Tiling::from_extent`], and checks
    /// that [`materialize_collections`] gives the cells back.
    fn open_checked(cells: &ColumnValue, extent: &Extent) -> Tile {
        let tile = open_collections(cells, extent);
        assert!(
            tile.check_from(&Tiling::from_extent(extent)),
            "{tile:?} is not a tile of {extent}"
        );
        assert_eq!(&materialize_collections(tile.clone()), cells);
        tile
    }

    /// A collection whose values are collections opens a level per nesting:
    /// `Map(String, List(Int))` is two levels over the integers, not one level over a column
    /// of lists.
    #[test]
    fn open_collections_opens_every_level() {
        let list = function(Extent::Base(BaseType::UInt), Extent::Base(BaseType::Int));
        let extent = function(Extent::Base(BaseType::String), list);
        let cells = ColumnValue::Variants(vec![
            map_value(vec![
                (Value::String("a".into()), list_value(&[1, 2])),
                (Value::String("b".into()), list_value(&[3])),
            ]),
            map_value(vec![(Value::String("a".into()), list_value(&[4]))]),
        ]);
        let Tile::DataFunction {
            row_starts,
            codomain,
            ..
        } = open_checked(&cells, &extent)
        else {
            panic!("a collection opens to a level")
        };
        assert_eq!(row_starts, vec![0, 2]);
        let Tile::DataFunction {
            row_starts,
            codomain,
            ..
        } = *codomain
        else {
            panic!("a collection's collection values open to a level")
        };
        assert_eq!(row_starts, vec![0, 2, 3]);
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3, 4])));
    }

    /// A record holding a collection opens into a record of its fields' tiles, the collection
    /// field a level and the scalar field a column.
    #[test]
    fn open_collections_opens_a_record_field() {
        let extent = Extent::Record(HashMap::from([
            ("a".into(), Extent::Base(BaseType::Int)),
            (
                "b".into(),
                function(Extent::Base(BaseType::String), Extent::Base(BaseType::Int)),
            ),
        ]));
        let cells = ColumnValue::Records(HashMap::from([
            ("a".into(), ColumnValue::Ints(vec![5, 6])),
            (
                "b".into(),
                ColumnValue::Variants(vec![
                    map_value(vec![(Value::String("x".into()), Value::Int(1))]),
                    map_value(vec![
                        (Value::String("x".into()), Value::Int(2)),
                        (Value::String("y".into()), Value::Int(3)),
                    ]),
                ]),
            ),
        ]));
        let Tile::Record { fields, .. } = open_checked(&cells, &extent) else {
            panic!("a record holding a collection opens to a record of tiles")
        };
        assert_eq!(fields["a"], Tile::Scalar(ColumnValue::Ints(vec![5, 6])));
        assert!(fields["b"].is_data_function());
    }
}
