//! Cross-cluster free functions shared by the tile operator submodules.
//!
//! These are the tile-shape transformations (column ↔ tile conversions,
//! function-tile application, codomain rewriting) that several operator
//! clusters reuse.  They carry the `pub(crate)` visibility needed to reach
//! across submodule boundaries; `scalar_tile_to_column_value` is `pub`
//! because it is part of the crate-public surface re-exported from
//! `tile_operators`.

use crate::interpreter::RecordPredicate;
use smol_str::SmolStr;
use std::collections::HashMap;

use super::{Predicate, Tile, TilePathStep, Tiling};
use crate::ccl::TagMap;
use crate::interpreter::{
    ColumnValue, Extent, FuncBinding, UnionArm, Value, bindings_are_list, transform_hashmap_values,
};

use crate::interpreter::tiling::{CollectionRef, CollectionRow};

pub(crate) struct SelectedRows<'a> {
    view: CollectionRef<'a>,
    payload: Payload,
}

enum Payload {
    Key,
    Value,
}

impl<'a> CollectionRef<'a> {
    pub(crate) fn keys(self) -> SelectedRows<'a> {
        SelectedRows {
            view: self,
            payload: Payload::Key,
        }
    }

    pub(crate) fn entries(self) -> SelectedRows<'a> {
        SelectedRows {
            view: self,
            payload: Payload::Value,
        }
    }
}

impl SelectedRows<'_> {
    /// One group stands at every enclosing path. An absent cell leaves its group open.
    /// A delivered map settles its whole group even when the map has no entries.
    pub(crate) fn open_rows(&self, output: &Tiling, paths: &[Vec<Value>]) -> Tile {
        if self.view.row_count() == 0 {
            return output.empty_at_rows(paths.len());
        }
        assert_eq!(
            self.view.row_count(),
            paths.len(),
            "an available collection column has one cell per enclosing path"
        );
        let (starts, keys, values) = self.gather(0..self.view.row_count());
        let mut opened = Tile::grouped(
            starts,
            keys,
            Box::new(values),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        if !matches!(paths,[p] if p.is_empty()) {
            opened.qualify_under_rows(&std::cell::LazyCell::new(|| {
                Predicate::union_all(paths.iter().map(|p| Predicate::exactly(p)).collect())
            }));
        }
        opened
    }

    /// Gathers groups in the requested order. A key projection leaves the values untouched.
    pub(crate) fn gather(&self, rows: impl Iterator<Item = usize>) -> (Vec<usize>, Tile, Tile) {
        let mut starts = Vec::new();
        if let CollectionRef::Columnar {
            keys,
            values: column,
            ..
        } = &self.view
        {
            let mut indices = Vec::new();
            for row in rows {
                starts.push(indices.len());
                let CollectionRow::Columnar { entries, .. } = self.view.row(row) else {
                    unreachable!()
                };
                indices.extend(entries);
            }
            let keys = keys.select_indices(indices.iter().copied(), indices.len());
            let payload = if matches!(self.payload, Payload::Value) {
                column.select_rows(&indices)
            } else {
                keys.clone()
            };
            return (starts, keys, payload);
        }
        let CollectionRef::Cells(_, Some(Extent::Function { domain, codomain })) = &self.view
        else {
            unreachable!("a stored collection has a function extent")
        };
        let values = (matches!(self.payload, Payload::Value)).then_some(codomain.as_ref());
        let mut keys = Vec::new();
        let mut payload = Vec::new();
        for row in rows {
            starts.push(keys.len());
            match self.view.row(row) {
                CollectionRow::Snapshot(root) => {
                    if values.is_some() {
                        let mut entries: Vec<_> = root.iter().collect();
                        entries.sort_unstable_by(|a, b| {
                            a.0.partial_cmp(b.0).expect("a map's keys share one order")
                        });
                        for (k, v) in entries {
                            keys.push(k.clone());
                            payload.push(v.clone());
                        }
                    } else {
                        let start = keys.len();
                        keys.extend(root.iter().map(|(k, _)| k.clone()));
                        keys[start..].sort_unstable_by(|a, b| {
                            a.partial_cmp(b).expect("a map's keys share one order")
                        });
                    }
                }
                CollectionRow::Boxed(tile, i) => {
                    let Value::Function(mut entries) = tile.index_at(i) else {
                        panic!("a collection cell holds a map")
                    };
                    entries.sort_by(|a, b| {
                        a.input
                            .partial_cmp(&b.input)
                            .expect("a map's keys share one order")
                    });
                    for e in entries {
                        keys.push(e.input);
                        if values.is_some() {
                            payload.push(e.output);
                        }
                    }
                }
                CollectionRow::Columnar { .. } => unreachable!(),
            }
        }
        let keys = Tile::from_values(keys, domain);
        let column = match values {
            Some(extent) => open_collections(&Tile::from_values(payload, extent), extent),
            None => keys.clone(),
        };
        (starts, keys, column)
    }
}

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
pub(crate) fn open_collections(cells: &Tile, extent: &Extent) -> Tile {
    match extent {
        Extent::Function { .. } => {
            let (starts, keys, values) = cells
                .collection_with_extent(Some(extent))
                .entries()
                .gather(0..cells.len());
            Tile::grouped(
                starts,
                keys,
                Box::new(values),
                // The row's whole map arrives at once, so nothing more is coming under these
                // keys.
                Predicate::True,
                bit_set::BitSet::new(),
            )
        }
        Extent::Record(fields) if extent.holds_a_collection() => {
            let Tile::Record {
                fields: columns, ..
            } = cells
            else {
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
            let Tile::Union(arms) = cells else {
                panic!("a variant-valued column is a union column, got {cells:?}")
            };
            Tile::Union(arm_extents.map(|tag, arm_extent| match arms.get(tag) {
                Some(arm) => UnionArm {
                    rows: arm.rows().to_vec(),
                    tile: open_collections(arm.values(), arm_extent),
                },
                None => UnionArm {
                    rows: Vec::new(),
                    tile: Tiling::from_extent(arm_extent).empty_at_no_rows(),
                },
            }))
        }
        _ => cells.clone(),
    }
}

/// One stored value per position, opened by [`open_collections`] into the shape
/// [`Tiling::from_extent`] declares.
pub(crate) fn stored_value_tile(values: Vec<Value>, value_extent: &Extent) -> Tile {
    let tile = open_collections(&Tile::from_values(values, value_extent), value_extent);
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
/// Used by `MapResultToConstProducer` (in `map`) to broadcast a constant value across all
/// domain elements: `Tile::Scalar(cv)` → `Tile::Scalar(cv.repeat(len))`;
/// a record → each field repeated; a collection, one row
/// holding its keys, → one group per element, each a copy of that row's.
pub(crate) fn repeat_tile(tile: Tile, len: usize) -> Tile {
    match tile {
        cv @ Tile::Scalar(_) => cv.repeat(len),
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

/// Converts a Scalar tile or Record of Scalars to its underlying [`Tile`].
pub fn scalar_tile_to_column_value(tile: Tile) -> Tile {
    try_scalar_tile_to_column_value(tile).expect("Not scalar")
}

/// The same conversion, answering `None` for a shape that is not a scalar or a record
/// of them.
///
/// For a caller holding a tile whose shape is **data** rather than a compiler
/// invariant — a seed drained from a producer, where a record with a collection-valued
/// field is a program the store cannot seed. Such a caller reports it; only a caller
/// whose tile shape is an invariant may take the panicking form.
pub fn try_scalar_tile_to_column_value(tile: Tile) -> Option<Tile> {
    tile.is_complete_column().then_some(tile)
}

/// The values an application yields, given the function's values and, per output row, the
/// entries of the function that row's argument matched.
///
/// Applying at a key yields that key's values. Where those values are a level, the key's
/// group becomes a level of the output and several matched entries run together; where they
/// are a record over the function's own rows, the key names one row of it and there is
/// nothing to group.
pub(crate) fn gather_applied(values: &Tile, groups: &[Vec<usize>]) -> Tile {
    if values.is_data_function() {
        return values.regroup_rows(groups);
    }
    let rows: Vec<usize> = groups.iter().flatten().copied().collect();
    // Each retained output row selects exactly one source row for a non-collection payload.
    assert_eq!(
        rows.len(),
        groups.len(),
        "a function whose values are a record answers each argument with exactly one row"
    );
    values.select_rows(&rows)
}

/// A selected source value placed beneath destination rows. Completeness of its source
/// entry makes every level of the value complete; otherwise its own predicates decide.
pub(crate) struct ValueRead {
    pub from: Vec<Value>,
    pub rows: Predicate,
    pub complete: bool,
}

/// Restate predicates of gathered values through their source and destination paths.
/// `otherwise` states completion outside the selected reads, as the operator's input allows.
pub(crate) fn restate_value_reads(
    stated: &Predicate,
    depth: usize,
    reads: &[ValueRead],
    otherwise: Predicate,
) -> Predicate {
    std::iter::once(otherwise)
        .chain(reads.iter().map(|read| {
            let own = if read.complete {
                Predicate::True
            } else {
                stated.within(&read.from, depth)
            };
            own.qualified_by(&read.rows, depth)
        }))
        .collect()
}

/// Apply a function to the input rows selected by the caller, in the same order.
///
/// Handles three function tile representations:
/// - [`Tile::Scalar`] wrapping a [`Value::ComputableFunction`]: calls `f.apply` directly.
/// - [`Tile::Scalar`] wrapping a [`Value::Function`] (bindings table): maps each element
///   through the table.
/// - A one-level [`Tile::DataFunction`]: a point-lookup table keyed by domain value.
///
/// `keys` is the function's domain: a collection's keys, at which the input is looked up.
/// `argument_extent` is the input's own extent, cut to the fields
/// `keys` declares ([`Extent::declared_by`]), which a computed function reads it at.
/// `output_extent` types the output column for the bindings-table case and for an empty
/// scalar; it is unused for `ComputableFunction`, which determines its own output type, and
/// for a collection, whose values carry their own.
pub(crate) fn apply_selected_function_tile(
    function_tile: Tile,
    mut input: Tile,
    keys: &Extent,
    argument_extent: &Extent,
    output_extent: &Extent,
) -> Tile {
    match function_tile {
        func @ Tile::Scalar(_) => match func.as_single() {
            Some(Value::ComputableFunction(f)) => f.apply_selected_at(input, argument_extent),
            Some(Value::Function(bindings)) => {
                if bindings_are_list(&bindings) {
                    // The bindings' inputs are the list indices 0, 1, …, so the input holds
                    // positions in the table.
                    let table = Tile::from_values(
                        bindings.into_iter().map(|b| b.output).collect(),
                        output_extent,
                    );
                    input.transform_by_list(table)
                } else {
                    let (bound, values) = bindings.into_iter().map(|b| (b.input, b.output)).unzip();
                    let bound = Tile::from_values(bound, keys);
                    let values = Tile::from_values(values, output_extent);
                    input.transform_by_map(bound, values)
                }
            }
            None => Tile::from_values(Vec::new(), output_extent),
            _ => panic!("apply_selected_function_tile: Scalar tile is not a function value"),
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
                "apply_selected_function_tile pairs one collection's keys with its values"
            );
            input.transform_by_map(*domain, scalar_tile_to_column_value(*codomain))
        }
        tile => panic!("apply_selected_function_tile: not a function tile: {tile:?}"),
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
pub(crate) fn materialize_collections(tile: Tile) -> Tile {
    match tile {
        cv @ Tile::Scalar(_) => cv,
        Tile::Aggregation {
            kind,
            accumulator,
            terminal,
        } => {
            assert!(
                terminal.iter().all(|v| *v),
                "a materialized aggregate is complete"
            );
            materialize_collections(kind.extract(*accumulator))
        }

        Tile::Record { fields: m, absent } => Tile::record({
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
            Tile::Scalar(ColumnValue::Variants(
                runs.into_iter()
                    .map(|(from, to)| {
                        let mut bindings: Vec<FuncBinding> = (from..to)
                            .filter(|i| !deleted.contains(*i))
                            .map(|i| FuncBinding {
                                input: domain.index_at(i),
                                output: inner.index_at(i),
                            })
                            .collect();
                        // In input order, which is the collection's position order, so two
                        // tables compare by walking them (`Value`'s `PartialOrd`).
                        bindings.sort_by(crate::interpreter::types::input_order);
                        Value::Function(bindings)
                    })
                    .collect(),
            ))
        }
        Tile::Union(arms) => Tile::Union(
            arms.into_iter()
                .map(|(tag, arm)| {
                    (
                        tag,
                        UnionArm::new(arm.rows, materialize_collections(arm.tile)),
                    )
                })
                .collect(),
        ),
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
/// [`Tile`] using the given [`Tiling`] to determine the output shape.
///
/// - `Tiling::Scalar` → `Tile::Scalar(cv)`
/// - `Tiling::Record` → a [`Tile::Record`] whose fields are each rebuilt recursively
///
/// Open boxed values into the requested layout. A tiled collection keeps its runs and
/// completion predicates while its codomain is fitted to the declared layout. An opened
/// boxed collection is complete in each supplied row.
pub(crate) fn column_value_to_tile(mut cv: Tile, tiling: &Tiling) -> Tile {
    if let (Tile::Scalar(ColumnValue::Variants(rows)), Tiling::Record(_) | Tiling::Union(_)) =
        (&mut cv, tiling)
    {
        cv = Tile::from_values(std::mem::take(rows), &tiling.extent());
    }
    match tiling {
        Tiling::Scalar(extent) => {
            cv.retain_declared_fields(extent);
            cv
        }
        Tiling::Record(fields) => {
            let Tile::Record {
                fields: mut cv_fields,
                mut absent,
            } = cv
            else {
                panic!("expected a record for {tiling}, got {cv:?}");
            };
            absent.retain(|name, _| fields.contains_key(name));
            let fields = fields
                .iter()
                .map(|(name, layout)| {
                    let field = cv_fields
                        .remove(name)
                        .unwrap_or_else(|| panic!("missing field {name}"));
                    (name.clone(), column_value_to_tile(field, layout))
                })
                .collect();
            Tile::Record { fields, absent }
        }
        Tiling::Union(arm_tilings) => {
            let Tile::Union(arms) = cv else {
                panic!(
                    "column_value_to_tile: expected a union column for a union tiling, got {cv:?}"
                );
            };
            let mut arms: TagMap<_> = arms
                .into_iter()
                .map(|(tag, arm)| {
                    let layout = arm_tilings
                        .get(&tag)
                        .unwrap_or_else(|| panic!("union arm {tag:?} is not in tiling {tiling}"));
                    let tile = column_value_to_tile(arm.tile, layout);
                    (tag, UnionArm::new(arm.rows, tile))
                })
                .collect();
            for (tag, layout) in arm_tilings.iter() {
                arms.get_or_insert_with(tag.clone(), || {
                    UnionArm::new(Vec::new(), layout.empty_at_no_rows())
                });
            }
            Tile::Union(arms)
        }
        Tiling::DataFunction {
            codomain: layout, ..
        } => match cv {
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
                codomain: Box::new(column_value_to_tile(*codomain, layout)),
                domain_predicate,
                deleted,
                keys_follow_beneath,
            },
            cells => open_collections(&cells, &tiling.extent()),
        },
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

/// Apply the given transformation to the Tile that is the deepest codomain of the
/// provided nested function tile (i.e. the "result" of the tile).
pub(crate) fn process_tile_result(
    input_tiling: &Tiling,
    input_tile: Tile,
    transformation: impl FnOnce(Tile) -> Tile,
) -> Tile {
    match input_tile {
        value @ (Tile::Scalar(_) | Tile::Record { .. } | Tile::Union(_)) => {
            column_value_to_tile(transformation(value), input_tiling)
        }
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
    if path.is_empty() {
        return pred.clone();
    }
    if let Some(all) = pred.as_bool() {
        return if all {
            Predicate::True
        } else {
            Predicate::False
        };
    }

    if let Some(arms) = pred.alternatives() {
        return Predicate::flatten_or(
            arms.iter()
                .map(|arm| extract_predicate(arm, path))
                .collect(),
        );
    }

    match &path[0] {
        TilePathStep::Record(f) => {
            if let Predicate::Record(RecordPredicate::Factorized(fields)) = pred {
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
    fn a_record_value_enters_the_kernel_as_columnar_fields() {
        let extent = Extent::Record(HashMap::from([("a".into(), Extent::Base(BaseType::Int))]));
        let tile = column_value_to_tile(
            Tile::Scalar(ColumnValue::Variants(vec![Value::Record(
                [("a".into(), Value::int(7))].into(),
            )])),
            &Tiling::cells(extent),
        );
        assert_eq!(
            tile,
            Tile::record([("a".into(), Tile::from_ints(vec![7]))].into())
        );
    }

    #[test]
    fn row_records_drop_surplus_fields_inside_same_width_rows() {
        let tag = crate::ccl::FieldKey::Name("r".into());
        let payload = Extent::Record([("a".into(), Extent::Base(BaseType::Int))].into());
        let tagged = Extent::Union([(tag.clone(), payload)].into_iter().collect());
        let extent = Extent::Record([("v".into(), Extent::restricted(tagged))].into());
        let row = |wide: bool| {
            let mut fields = HashMap::from([("a".into(), Value::int(7))]);
            if wide {
                fields.insert("w".into(), Value::int(99));
            }
            let v = Value::Union {
                tag: tag.clone(),
                inner: Box::new(Value::Record(fields)),
            };
            Value::Record([("v".into(), v)].into())
        };
        let rows = Tile::Scalar(ColumnValue::Variants(vec![row(false), row(true)]));
        let tile = column_value_to_tile(rows, &Tiling::cells(extent));
        assert_eq!(tile.index_at(0), row(false));
        assert_eq!(tile.index_at(1), row(false));
    }

    #[test]
    fn a_function_reads_a_field_from_a_row_oriented_scalar_tile() {
        let int = Extent::Base(BaseType::Int);
        let domain = Extent::Record([("a".into(), int.clone())].into());
        let rows = [3, 1].map(|n| Value::Record([("a".into(), Value::int(n))].into()));
        let input = column_value_to_tile(
            Tile::Scalar(ColumnValue::Variants(rows.into())),
            &Tiling::cells(domain.clone()),
        );
        let function = Tile::single(Value::ComputableFunction(
            crate::interpreter::FunctionDef::RecordField("a".into()),
        ));
        assert_eq!(
            apply_selected_function_tile(
                function,
                scalar_tile_to_column_value(input),
                &domain,
                &domain,
                &int
            ),
            Tile::Scalar(ColumnValue::ints(vec![3, 1]))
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
                .map(|(i, e)| (Value::uint_from_row(i), Value::int(*e)))
                .collect(),
        )
    }

    fn function(domain: Extent, codomain: Extent) -> Extent {
        Extent::Function {
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    #[test]
    fn opening_a_missing_map_keeps_its_group_pending() {
        let extent = function(Extent::Base(BaseType::Int), Extent::Base(BaseType::Int));
        let paths = vec![vec![Value::int(7)]];
        let output = Tiling::from_extent(&extent);
        for (cells, expected) in [(vec![], false), (vec![map_value(vec![])], true)] {
            let col = Tile::from_values(cells, &extent);
            let view = || col.collection_with_extent(Some(&extent));
            for selected in [view().keys(), view().entries()] {
                let group = selected.open_rows(&output, &paths);
                assert_eq!(group.row_run(0), (0, 0));
                assert_eq!(
                    group.level_statement().within(&paths[0], 0).is_true(),
                    expected
                );
            }
        }
    }

    /// Opens `cells` at `extent`, checks the tile against [`Tiling::from_extent`], and checks
    /// that [`materialize_collections`] gives the cells back.
    fn open_checked(cells: &Tile, extent: &Extent) -> Tile {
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
        let list = function(Extent::UInt, Extent::Base(BaseType::Int));
        let extent = function(Extent::Base(BaseType::String), list);
        let cells = Tile::Scalar(ColumnValue::Variants(vec![
            map_value(vec![
                (Value::String("a".into()), list_value(&[1, 2])),
                (Value::String("b".into()), list_value(&[3])),
            ]),
            map_value(vec![(Value::String("a".into()), list_value(&[4]))]),
        ]));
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
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4])));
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
        let cells = Tile::record(HashMap::from([
            ("a".into(), Tile::Scalar(ColumnValue::ints(vec![5, 6]))),
            (
                "b".into(),
                Tile::Scalar(ColumnValue::Variants(vec![
                    map_value(vec![(Value::String("x".into()), Value::int(1))]),
                    map_value(vec![
                        (Value::String("x".into()), Value::int(2)),
                        (Value::String("y".into()), Value::int(3)),
                    ]),
                ])),
            ),
        ]));
        let Tile::Record { fields, .. } = open_checked(&cells, &extent) else {
            panic!("a record holding a collection opens to a record of tiles")
        };
        assert_eq!(fields["a"], Tile::Scalar(ColumnValue::ints(vec![5, 6])));
        assert!(fields["b"].is_data_function());
    }
}
