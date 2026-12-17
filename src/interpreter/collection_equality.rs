//! Equality of values whose collection tiles can still grow.

use super::{CurryLevel, Predicate, Tile, Value, tuple_field};
use std::borrow::Cow;
use std::collections::HashMap;

/// A comparison operand at one row, with the path that qualifies its collection predicates.
/// A materialized value has no open region.
enum ValueAt<'a> {
    Missing,
    Complete(Cow<'a, Value>),
    Partial {
        tile: &'a Tile,
        row: usize,
        path: Vec<Value>,
        complete: bool,
    },
}

impl<'a> ValueAt<'a> {
    fn tile(tile: &'a Tile, row: usize, path: Vec<Value>, complete: bool) -> Self {
        if let Tile::Scalar(crate::interpreter::ColumnValue::Variants(values)) = tile {
            return values
                .get(row)
                .map_or(Self::Missing, |v| Self::Complete(Cow::Borrowed(v)));
        }
        if matches!(tile, Tile::Scalar(_))
            && let Some(value) = tile.value_at(row)
        {
            return Self::Complete(Cow::Owned(value));
        }
        if let Tile::Aggregation { terminal, .. } = tile
            && terminal.get(row) == Some(&true)
        {
            return Self::Complete(Cow::Owned(
                crate::interpreter::tile_operators::materialized_row(tile.select_rows(&[row])),
            ));
        }
        if row >= tile.rows() {
            return Self::Missing;
        }
        Self::Partial {
            tile,
            row,
            path,
            complete,
        }
    }

    fn field(&self, name: &str) -> ValueAt<'_> {
        match self {
            Self::Complete(value) => match value.as_ref() {
                Value::Record(fields) => fields
                    .get(name)
                    .map_or(Self::Missing, |v| ValueAt::Complete(Cow::Borrowed(v))),
                _ => Self::Missing,
            },
            Self::Partial {
                tile,
                row,
                path,
                complete,
            } => tile
                .field_row(*row, &name.into())
                .map_or(Self::Missing, |(tile, row)| {
                    ValueAt::tile(tile, row, path.clone(), *complete)
                }),
            Self::Missing => Self::Missing,
        }
    }

    fn record_fields(&self) -> Option<Vec<&str>> {
        match self {
            Self::Complete(value) => match value.as_ref() {
                Value::Record(fields) => Some(fields.keys().map(|n| n.as_str()).collect()),
                _ => None,
            },
            Self::Partial {
                tile: Tile::Record { fields, .. },
                ..
            } => Some(fields.keys().map(|n| n.as_str()).collect()),
            _ => None,
        }
    }

    fn tagged(&self) -> Option<(&crate::ccl::FieldKey, ValueAt<'_>)> {
        match self {
            Self::Complete(value) => match value.as_ref() {
                Value::Union { tag, inner } => Some((tag, ValueAt::Complete(Cow::Borrowed(inner)))),
                _ => None,
            },
            Self::Partial {
                tile,
                row,
                path,
                complete,
            } => {
                let (tag, arm, slot) = tile.union_arm_at(*row)?;
                Some((
                    tag,
                    ValueAt::tile(arm.values(), slot, path.clone(), *complete),
                ))
            }
            Self::Missing => None,
        }
    }

    fn collection(&self) -> Option<Collection<'_>> {
        match self {
            Self::Complete(value) => {
                let Value::Function(bindings) = value.as_ref() else {
                    return None;
                };
                Some(Collection {
                    entries: bindings
                        .iter()
                        .map(|b| (b.input.clone(), ValueAt::Complete(Cow::Borrowed(&b.output))))
                        .collect(),
                    decided: Predicate::True,
                })
            }
            Self::Partial {
                tile,
                row,
                path,
                complete,
            } => {
                let Tile::DataFunction {
                    domain,
                    codomain,
                    deleted,
                    ..
                } = tile
                else {
                    return None;
                };
                let decided = if *complete {
                    Predicate::True
                } else {
                    tile.level_statement().within(path, 0)
                };
                let (start, end) = tile.row_run(*row);
                let entries = (start..end)
                    .filter(|i| !deleted.contains(*i))
                    .map(|i| {
                        let key = domain.index_at(i);
                        let mut child_path = path.clone();
                        child_path.push(key.clone());
                        let child = ValueAt::tile(codomain, i, child_path, decided.contains(&key));
                        (key, child)
                    })
                    .collect();
                Some(Collection { entries, decided })
            }
            Self::Missing => None,
        }
    }
}

/// Known entries and the region in which absence has been decided.
struct Collection<'a> {
    entries: HashMap<Value, ValueAt<'a>>,
    decided: Predicate,
}

fn equal_values(left: &ValueAt<'_>, right: &ValueAt<'_>) -> Option<bool> {
    if let (ValueAt::Complete(l), ValueAt::Complete(r)) = (left, right) {
        return Some(l == r);
    }
    if let (Some(l), Some(r)) = (left.collection(), right.collection()) {
        let mut all_equal = l.decided.is_true() && r.decided.is_true();
        for (key, value) in &l.entries {
            match r.entries.get(key) {
                Some(other) => match equal_values(value, other) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_equal = false,
                },
                None if r.decided.contains(key) => return Some(false),
                None => all_equal = false,
            }
        }
        for key in r.entries.keys() {
            if !l.entries.contains_key(key) {
                if l.decided.contains(key) {
                    return Some(false);
                }
                all_equal = false;
            }
        }
        return all_equal.then_some(true);
    }
    if let (Some(l), Some(r)) = (left.record_fields(), right.record_fields()) {
        debug_assert_eq!(
            l.len(),
            r.len(),
            "compared products have the same declared fields"
        );
        let mut all_equal = true;
        for name in l {
            debug_assert!(
                r.contains(&name),
                "the compared field is declared on both sides"
            );
            match equal_values(&left.field(name), &right.field(name)) {
                Some(false) => return Some(false),
                Some(true) => {}
                None => all_equal = false,
            }
        }
        return all_equal.then_some(true);
    }
    if let (Some((l, lv)), Some((r, rv))) = (left.tagged(), right.tagged()) {
        return if l == r {
            equal_values(&lv, &rv)
        } else {
            Some(false)
        };
    }
    None
}

/// One answer per held argument row, or no answer for a row where equality remains open.
pub(crate) fn compare_rows(input: &Tile, level: CurryLevel) -> Vec<Option<bool>> {
    let values = input.values_at(level);
    let paths = level.enclosing().map(|_| input.row_paths_at(level.index()));
    let complete = level.enclosing().map(|above| input.completion_at(above));
    (0..values.rows())
        .map(|row| {
            let path = paths.as_ref().map_or_else(Vec::new, |p| p[row].clone());
            let complete = complete.as_ref().is_some_and(|p| p.contains_path(&path));
            let pair = ValueAt::tile(values, row, path, complete);
            equal_values(&pair.field(&tuple_field(0)), &pair.field(&tuple_field(1)))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::{ColumnValue, FuncBinding};

    fn collection(keys: &[u64], values: &[i64], decided: Predicate) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys.to_vec())),
            Box::new(Tile::Scalar(ColumnValue::Ints(
                crate::interpreter::IntColumn::small(values.to_vec()),
            ))),
            decided,
            bit_set::BitSet::new(),
        )
    }

    fn compare(left: Tile, right: Tile) -> Option<bool> {
        let pair = Tile::record([(tuple_field(0), left), (tuple_field(1), right)].into());
        compare_rows(&pair, CurryLevel::OUTERMOST)[0]
    }

    #[test]
    fn open_equal_prefix_waits_for_completion() {
        assert_eq!(
            compare(
                collection(&[0], &[1], Predicate::False),
                collection(&[0], &[1], Predicate::True)
            ),
            None
        );
    }

    #[test]
    fn open_differing_values_decide_inequality() {
        assert_eq!(
            compare(
                collection(&[0], &[1], Predicate::False),
                collection(&[0], &[2], Predicate::False)
            ),
            Some(false)
        );
    }

    #[test]
    fn a_missing_position_waits_until_absence_is_decided() {
        let left = collection(&[0], &[1], Predicate::False);
        assert_eq!(
            compare(left.clone(), collection(&[], &[], Predicate::False)),
            None
        );
        assert_eq!(
            compare(
                left.clone(),
                collection(&[], &[], Predicate::point(Value::UInt(0)))
            ),
            Some(false)
        );
        assert_eq!(
            compare(left, collection(&[], &[], Predicate::True)),
            Some(false)
        );
    }

    #[test]
    fn completed_equal_collections_and_empty_collections() {
        assert_eq!(
            compare(
                collection(&[0, 1], &[1, 2], Predicate::True),
                collection(&[0, 1], &[1, 2], Predicate::True)
            ),
            Some(true)
        );
        assert_eq!(
            compare(
                collection(&[], &[], Predicate::True),
                collection(&[], &[], Predicate::True)
            ),
            Some(true)
        );
    }

    #[test]
    fn equality_keeps_nested_row_completion_separate() {
        let row_zero = Predicate::point(Value::UInt(0));
        let groups = |values: Vec<i64>, decided: Predicate| {
            Tile::grouped(
                vec![0, 1, 2],
                Tile::uints_from_rows([0, 0, 0]),
                Box::new(Tile::Scalar(ColumnValue::Ints(
                    crate::interpreter::IntColumn::small(values),
                ))),
                decided,
                bit_set::BitSet::new(),
            )
        };
        let left = groups(vec![1, 2, 3], Predicate::True.qualified_by(&row_zero, 0));
        let right = groups(vec![1, 2, 4], Predicate::True.qualified_by(&row_zero, 0));
        let input = Tile::data_function(
            Tile::uints_from_rows([0, 1, 2]),
            Box::new(Tile::record(
                [(tuple_field(0), left), (tuple_field(1), right)].into(),
            )),
            Predicate::False,
            bit_set::BitSet::new(),
        );
        assert_eq!(
            compare_rows(&input, CurryLevel::new(1)),
            vec![Some(true), None, Some(false)],
        );
    }

    #[test]
    fn materialized_and_streamed_values_compare_the_same() {
        let boxed = Tile::Scalar(ColumnValue::Variants(vec![Value::Function(vec![
            FuncBinding {
                input: Value::UInt(1),
                output: Value::int(2),
            },
            FuncBinding {
                input: Value::UInt(0),
                output: Value::int(1),
            },
        ])]));
        assert_eq!(
            compare(collection(&[0, 1], &[1, 2], Predicate::True), boxed.clone()),
            Some(true)
        );
        assert_eq!(
            compare(collection(&[0], &[3], Predicate::False), boxed),
            Some(false)
        );
    }
}
