//! Ordering whole rows across columnar tiles and boxed scalar values.

use std::{cmp::Ordering, collections::HashMap};

use bit_set::BitSet;
use smol_str::SmolStr;

use super::{ColumnValue, Value, ValueOrder, field_slot, fields_in_order, union_row};
use crate::{ccl::FieldKey, int::Int, interpreter::Tile};

#[derive(Clone, Copy)]
enum Row<'a> {
    Column(&'a Tile, usize),
    Boxed(&'a Value),
}

enum Cell<'a> {
    Unit,
    Bool(bool),
    Int(i64),
    /// An `Int` read from an exact integer column or a boxed value, which may lie outside `i64`.
    BigInt(&'a Int),
    UInt(u64),
    String(&'a SmolStr),
    Record(Record<'a>),
    Union(&'a FieldKey, Row<'a>),
    Function,
}

enum Record<'a> {
    Columns(
        &'a HashMap<SmolStr, Tile>,
        &'a HashMap<SmolStr, BitSet>,
        usize,
    ),
    Boxed(&'a HashMap<SmolStr, Value>),
}

impl<'a> Record<'a> {
    fn field(&self, name: &SmolStr) -> Option<Row<'a>> {
        match self {
            Self::Columns(fields, absent, row) => Some(Row::Column(
                fields.get(name)?,
                field_slot(absent.get(name), *row)?,
            )),
            Self::Boxed(fields) => fields.get(name).map(Row::Boxed),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Columns(fields, ..) => fields.len(),
            Self::Boxed(fields) => fields.len(),
        }
    }

    fn names_in_order(&self) -> Vec<&SmolStr> {
        match self {
            Self::Columns(fields, ..) => fields_in_order(fields.keys()),
            Self::Boxed(fields) => fields_in_order(fields.keys()),
        }
    }
}

impl<'a> Row<'a> {
    fn cell(self) -> Option<Cell<'a>> {
        Some(match self {
            Self::Column(Tile::Scalar(c), i) => match c {
                ColumnValue::Units(n) if i < *n => Cell::Unit,
                ColumnValue::Units(_) => return None,
                ColumnValue::Bools(v) => Cell::Bool(*v.get(i)?),
                ColumnValue::Ints(v) => match v.view() {
                    super::IntView::Small(crate::view::View::Slice(values)) => {
                        Cell::Int(*values.get(i)?)
                    }
                    super::IntView::Exact(crate::view::View::Slice(values)) => {
                        Cell::BigInt(values.get(i)?)
                    }
                    _ => unreachable!("an owned integer column lends a slice"),
                },
                ColumnValue::UInts(v) => Cell::UInt(*v.get(i)?),
                ColumnValue::Strings(v) => Cell::String(v.get(i)?),
                ColumnValue::Variants(v) => return Self::Boxed(v.get(i)?).cell(),
            },
            Self::Column(Tile::Record { fields, absent }, i) if !fields.is_empty() => {
                Cell::Record(Record::Columns(fields, absent, i))
            }
            Self::Column(Tile::Union(arms), i) => {
                let (tag, payload, slot) = union_row(arms, i)?;
                Cell::Union(tag, Self::Column(payload, slot))
            }
            Self::Column(..) => return None,
            Self::Boxed(v) => match v {
                Value::Unit => Cell::Unit,
                Value::Bool(v) => Cell::Bool(*v),
                Value::Int(v) => Cell::BigInt(v),
                Value::UInt(v) => Cell::UInt(*v),
                Value::String(v) => Cell::String(v),
                Value::Record(fields) => Cell::Record(Record::Boxed(fields)),
                Value::Union { tag, inner } => Cell::Union(tag, Self::Boxed(inner)),
                Value::Function(_) | Value::ComputableFunction(_) => Cell::Function,
            },
        })
    }

    fn complete(self) -> bool {
        match self {
            Self::Boxed(_) => true,
            Self::Column(tile, row) => tile.has_value_at(row),
        }
    }

    fn compare(
        self,
        other: Self,
        order: &ValueOrder,
        names: Option<&[&SmolStr]>,
    ) -> Option<Ordering> {
        let natural = &ValueOrder::Natural;
        match (self.cell()?, other.cell()?) {
            (Cell::Record(a), Cell::Record(b)) => {
                let mut result = Ordering::Equal;
                let mut field = |name: &SmolStr, order: &ValueOrder| {
                    let left = a.field(name)?;
                    let right = b.field(name)?;
                    if result.is_eq() {
                        result = left.compare(right, order, None)?;
                    } else if !left.complete() || !right.complete() {
                        // An earlier field decided the order. The rest must still exist.
                        return None;
                    }
                    Some(())
                };
                match order {
                    ValueOrder::Fields(fields) => {
                        // A wider record can carry fields outside the declared order.
                        if (fields.len() != a.len() && !self.complete())
                            || (fields.len() != b.len() && !other.complete())
                        {
                            return None;
                        }
                        for (name, order) in fields {
                            field(name, order)?;
                        }
                    }
                    ValueOrder::Natural => {
                        if a.len() != b.len() {
                            return None;
                        }
                        let sorted;
                        let names = match names {
                            Some(names) => names,
                            None => {
                                sorted = a.names_in_order();
                                &sorted
                            }
                        };
                        for name in names {
                            field(name, natural)?;
                        }
                    }
                }
                Some(result)
            }
            _ if order != natural => None,
            (Cell::Union(tag, a), Cell::Union(other_tag, b)) => match tag.partial_cmp(other_tag)? {
                Ordering::Equal => match tag {
                    FieldKey::Name(label) if let Some(decl) = label.decl() => a.compare(
                        b,
                        crate::ccl::nominal::payload_order(decl, label.name())?.as_ref(),
                        None,
                    ),
                    _ => a.compare(b, natural, None),
                },
                unequal => (a.complete() && b.complete()).then_some(unequal),
            },
            (Cell::Unit, Cell::Unit) => Some(Ordering::Equal),
            (Cell::Bool(a), Cell::Bool(b)) => a.partial_cmp(&b),
            (Cell::Int(a), Cell::Int(b)) => a.partial_cmp(&b),
            (Cell::BigInt(a), Cell::BigInt(b)) => a.partial_cmp(b),
            (Cell::BigInt(a), Cell::Int(b)) => a.partial_cmp(&b),
            (Cell::Int(a), Cell::BigInt(b)) => b.partial_cmp(&a).map(Ordering::reverse),
            (Cell::UInt(a), Cell::UInt(b)) => a.partial_cmp(&b),
            (Cell::String(a), Cell::String(b)) => a.partial_cmp(b),
            _ => None,
        }
    }
}

impl Tile {
    /// Find a whole row beyond the accumulator, borrowing candidates from the batch.
    pub(crate) fn extreme_row(
        &self,
        mut candidates: std::ops::Range<usize>,
        accumulator: &Tile,
        beyond: Ordering,
    ) -> Option<usize> {
        let mut chosen = None;
        if accumulator.is_empty() {
            let first = candidates.next()?;
            assert!(
                Row::Column(self, first).complete(),
                "an extreme needs a complete input row"
            );
            chosen = Some(first);
        }
        if candidates.is_empty() {
            return chosen;
        }
        // Every candidate shares these columns and their tuple order.
        let names = match self {
            Tile::Record { fields, .. } => Some(fields_in_order(fields.keys())),
            _ => None,
        };
        for i in candidates {
            let best = match chosen {
                Some(index) => Row::Column(self, index),
                None => Row::Column(accumulator, 0),
            };
            let ordering = Row::Column(self, i)
                .compare(best, &ValueOrder::Natural, names.as_deref())
                .expect("an extreme compares complete rows of one orderable type");
            if ordering == beyond {
                chosen = Some(i);
            }
        }
        chosen
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ccl::TagMap, interpreter::UnionArm};

    fn compare(a: &Tile, i: usize, b: &Tile, j: usize) -> Option<Ordering> {
        Row::Column(a, i).compare(Row::Column(b, j), &ValueOrder::Natural, None)
    }

    #[test]
    fn tuple_extrema_keep_the_winning_row_across_batches() {
        use crate::ccl::AggregateKind;

        let inner = Tile::record(
            [(
                "_0".into(),
                Tile::Scalar(ColumnValue::ints(vec![2, 1, 2, 2])),
            )]
            .into(),
        );
        let values = Tile::record(
            [
                ("_2".into(), inner),
                (
                    "_10".into(),
                    Tile::Scalar(ColumnValue::ints(vec![3, 9, 4, 1])),
                ),
            ]
            .into(),
        );
        for (kind, expected) in [(AggregateKind::Max, 2), (AggregateKind::Min, 1)] {
            let mut accumulator = values.empty_like();
            kind.accumulate(&mut accumulator, &values, 0, 2);
            kind.accumulate(&mut accumulator, &values, 2, 4);
            assert_eq!(
                accumulator,
                values.select_indices([expected].into_iter(), 1)
            );
        }
    }

    #[test]
    fn released_fields_shift_each_column_independently() {
        let left = Tile::Record {
            fields: [
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![3, 5]))),
                ("z".into(), Tile::Scalar(ColumnValue::ints(vec![11, 12]))),
            ]
            .into(),
            absent: [
                ("a".into(), [1].into_iter().collect()),
                ("z".into(), [0].into_iter().collect()),
            ]
            .into(),
        };
        let right = Tile::Record {
            fields: [
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1, 5]))),
                ("z".into(), Tile::Scalar(ColumnValue::ints(vec![19, 13]))),
            ]
            .into(),
            absent: [
                ("a".into(), [0].into_iter().collect()),
                ("z".into(), [1].into_iter().collect()),
            ]
            .into(),
        };
        assert_eq!(compare(&left, 2, &right, 2), Some(Ordering::Less));
        assert_eq!(compare(&right, 2, &left, 2), Some(Ordering::Greater));
        // Field a decides the ordering, but field z has already been released.
        assert_eq!(compare(&left, 0, &right, 2), None);
        assert_eq!(compare(&left, 2, &right, 1), None);
        assert_eq!(compare(&left, 3, &right, 2), None);
    }

    #[test]
    fn different_tags_still_require_a_complete_payload() {
        let partial = Tile::Record {
            fields: [("qty".into(), Tile::Scalar(ColumnValue::ints(vec![])))].into(),
            absent: [("qty".into(), [0].into_iter().collect())].into(),
        };
        let tagged = |name: &str, payload| {
            Tile::Union(TagMap::from_arms(vec![(
                FieldKey::Name(name.into()),
                UnionArm::new(vec![0], payload),
            )]))
        };
        let a = tagged("a", partial);
        let b = tagged("b", Tile::single(Value::Unit));
        assert_eq!(compare(&a, 0, &b, 0), None);
        assert_eq!(compare(&b, 0, &a, 0), None);
    }

    #[test]
    #[should_panic(expected = "an extreme needs a complete input row")]
    fn an_extreme_cannot_seed_its_accumulator_with_a_released_field() {
        let rows = Tile::Record {
            fields: [("qty".into(), Tile::Scalar(ColumnValue::ints(vec![9])))].into(),
            absent: [("qty".into(), [0].into_iter().collect())].into(),
        };
        let mut acc = rows.select_indices(std::iter::empty(), 0);
        crate::ccl::AggregateKind::Max.accumulate(&mut acc, &rows, 0, 1);
    }

    #[test]
    fn boxed_and_columnar_payloads_agree_in_both_field_orders() {
        let a = Tile::record(
            [
                ("a".into(), Tile::Scalar(ColumnValue::ints(vec![0]))),
                (
                    "z".into(),
                    Tile::Scalar(ColumnValue::Strings(vec!["zebra".into()])),
                ),
            ]
            .into(),
        );
        let b = Tile::Scalar(ColumnValue::Variants(vec![Value::Record(
            [
                ("a".into(), Value::int(1)),
                ("z".into(), Value::String("apple".into())),
            ]
            .into(),
        )]));
        let fields = ValueOrder::Fields(vec![
            ("z".into(), ValueOrder::Natural),
            ("a".into(), ValueOrder::Natural),
        ]);
        assert_eq!(compare(&a, 0, &b, 0), Some(Ordering::Less));
        assert_eq!(
            Row::Column(&a, 0).compare(Row::Column(&b, 0), &fields, None),
            Some(Ordering::Greater)
        );
        assert_eq!(
            Row::Column(&b, 0).compare(Row::Column(&a, 0), &fields, None),
            Some(Ordering::Less)
        );
        let tag = FieldKey::Name("item".into());
        let boxed = Tile::Scalar(ColumnValue::Variants(vec![Value::Union {
            tag: tag.clone(),
            inner: Box::new(b.index_at(0)),
        }]));
        let typed = Tile::Union(TagMap::from_arms(vec![(tag, UnionArm::new(vec![0], a))]));
        assert_eq!(compare(&typed, 0, &boxed, 0), Some(Ordering::Less));
        assert_eq!(compare(&boxed, 0, &typed, 0), Some(Ordering::Greater));
    }
}
