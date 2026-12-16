//! A borrowed column: the values of one column of a base type as a [`View`] of its element type.

use crate::int::Int;
use crate::interpreter::Tile;
use smol_str::SmolStr;

use crate::view::View;

use super::RowIndex;
use super::{ColumnValue, IntView};

/// A column of `Int`, `UInt`, `String` or `Bool` values, borrowed from a [`Tile`] or
/// built from a literal.
///
/// Kernel dispatch and allocation rules are in `src/interpreter/design-operators.md`,
/// "Column views".
#[derive(Debug, Clone, Copy)]
pub(crate) enum ColumnView<'a> {
    Ints(IntView<'a>),
    UInts(View<'a, u64>),
    Strings(View<'a, SmolStr>),
    Bools(View<'a, bool>),
}

impl<'a> ColumnView<'a> {
    /// `value` repeated `len` times: a view of machine integers where it fits in `i64`, so a
    /// constant operand keeps an operation on its fast path.
    pub(crate) fn repeated_int(value: &'a Int, len: usize) -> Self {
        Self::Ints(IntView::repeated(value, len))
    }

    #[cfg(test)]
    pub(crate) fn ints(view: View<'a, i64>) -> Self {
        Self::Ints(IntView::Small(view))
    }

    #[cfg(test)]
    pub(crate) fn exact_ints(view: View<'a, Int>) -> Self {
        Self::Ints(IntView::Exact(view))
    }

    /// The number of values.
    pub(crate) fn len(&self) -> usize {
        match self {
            ColumnView::Ints(v) => v.len(),
            ColumnView::UInts(v) => v.len(),
            ColumnView::Strings(v) => v.len(),
            ColumnView::Bools(v) => v.len(),
        }
    }

    pub(crate) fn base_type(self) -> super::BaseType {
        match self {
            Self::Ints(_) => super::BaseType::Int,
            Self::UInts(_) => super::BaseType::UInt,
            Self::Strings(_) => super::BaseType::String,
            Self::Bools(_) => super::BaseType::Bool,
        }
    }

    /// The empty column of this view's element type.
    pub(crate) fn empty_like(&self) -> Tile {
        match self {
            ColumnView::Ints(_) => Tile::Scalar(ColumnValue::ints(Vec::new())),
            ColumnView::UInts(_) => Tile::Scalar(ColumnValue::UInts(Vec::new())),
            ColumnView::Strings(_) => Tile::Scalar(ColumnValue::Strings(Vec::new())),
            ColumnView::Bools(_) => Tile::Scalar(ColumnValue::Bools(Vec::new())),
        }
    }

    /// Append the values at `positions`, in that order, to `out`, a column of this view's type.
    pub(crate) fn gather_into(&self, positions: &[RowIndex], out: &mut Tile) {
        match (self, out) {
            (ColumnView::Ints(v), Tile::Scalar(ColumnValue::Ints(out))) => {
                out.gather(*v, positions.iter().copied())
            }
            (ColumnView::UInts(v), Tile::Scalar(ColumnValue::UInts(out))) => {
                gather(*v, positions.iter().copied(), out)
            }
            (ColumnView::Strings(v), Tile::Scalar(ColumnValue::Strings(out))) => {
                gather(*v, positions.iter().copied(), out)
            }
            (ColumnView::Bools(v), Tile::Scalar(ColumnValue::Bools(out))) => {
                gather(*v, positions.iter().copied(), out)
            }
            (view, out) => panic!("cannot gather a view of {view:?} into {out:?}"),
        }
    }

    /// Append `len` values to `out`, a column of this view's type: the value at position `p` is the
    /// next value of the one part whose positions hold `p`. The parts' positions are ascending and
    /// together hold each of `0..len` once, and each part has one value per position it holds.
    pub(crate) fn scatter_into(
        parts: &[(ColumnView<'_>, &[RowIndex])],
        len: usize,
        out: &mut Tile,
    ) {
        debug_assert_eq!(
            parts
                .iter()
                .map(|(_, positions)| positions.len())
                .sum::<usize>(),
            len,
            "the parts hold len positions in all"
        );
        // A `CaseFn` checks the exact partition before merging its arms.
        debug_assert!(
            parts.iter().all(|(_, positions)| {
                positions.windows(2).all(|pair| pair[0] < pair[1])
                    && positions.last().is_none_or(|&p| p < len)
            }),
            "each part's positions ascend and lie below len"
        );
        // The new rows are first filled with one part's first value, then each is overwritten
        // by the value of the part holding its position.
        fn place<'v, T: Clone + 'v>(
            parts: impl Iterator<Item = (View<'v, T>, &'v [RowIndex])> + Clone,
            len: usize,
            out: &mut Vec<T>,
        ) {
            let Some(fill) = parts
                .clone()
                .find(|(view, _)| !view.is_empty())
                .map(|(view, _)| view.get(0).clone())
            else {
                return;
            };
            let base = out.len();
            out.resize(base + len, fill);
            let placed = &mut out[base..];
            for (view, positions) in parts {
                debug_assert_eq!(view.len(), positions.len(), "one value per position");
                match view {
                    View::Slice(values) => {
                        for (value, &p) in values.iter().zip(positions) {
                            placed[p] = value.clone();
                        }
                    }
                    View::Constant { value, .. } => {
                        for &p in positions {
                            placed[p] = value.clone();
                        }
                    }
                    View::Selected {
                        values,
                        positions: selected,
                    } => {
                        for (&s, &p) in selected.iter().zip(positions) {
                            placed[p] = values[s].clone();
                        }
                    }
                }
            }
        }
        macro_rules! scatter {
            ($variant:ident, $out:expr) => {
                place(
                    parts.iter().map(|(view, positions)| match view {
                        ColumnView::$variant(v) => (*v, *positions),
                        other => panic!("parts of one type, got {other:?}"),
                    }),
                    len,
                    $out,
                )
            };
        }
        match out {
            Tile::Scalar(ColumnValue::Ints(out)) => out.scatter(
                parts.iter().map(|(view, positions)| match view {
                    ColumnView::Ints(view) => (*view, *positions),
                    other => panic!("parts of one type, got {other:?}"),
                }),
                len,
            ),
            Tile::Scalar(ColumnValue::UInts(out)) => scatter!(UInts, out),
            Tile::Scalar(ColumnValue::Strings(out)) => scatter!(Strings, out),
            Tile::Scalar(ColumnValue::Bools(out)) => scatter!(Bools, out),
            other => panic!("a scatter writes a column with a view, got {other:?}"),
        }
    }

    /// The first `rows` values.
    pub(crate) fn prefix(self, rows: usize) -> Self {
        self.range(0..rows)
    }

    /// The values in `range`.
    pub(crate) fn range(self, range: std::ops::Range<usize>) -> Self {
        match self {
            ColumnView::Ints(v) => ColumnView::Ints(v.range(range)),
            ColumnView::UInts(v) => ColumnView::UInts(v.range(range)),
            ColumnView::Strings(v) => ColumnView::Strings(v.range(range)),
            ColumnView::Bools(v) => ColumnView::Bools(v.range(range)),
        }
    }

    /// The values at `positions` without copying them, or `None` for a view that is already a
    /// selection ([`View::select`]).
    pub(crate) fn select(self, positions: &'a [RowIndex]) -> Option<Self> {
        Some(match self {
            ColumnView::Ints(v) => ColumnView::Ints(v.select(positions)?),
            ColumnView::UInts(v) => ColumnView::UInts(v.select(positions)?),
            ColumnView::Strings(v) => ColumnView::Strings(v.select(positions)?),
            ColumnView::Bools(v) => ColumnView::Bools(v.select(positions)?),
        })
    }
}

impl Tile {
    /// Borrow an `Int`, `UInt`, `String`, or `Bool` column. Other variants, including `Units`,
    /// return `None`.
    pub(crate) fn view(&self) -> Option<ColumnView<'_>> {
        match self {
            Tile::Scalar(ColumnValue::Ints(v)) => Some(ColumnView::Ints(v.view())),
            Tile::Scalar(ColumnValue::UInts(v)) => Some(ColumnView::UInts(View::Slice(v))),
            Tile::Scalar(ColumnValue::Strings(v)) => Some(ColumnView::Strings(View::Slice(v))),
            Tile::Scalar(ColumnValue::Bools(v)) => Some(ColumnView::Bools(View::Slice(v))),
            _ => None,
        }
    }

    /// Append the values of `view`, a view of this column's element type.
    pub(crate) fn extend_from_view(&mut self, view: ColumnView<'_>) {
        match (self, view) {
            (Tile::Scalar(ColumnValue::Ints(out)), ColumnView::Ints(v)) => out.extend_view(v),
            (Tile::Scalar(ColumnValue::UInts(out)), ColumnView::UInts(v)) => extend(out, v),
            (Tile::Scalar(ColumnValue::Strings(out)), ColumnView::Strings(v)) => extend(out, v),
            (Tile::Scalar(ColumnValue::Bools(out)), ColumnView::Bools(v)) => extend(out, v),
            (out, view) => panic!("cannot append a view of {view:?} to {out:?}"),
        }
    }
}

pub(super) fn gather<T: Clone>(
    view: View<'_, T>,
    positions: impl Iterator<Item = RowIndex>,
    out: &mut Vec<T>,
) {
    match view {
        View::Slice(values) => out.extend(positions.map(|p| values[p].clone())),
        View::Constant { value, len } => out.extend(positions.map(|p| {
            debug_assert!(p < len);
            value.clone()
        })),
        View::Selected {
            values,
            positions: selected,
        } => out.extend(positions.map(|p| values[selected[p]].clone())),
    }
}

pub(super) fn extend<T: Clone>(out: &mut Vec<T>, view: View<'_, T>) {
    match view {
        View::Slice(values) => out.extend_from_slice(values),
        View::Constant { value, len } => out.extend(std::iter::repeat_n(value, len).cloned()),
        View::Selected { values, positions } => {
            out.extend(positions.iter().map(|&p| values[p].clone()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A selection appends, gathers and scatters the values at its positions.
    #[test]
    fn a_selection_appends_gathers_and_scatters_its_values() {
        let stored = [10_i64, 11, 12, 13];
        let positions = [3, 1];
        let selected = ColumnView::ints(View::Selected {
            values: &stored,
            positions: &positions,
        });
        let mut appended = Tile::Scalar(ColumnValue::ints(Vec::new()));
        appended.extend_from_view(selected);
        assert_eq!(appended, Tile::Scalar(ColumnValue::ints(vec![13, 11])));
        let mut gathered = Tile::Scalar(ColumnValue::ints(Vec::new()));
        selected.gather_into(&[1, 0, 1], &mut gathered);
        assert_eq!(gathered, Tile::Scalar(ColumnValue::ints(vec![11, 13, 11])));
        let others = [7_i64];
        let mut scattered = Tile::Scalar(ColumnValue::ints(vec![0]));
        ColumnView::scatter_into(
            &[
                (selected, &[0, 2]),
                (ColumnView::ints(View::Slice(&others)), &[1]),
            ],
            3,
            &mut scattered,
        );
        assert_eq!(
            scattered,
            Tile::Scalar(ColumnValue::ints(vec![0, 13, 7, 11]))
        );
        let mut with_repeat = Tile::Scalar(ColumnValue::ints(Vec::new()));
        ColumnView::scatter_into(
            &[
                (ColumnView::ints(View::repeated(&5, 2)), &[0, 2]),
                (selected, &[1, 3]),
            ],
            4,
            &mut with_repeat,
        );
        assert_eq!(
            with_repeat,
            Tile::Scalar(ColumnValue::ints(vec![5, 13, 5, 11]))
        );
    }

    /// A slice and a repeated value append their values, for every element type.
    #[test]
    fn a_view_appends_its_values() {
        let mut ints = Tile::Scalar(ColumnValue::ints(vec![1]));
        ints.extend_from_view(ColumnView::ints(View::Slice(&[2, 3])));
        ints.extend_from_view(ColumnView::ints(View::repeated(&4, 2)));
        assert_eq!(ints, Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4, 4])));
        let mut uints = Tile::Scalar(ColumnValue::UInts(Vec::new()));
        uints.extend_from_view(ColumnView::UInts(View::repeated(&7, 3)));
        assert_eq!(uints, Tile::Scalar(ColumnValue::UInts(vec![7; 3])));
        let s = SmolStr::from("s");
        let mut strings = Tile::Scalar(ColumnValue::Strings(vec!["a".into()]));
        strings.extend_from_view(ColumnView::Strings(View::repeated(&s, 2)));
        assert_eq!(
            strings,
            Tile::Scalar(ColumnValue::Strings(vec!["a".into(), s.clone(), s]))
        );
        let mut bools = Tile::Scalar(ColumnValue::Bools(Vec::new()));
        bools.extend_from_view(ColumnView::Bools(View::Slice(&[true, false])));
        assert_eq!(bools, Tile::Scalar(ColumnValue::Bools(vec![true, false])));
    }

    #[test]
    #[should_panic(expected = "cannot append a view")]
    fn a_view_of_another_type_is_refused() {
        let one = ColumnView::Bools(View::repeated(&true, 1));
        Tile::Scalar(ColumnValue::ints(Vec::new())).extend_from_view(one);
    }

    /// Views of both representations gather, scatter and append by value.
    #[test]
    fn views_of_both_int_forms_combine() {
        let past_max = Int::from(1_u64 << 63);
        let big = [past_max.clone(), Int::small(-1)];
        let small = [7_i64, 8];
        let big_view = ColumnView::exact_ints(View::Slice(&big));
        let small_view = ColumnView::ints(View::Slice(&small));
        let mut gathered = Tile::Scalar(ColumnValue::ints(vec![3]));
        big_view.gather_into(&[1, 0], &mut gathered);
        assert_eq!(
            gathered,
            Tile::Scalar(ColumnValue::from_int_values(vec![
                Int::small(3),
                Int::small(-1),
                past_max.clone()
            ]))
        );
        small_view.gather_into(&[1], &mut gathered);
        assert_eq!(
            gathered.value_at(3),
            Some(crate::interpreter::Value::Int(Int::small(8)))
        );
        let mut appended = Tile::Scalar(ColumnValue::ints(Vec::new()));
        appended.extend_from_view(small_view);
        appended.extend_from_view(big_view);
        assert_eq!(
            appended,
            Tile::Scalar(ColumnValue::from_int_values(vec![
                Int::small(7),
                Int::small(8),
                past_max.clone(),
                Int::small(-1)
            ]))
        );
        let mut scattered = Tile::Scalar(ColumnValue::ints(Vec::new()));
        ColumnView::scatter_into(
            &[(small_view, &[0, 3]), (big_view, &[1, 2])],
            4,
            &mut scattered,
        );
        assert_eq!(
            scattered,
            Tile::Scalar(ColumnValue::from_int_values(vec![
                Int::small(7),
                past_max,
                Int::small(-1),
                Int::small(8)
            ]))
        );
    }
}
