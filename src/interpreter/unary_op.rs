//! UnaryOp operator: unary arithmetic and boolean operations on dataflow values.

use crate::interpreter::Tile;
use std::iter::repeat_n;

use crate::int::Int;
use crate::scalar_ops::flagged;
use crate::view::View;

use super::{BaseType, ColumnValue, ColumnView, Extent};

/// Kinds of unary operations supported by the interpreter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOpKind {
    /// Arithmetic negation (`-x`); valid on `Int`.
    Neg,
    /// Boolean negation (`not x`); valid on `Bool`.
    Not,
    /// The `UInt` equal to an `Int` (`int_to_uint(x)`). Panics on a negative operand, which no
    /// `UInt` equals (`Builtin::IntToUint` in `src/ccl/ops.rs`).
    IntToUint,
}

impl UnaryOpKind {
    /// Return the output [`Extent`] for this operation.
    pub fn output_extent(&self, _operand: &Extent) -> Extent {
        match self {
            // Neg always produces Int.
            UnaryOpKind::Neg => Extent::Base(BaseType::Int),
            // Not always produces Bool.
            UnaryOpKind::Not => Extent::Base(BaseType::Bool),
            UnaryOpKind::IntToUint => Extent::Base(BaseType::UInt),
        }
    }
}

/// The empty column that holds the result of `op` over an operand shaped like `operand`.
pub fn unaryop_result_column(op: UnaryOpKind, operand: &ColumnView) -> Tile {
    match op {
        UnaryOpKind::Neg | UnaryOpKind::Not => operand.empty_like(),
        UnaryOpKind::IntToUint => Tile::Scalar(ColumnValue::UInts(Vec::new())),
    }
}

/// `x` as a `UInt`. The type `int_to_uint` gives its result claims that result equals `x`,
/// which no `UInt` does for a negative `x`, so execution stops there.
fn int_to_uint(x: &Int) -> u64 {
    x.to_u64().unwrap_or_else(|| {
        if x.is_negative() {
            panic!("int_to_uint applied to the negative Int {x}")
        }
        panic!("int_to_uint applied to the Int {x}, above u64::MAX")
    })
}

/// Apply a unary operation element-wise to a column view, appending the result to `out`.
///
/// `out` is a column of the result's element type ([`unaryop_result_column`]). One row is appended per row of the operand.
/// The caller owns the rest of the column's state: it clears the rows it does not keep and
/// reserves room for the new ones, and the call writes each result once into that room.
pub fn apply_unaryop_views(op: UnaryOpKind, operand: &ColumnView, out: &mut Tile) {
    match (op, operand, out) {
        (
            UnaryOpKind::Neg,
            v @ (ColumnView::Ints(_) | ColumnView::BigInts(_)),
            out @ Tile::Scalar(ColumnValue::Ints(_) | ColumnValue::BigInts(_)),
        ) => negate(v, out),
        (UnaryOpKind::Not, ColumnView::Bools(v), Tile::Scalar(ColumnValue::Bools(o))) => match *v {
            View::Slice(values) => o.extend(values.iter().map(|&x| !x)),
            View::Selected { values, positions } => o.extend(positions.iter().map(|&p| !values[p])),
            View::Constant { value, len } if len > 0 => o.extend(repeat_n(!*value, len)),
            View::Constant { .. } => {}
        },
        (UnaryOpKind::IntToUint, ColumnView::Ints(v), Tile::Scalar(ColumnValue::UInts(o))) => {
            let convert = |x: &i64| int_to_uint(&Int::small(*x));
            match *v {
                View::Slice(values) => o.extend(values.iter().map(convert)),
                View::Selected { values, positions } => {
                    o.extend(positions.iter().map(|&p| convert(&values[p])))
                }
                View::Constant { value, len } if len > 0 => o.extend(repeat_n(convert(value), len)),
                View::Constant { .. } => {}
            }
        }
        (
            UnaryOpKind::IntToUint,
            v @ ColumnView::BigInts(_),
            Tile::Scalar(ColumnValue::UInts(o)),
        ) => o.extend(v.int_values().iter().map(int_to_uint)),
        (op, operand, out) => {
            panic!("Unsupported unary op: {op:?} on {operand:?}, into a column {out:?}")
        }
    }
}

/// `-x` over a view of `Int`s, appended to `out`, a column of `Int`s: machine negation over an
/// `Ints` view, which only `i64::MIN` overflows, and [`Int`] negation otherwise.
fn negate(operand: &ColumnView, out: &mut Tile) {
    if let (ColumnView::Ints(v), Tile::Scalar(ColumnValue::Ints(o))) = (operand, &mut *out)
        && flagged(o, |o, overflow| {
            o.extend(v.iter().map(|x| {
                let (negated, o) = x.overflowing_neg();
                *overflow |= o;
                negated
            }))
        })
    {
        return;
    }
    match operand {
        ColumnView::Ints(v) => out.extend_ints(v.iter().map(|&x| -Int::small(x))),
        ColumnView::BigInts(v) => out.extend_ints(v.iter().map(|x| -x)),
        other => panic!("`-` negates a view of `Int`s, got {other:?}"),
    }
}

/// Apply a unary operation element-wise to a [`Tile`], appending the result to `out`.
pub fn apply_unaryop_into(op: UnaryOpKind, operand: &Tile, out: &mut Tile) {
    match operand.view() {
        Some(view) => apply_unaryop_views(op, &view, out),
        None => panic!("Unsupported unary op: {op:?} on {operand:?}, into a column {out:?}"),
    }
}

/// Apply a unary operation element-wise to a [`Tile`], into a newly allocated column.
///
/// The operand's buffer is not reused.
pub fn apply_unaryop_column(op: UnaryOpKind, operand: &Tile) -> Tile {
    let Some(view) = operand.view() else {
        panic!("Unsupported unary op: {op:?} on {operand:?}")
    };
    let mut out = unaryop_result_column(op, &view);
    apply_unaryop_views(op, &view, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every unary operation reads a selection at its positions.
    #[test]
    fn a_unary_operation_reads_a_selection() {
        let ints = [3_i64, -1, 4];
        let bools = [true, false];
        let at = [2, 0];
        let selected = |values| {
            ColumnView::Ints(View::Selected {
                values,
                positions: &at,
            })
        };
        let mut negated = Tile::Scalar(ColumnValue::Ints(Vec::new()));
        apply_unaryop_views(UnaryOpKind::Neg, &selected(&ints), &mut negated);
        assert_eq!(negated, Tile::Scalar(ColumnValue::Ints(vec![-4, -3])));
        let mut uints = Tile::Scalar(ColumnValue::UInts(Vec::new()));
        apply_unaryop_views(UnaryOpKind::IntToUint, &selected(&ints), &mut uints);
        assert_eq!(uints, Tile::Scalar(ColumnValue::UInts(vec![4, 3])));
        let mut nots = Tile::Scalar(ColumnValue::Bools(Vec::new()));
        let one_zero = [1, 0];
        let view = ColumnView::Bools(View::Selected {
            values: &bools,
            positions: &one_zero,
        });
        apply_unaryop_views(UnaryOpKind::Not, &view, &mut nots);
        assert_eq!(nots, Tile::Scalar(ColumnValue::Bools(vec![true, false])));
    }

    /// The call appends to the caller's column, which the caller has cleared for reuse.
    #[test]
    fn a_unary_result_is_appended_to_the_callers_column() {
        let mut out = Tile::Scalar(ColumnValue::Ints(vec![7; 4]));
        out.clear();
        apply_unaryop_into(
            UnaryOpKind::Neg,
            &Tile::Scalar(ColumnValue::Ints(vec![1, -2])),
            &mut out,
        );
        assert_eq!(out, Tile::Scalar(ColumnValue::Ints(vec![-1, 2])));
        let mut out = Tile::Scalar(ColumnValue::Bools(vec![true; 4]));
        out.clear();
        apply_unaryop_into(
            UnaryOpKind::Not,
            &Tile::Scalar(ColumnValue::Bools(vec![true, false])),
            &mut out,
        );
        assert_eq!(out, Tile::Scalar(ColumnValue::Bools(vec![false, true])));
    }

    #[test]
    fn int_to_uint_converts_a_non_negative_int() {
        let out = apply_unaryop_column(
            UnaryOpKind::IntToUint,
            &Tile::Scalar(ColumnValue::Ints(vec![0, 3])),
        );
        assert_eq!(out, Tile::Scalar(ColumnValue::UInts(vec![0, 3])));
    }

    #[test]
    #[should_panic(expected = "int_to_uint applied to the negative Int -1")]
    fn int_to_uint_panics_on_a_negative_int() {
        apply_unaryop_column(
            UnaryOpKind::IntToUint,
            &Tile::Scalar(ColumnValue::Ints(vec![2, -1])),
        );
    }

    /// `-i64::MIN` is `2^63`, which makes the column `BigInts`; negating it back fits again.
    #[test]
    fn negating_the_smallest_machine_integer_gives_big_ints() {
        let mut out = Tile::Scalar(ColumnValue::Ints(Vec::new()));
        apply_unaryop_into(
            UnaryOpKind::Neg,
            &Tile::Scalar(ColumnValue::Ints(vec![1, i64::MIN])),
            &mut out,
        );
        let want = vec![Int::small(-1), Int::from(1_u64 << 63)];
        assert!(
            matches!(&out, Tile::Scalar(ColumnValue::BigInts(v)) if *v == want),
            "{out:?}"
        );
        let mut back = Tile::Scalar(ColumnValue::Ints(Vec::new()));
        apply_unaryop_into(UnaryOpKind::Neg, &out, &mut back);
        assert!(
            matches!(&back, Tile::Scalar(ColumnValue::Ints(v)) if *v == [1, i64::MIN]),
            "{back:?}"
        );
    }
}
