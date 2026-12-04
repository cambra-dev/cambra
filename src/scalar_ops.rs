//! Binary scalar kernels shared by runtime evaluation and constant folding.
//!
//! `crate::interpreter::binop` dispatches columns to these kernels;
//! `crate::ccl::planning::const_fold` uses them on one-element operands.
//!
//! Kernels and operator enums live outside the interpreter so CCL does not depend on it.
//! `src/ccl/ops.rs` converts CCL's binary operator enum into [`BinOpKind`].

use std::iter::repeat_n;

use smol_str::{SmolStr, SmolStrBuilder};

use crate::int::{Int, checked_floor_div, checked_pow};
use crate::view::View;

/// Kinds of binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOpKind {
    Arithmetic(ArithmeticKind),
    BoolLogic(LogicKind),
    Concat,
    Compare(CompareKind),
}

impl BinOpKind {
    /// Whether the operation is defined at every pair of operands of its types: a comparison or a
    /// Boolean operation. Every other operation counts as partial, so one added later does too.
    /// A program computes a partial operation in the right operand of `and` or `or` only where the
    /// left operand leaves the result open (`src/ccl/design/optimization.md`, "`and` and `or` in a
    /// program").
    pub fn is_total(self) -> bool {
        matches!(self, BinOpKind::Compare(_) | BinOpKind::BoolLogic(_))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithmeticKind {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Pow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CompareKind {
    Equals,
    NotEquals,
    Less,
    LessOrEq,
    Greater,
    GreaterOrEq,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LogicKind {
    And,
    Nand,
    Or,
    Nor,
    Xor,
    Xnor,
}

/// Append `f(l[i], r[i])` for equal-length operands. The caller clears unwanted rows in `out`
/// and may reserve capacity. Two constants require one call to `f`, or none at zero length.
#[inline]
fn zip_views<A, B, R: Clone>(
    l: View<'_, A>,
    r: View<'_, B>,
    out: &mut Vec<R>,
    mut f: impl FnMut(&A, &B) -> R,
) {
    debug_assert_eq!(l.len(), r.len(), "the operands have one length");
    match (l, r) {
        (View::Slice(l), View::Slice(r)) => out.extend(l.iter().zip(r).map(|(a, b)| f(a, b))),
        (View::Slice(l), View::Constant { value, .. }) => {
            out.extend(l.iter().map(|a| f(a, value)));
        }
        (View::Constant { value, .. }, View::Slice(r)) => {
            out.extend(r.iter().map(|b| f(value, b)));
        }
        (View::Constant { value: a, len }, View::Constant { value: b, .. }) => {
            // A repeat of length 0 combines nothing, so `f` is not applied: a division by a
            // constant zero over no rows does not fault.
            if len > 0 {
                out.extend(repeat_n(f(a, b), len));
            }
        }
        (View::Selected { values, positions }, View::Constant { value, .. }) => {
            out.extend(positions.iter().map(|&p| f(&values[p], value)));
        }
        (View::Constant { value, .. }, View::Selected { values, positions }) => {
            out.extend(positions.iter().map(|&p| f(value, &values[p])));
        }
        (View::Selected { values, positions }, View::Slice(r)) => {
            out.extend(positions.iter().zip(r).map(|(&p, b)| f(&values[p], b)));
        }
        (View::Slice(l), View::Selected { values, positions }) => {
            out.extend(l.iter().zip(positions).map(|(a, &p)| f(a, &values[p])));
        }
        (
            View::Selected {
                values: lv,
                positions: lp,
            },
            View::Selected {
                values: rv,
                positions: rp,
            },
        ) => {
            out.extend(lp.iter().zip(rp).map(|(&a, &b)| f(&lv[a], &rv[b])));
        }
    }
}

/// Run `fill`, which appends machine integers to `out` and sets the flag it is handed where one
/// overflowed. Answers `false`, leaving `out` as it was, where any did, and the caller then
/// computes the rows again as [`Int`]s. One flag covers the whole column, so `fill`'s loop has no
/// early exit and each row costs a machine operation and an `or`.
pub(crate) fn flagged(out: &mut Vec<i64>, fill: impl FnOnce(&mut Vec<i64>, &mut bool)) -> bool {
    let start = out.len();
    let mut overflow = false;
    fill(out, &mut overflow);
    if overflow {
        out.truncate(start);
    }
    !overflow
}

/// [`flagged`] over two views: `f` answers each row's machine integer and whether it overflowed.
fn zip_flagged<A, B>(
    l: View<'_, A>,
    r: View<'_, B>,
    out: &mut Vec<i64>,
    f: impl Fn(&A, &B) -> (i64, bool),
) -> bool {
    flagged(out, |out, overflow| {
        zip_views(l, r, out, |a, b| {
            let (v, o) = f(a, b);
            *overflow |= o;
            v
        })
    })
}

/// A checked machine result as [`zip_flagged`] reads one.
fn overflowing(result: Option<i64>) -> (i64, bool) {
    result.map_or((0, true), |v| (v, false))
}

/// `Int` arithmetic on two views of `i64`s by machine arithmetic: the fast path, which every
/// column of `Int`s inside `i64` takes. Answers `false`, leaving `out` as it was, where some
/// result lies outside `i64` ([`flagged`]); the caller then computes the column with
/// [`zip_big_arithmetic`].
///
/// # Panics
///
/// On a zero divisor.
pub(crate) fn zip_int_arithmetic(
    op: ArithmeticKind,
    l: View<'_, i64>,
    r: View<'_, i64>,
    out: &mut Vec<i64>,
) -> bool {
    match op {
        ArithmeticKind::Add => zip_flagged(l, r, out, |a, b| a.overflowing_add(*b)),
        ArithmeticKind::Sub => zip_flagged(l, r, out, |a, b| a.overflowing_sub(*b)),
        ArithmeticKind::Mul => zip_flagged(l, r, out, |a, b| a.overflowing_mul(*b)),
        ArithmeticKind::FloorDiv => {
            zip_flagged(l, r, out, |a, b| overflowing(checked_floor_div(*a, *b)))
        }
        ArithmeticKind::Pow => zip_flagged(l, r, out, |&a, &b| {
            let exponent = u64::try_from(b).expect("an integer exponent is non-negative");
            overflowing(checked_pow(a, exponent))
        }),
    }
}

/// An operand of an exact `Int` kernel: a machine integer, read as an [`Int`] without allocating,
/// or an [`Int`]. The kernels read a view of either column form in place, including a column
/// whose buffer holds exact integers.
pub(crate) trait IntOperand {
    fn with_int<R>(&self, f: impl FnOnce(&Int) -> R) -> R;
}

impl IntOperand for i64 {
    fn with_int<R>(&self, f: impl FnOnce(&Int) -> R) -> R {
        f(&Int::small(*self))
    }
}

impl IntOperand for Int {
    fn with_int<R>(&self, f: impl FnOnce(&Int) -> R) -> R {
        f(self)
    }
}

/// `f` over two operands of either form.
fn exact<A: IntOperand, B: IntOperand, R>(f: impl Fn(&Int, &Int) -> R) -> impl Fn(&A, &B) -> R {
    move |a, b| a.with_int(|a| b.with_int(|b| f(a, b)))
}

/// `Int` arithmetic at every size ([`crate::int`]): the slow path, for a column some operand or
/// result of which lies outside `i64`. Either operand may be a view of machine integers.
///
/// # Panics
///
/// On a zero divisor, and on a `**` whose result could not be held ([`Int::pow`]).
pub(crate) fn zip_big_arithmetic<A: IntOperand, B: IntOperand>(
    op: ArithmeticKind,
    l: View<'_, A>,
    r: View<'_, B>,
    out: &mut Vec<Int>,
) {
    match op {
        ArithmeticKind::Add => zip_views(l, r, out, exact(|a, b| a + b)),
        ArithmeticKind::Sub => zip_views(l, r, out, exact(|a, b| a - b)),
        ArithmeticKind::Mul => zip_views(l, r, out, exact(|a, b| a * b)),
        ArithmeticKind::FloorDiv => zip_views(l, r, out, exact(Int::floor_div)),
        ArithmeticKind::Pow => zip_views(l, r, out, exact(Int::pow)),
    }
}

/// `UInt` arithmetic other than `-`, whose difference is an `Int` ([`zip_uint_difference`]).
///
/// # Panics
///
/// On a zero divisor, and on a result above `u64::MAX`. `UInt` is 64-bit, and its overflow is
/// not defined (`docs/chl-spec.md`, "Partiality is not yet defined \[Open\]"), so a result past
/// it fails rather than wrapping to a wrong value.
pub(crate) fn zip_uint_arithmetic(
    op: ArithmeticKind,
    l: View<'_, u64>,
    r: View<'_, u64>,
    out: &mut Vec<u64>,
) {
    let overflow = |what: &str| -> u64 { panic!("`UInt` overflow: {what} above u64::MAX") };
    match op {
        ArithmeticKind::Add => zip_views(l, r, out, |a, b| {
            a.checked_add(*b).unwrap_or_else(|| overflow("a sum"))
        }),
        ArithmeticKind::Mul => zip_views(l, r, out, |a, b| {
            a.checked_mul(*b).unwrap_or_else(|| overflow("a product"))
        }),
        ArithmeticKind::FloorDiv => zip_views(l, r, out, |a, b| a / b),
        ArithmeticKind::Pow => zip_views(l, r, out, |a, b| {
            u32::try_from(*b)
                .ok()
                .and_then(|e| a.checked_pow(e))
                .unwrap_or_else(|| match a {
                    0 | 1 if *b > 0 => *a,
                    _ => overflow("a power"),
                })
        }),
        ArithmeticKind::Sub => unreachable!(
            "`UInt - UInt` is an `Int` (`std.cambra`'s `Subtractable(UInt, UInt)`), computed by \
             `zip_uint_difference`"
        ),
    }
}

/// `l - r` over `UInt` operands, as an `Int`: the difference of two naturals is any integer.
///
/// The fast path, as [`zip_int_arithmetic`]'s: answers `false`, leaving `out` as it was, where
/// some difference lies outside `i64` ([`flagged`]), and the caller then computes the column with
/// [`zip_big_uint_difference`].
pub(crate) fn zip_uint_difference(l: View<'_, u64>, r: View<'_, u64>, out: &mut Vec<i64>) -> bool {
    zip_flagged(l, r, out, |a, b| {
        let (v, borrowed) = a.overflowing_sub(*b);
        // The wrapped difference read as signed is the true one exactly when the true one lies
        // inside `i64`: below `2^63` when `a >= b`, at or above `-2^63` when `a < b`.
        let v = v.cast_signed();
        (v, borrowed != (v < 0))
    })
}

/// [`zip_uint_difference`] at every size: the slow path.
pub(crate) fn zip_big_uint_difference(l: View<'_, u64>, r: View<'_, u64>, out: &mut Vec<Int>) {
    zip_views(l, r, out, |a, b| Int::from(*a) - Int::from(*b))
}

pub(crate) fn zip_concat(l: View<'_, SmolStr>, r: View<'_, SmolStr>, out: &mut Vec<SmolStr>) {
    zip_views(l, r, out, |a, b| {
        let mut builder = SmolStrBuilder::new();
        builder.push_str(a);
        builder.push_str(b);
        builder.finish()
    });
}

/// A comparison of two views, whose element types may differ where they compare by value: a view
/// of machine integers against one of [`Int`]s.
pub(crate) fn zip_compare<A: PartialOrd<B>, B>(
    op: CompareKind,
    l: View<'_, A>,
    r: View<'_, B>,
    out: &mut Vec<bool>,
) {
    match op {
        CompareKind::Equals => zip_views(l, r, out, |a, b| a == b),
        CompareKind::NotEquals => zip_views(l, r, out, |a, b| a != b),
        CompareKind::Less => zip_views(l, r, out, |a, b| a < b),
        CompareKind::LessOrEq => zip_views(l, r, out, |a, b| a <= b),
        CompareKind::Greater => zip_views(l, r, out, |a, b| a > b),
        CompareKind::GreaterOrEq => zip_views(l, r, out, |a, b| a >= b),
    }
}

pub(crate) fn zip_bool_compare(
    op: CompareKind,
    l: View<'_, bool>,
    r: View<'_, bool>,
    out: &mut Vec<bool>,
) {
    // Boolean ordering: false < true.
    match op {
        CompareKind::Equals => zip_views(l, r, out, |&a, &b| a == b),
        CompareKind::NotEquals => zip_views(l, r, out, |&a, &b| a != b),
        CompareKind::Less => zip_views(l, r, out, |&a, &b| !a & b),
        CompareKind::LessOrEq => zip_views(l, r, out, |&a, &b| a <= b),
        CompareKind::Greater => zip_views(l, r, out, |&a, &b| a & !b),
        CompareKind::GreaterOrEq => zip_views(l, r, out, |&a, &b| a >= b),
    }
}

pub(crate) fn zip_bool_logic(
    op: LogicKind,
    l: View<'_, bool>,
    r: View<'_, bool>,
    out: &mut Vec<bool>,
) {
    match op {
        LogicKind::And => zip_views(l, r, out, |&a, &b| a & b),
        LogicKind::Nand => zip_views(l, r, out, |&a, &b| !(a & b)),
        LogicKind::Or => zip_views(l, r, out, |&a, &b| a | b),
        LogicKind::Nor => zip_views(l, r, out, |&a, &b| !(a | b)),
        LogicKind::Xor => zip_views(l, r, out, |&a, &b| a ^ b),
        LogicKind::Xnor => zip_views(l, r, out, |&a, &b| a == b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The fast kernel's answer, or `None` where it reports a result outside `i64`.
    fn fast(op: ArithmeticKind, l: &[i64], r: &[i64]) -> Option<Vec<i64>> {
        let mut out = Vec::new();
        zip_int_arithmetic(op, View::Slice(l), View::Slice(r), &mut out).then_some(out)
    }

    /// The exact kernel's answer over the same operands as [`Int`]s.
    fn big(op: ArithmeticKind, l: &[i64], r: &[i64]) -> Vec<Int> {
        let (l, r): (Vec<Int>, Vec<Int>) = (
            l.iter().map(|&v| Int::small(v)).collect(),
            r.iter().map(|&v| Int::small(v)).collect(),
        );
        let mut out = Vec::new();
        zip_big_arithmetic(op, View::Slice(&l), View::Slice(&r), &mut out);
        out
    }

    /// Every pairing of a selection with a slice, a repeated value or another selection gives the
    /// result the same values give as slices.
    #[test]
    fn a_selection_combines_with_every_view() {
        let left = [10_i64, 20, 30, 40];
        let right = [1_i64, 2, 3, 4];
        let (lp, rp) = ([3, 1, 0], [0, 2, 3]);
        let lsel = View::Selected {
            values: &left,
            positions: &lp,
        };
        let rsel = View::Selected {
            values: &right,
            positions: &rp,
        };
        let (lflat, rflat) = ([40_i64, 20, 10], [1_i64, 3, 4]);
        let sub = |l: View<'_, i64>, r: View<'_, i64>| {
            let mut out = Vec::new();
            assert!(zip_int_arithmetic(ArithmeticKind::Sub, l, r, &mut out));
            out
        };
        let want = |l: &[i64], r: &[i64]| l.iter().zip(r).map(|(a, b)| a - b).collect::<Vec<_>>();
        assert_eq!(sub(lsel, rsel), want(&lflat, &rflat));
        assert_eq!(sub(lsel, View::Slice(&rflat)), want(&lflat, &rflat));
        assert_eq!(sub(View::Slice(&lflat), rsel), want(&lflat, &rflat));
        assert_eq!(sub(lsel, View::repeated(&2, 3)), want(&lflat, &[2; 3]));
        assert_eq!(sub(View::repeated(&2, 3), rsel), want(&[2; 3], &rflat));
    }

    /// One result outside `i64` makes the fast kernel report the column, and it leaves `out` as
    /// it found it, so the caller recomputes every row.
    #[test]
    fn the_fast_kernel_reports_a_result_outside_i64() {
        use ArithmeticKind::*;
        for (op, l, r) in [
            (Add, i64::MAX, 1),
            (Sub, i64::MIN, 1),
            (Mul, i64::MAX, 2),
            (FloorDiv, i64::MIN, -1),
            (Pow, 2, 63),
            (Pow, 3, i64::from(u32::MAX) + 1),
        ] {
            let mut out = vec![7];
            let fits = zip_int_arithmetic(op, View::Slice(&[1, l]), View::Slice(&[1, r]), &mut out);
            assert!(!fits, "{op:?} {l} {r}");
            assert_eq!(out, [7], "{op:?} {l} {r}");
        }
    }

    /// A sum, difference, product, quotient or power past `i64` is the exact integer, and one
    /// back inside `i64` is held inline again.
    #[test]
    fn int_arithmetic_is_exact_past_i64() {
        let wide = Int::from;
        assert_eq!(
            big(ArithmeticKind::Add, &[i64::MAX, i64::MIN], &[1, -1]),
            [
                wide(i128::from(i64::MAX) + 1),
                wide(i128::from(i64::MIN) - 1)
            ]
        );
        let square = wide(i128::from(i64::MAX) * i128::from(i64::MAX));
        assert_eq!(
            big(ArithmeticKind::Mul, &[i64::MAX], &[i64::MAX]),
            std::slice::from_ref(&square)
        );
        let mut out = Vec::new();
        zip_big_arithmetic(
            ArithmeticKind::Sub,
            View::repeated(&square, 1),
            View::repeated(&square, 1),
            &mut out,
        );
        assert_eq!(out[0].to_i64(), Some(0));
        assert_eq!(
            big(ArithmeticKind::Pow, &[2, -3], &[100, 41]),
            [wide(1 << 100), wide(-(3_i128.pow(41)))]
        );
        assert_eq!(
            big(ArithmeticKind::FloorDiv, &[i64::MIN], &[-1]),
            [wide(1_i128 << 63)]
        );
    }

    /// Wherever the fast kernel answers, the exact one gives the same integers.
    #[test]
    fn the_fast_kernel_agrees_with_the_exact_one() {
        use ArithmeticKind::*;
        let samples = [
            i64::MIN,
            i64::MIN + 1,
            -(1 << 32),
            -7,
            -2,
            -1,
            0,
            1,
            2,
            3,
            7,
            1 << 31,
            1 << 32,
            i64::MAX - 1,
            i64::MAX,
        ];
        let (mut l, mut r) = (Vec::new(), Vec::new());
        for &a in &samples {
            for &b in &samples {
                l.push(a);
                r.push(b);
            }
        }
        for op in [Add, Sub, Mul] {
            for (a, b) in l.iter().zip(&r) {
                if let Some(fast) = fast(op, &[*a], &[*b]) {
                    assert_eq!(
                        big(op, &[*a], &[*b]),
                        [Int::small(fast[0])],
                        "{op:?} {a} {b}"
                    );
                }
            }
        }
        for (a, b) in l.iter().zip(&r).filter(|(_, b)| **b != 0) {
            if let Some(fast) = fast(FloorDiv, &[*a], &[*b]) {
                assert_eq!(
                    big(FloorDiv, &[*a], &[*b]),
                    [Int::small(fast[0])],
                    "{a} // {b}"
                );
            }
        }
        for a in [-3, -2, -1, 0, 1, 2, 3, 7] {
            for e in 0..70 {
                if let Some(fast) = fast(Pow, &[a], &[e]) {
                    assert_eq!(big(Pow, &[a], &[e]), [Int::small(fast[0])], "{a} ** {e}");
                }
            }
        }
    }

    #[test]
    fn floor_division_signed_boundaries() {
        let cases = [
            (7, 2, 3),
            (-7, 2, -4),
            (7, -2, -4),
            (-7, -2, 3),
            (6, -2, -3),
            (-6, 2, -3),
            (-6, -2, 3),
            (0, 2, 0),
            (0, -2, 0),
            (i64::MIN, 1, i64::MIN),
            (i64::MIN, 3, -3_074_457_345_618_258_603),
            (i64::MIN, i64::MIN, 1),
            (i64::MIN, i64::MAX, -2),
            (i64::MAX, i64::MIN, -1),
            (i64::MAX, -1, -i64::MAX),
            (1, i64::MIN, -1),
            (-1, i64::MIN, 0),
        ];
        let left: Vec<i64> = cases.iter().map(|&(a, _, _)| a).collect();
        let right: Vec<i64> = cases.iter().map(|&(_, b, _)| b).collect();
        let expected: Vec<i64> = cases.iter().map(|&(_, _, q)| q).collect();
        assert_eq!(
            fast(ArithmeticKind::FloorDiv, &left, &right),
            Some(expected)
        );
    }

    #[test]
    fn floor_division_satisfies_floor_bounds() {
        for a in -128_i64..=127 {
            for b in -128_i64..=127 {
                if b == 0 {
                    continue;
                }
                let q = fast(ArithmeticKind::FloorDiv, &[a], &[b]).expect("a small quotient")[0];
                let (a, b, q) = (i128::from(a), i128::from(b), i128::from(q));
                if b > 0 {
                    assert!(q * b <= a && a < (q + 1) * b, "{a} // {b} = {q}");
                } else {
                    assert!(q * b >= a && a > (q + 1) * b, "{a} // {b} = {q}");
                }
            }
        }
    }

    #[test]
    fn floor_division_unsigned() {
        let mut out = Vec::new();
        zip_uint_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[0_u64, 7, u64::MAX]),
            View::Slice(&[2, 2, 1]),
            &mut out,
        );
        assert_eq!(out, [0, 3, u64::MAX]);
    }

    /// The difference of two `UInt`s is an `Int`, negative where the right is larger: machine
    /// integers while every difference fits, and exact otherwise.
    #[test]
    fn a_uint_difference_is_an_int() {
        let mut small = Vec::new();
        assert!(zip_uint_difference(
            View::Slice(&[3_u64, 10, 1 << 63]),
            View::Slice(&[5, 4, 1]),
            &mut small,
        ));
        assert_eq!(small, [-2, 6, i64::MAX]);
        let (l, r) = ([3_u64, 0, u64::MAX], [5, u64::MAX, 0]);
        let mut out = vec![9];
        assert!(!zip_uint_difference(
            View::Slice(&l),
            View::Slice(&r),
            &mut out
        ));
        assert_eq!(out, [9]);
        let mut exact = Vec::new();
        zip_big_uint_difference(View::Slice(&l), View::Slice(&r), &mut exact);
        assert_eq!(
            exact,
            [Int::small(-2), -Int::from(u64::MAX), Int::from(u64::MAX)]
        );
    }

    #[test]
    #[should_panic(expected = "`UInt` overflow: a sum above u64::MAX")]
    fn a_uint_sum_past_u64_panics() {
        zip_uint_arithmetic(
            ArithmeticKind::Add,
            View::Slice(&[u64::MAX]),
            View::Slice(&[1]),
            &mut Vec::new(),
        );
    }

    #[test]
    #[should_panic(expected = "divide by zero")]
    fn floor_division_zero_divisor_panics() {
        fast(ArithmeticKind::FloorDiv, &[1], &[0]);
    }

    #[test]
    #[should_panic(expected = "divide by zero")]
    fn exact_floor_division_zero_divisor_panics() {
        big(ArithmeticKind::FloorDiv, &[1], &[0]);
    }

    #[test]
    #[should_panic(expected = "divide by zero")]
    fn floor_division_unsigned_zero_divisor_panics() {
        zip_uint_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[1_u64]),
            View::Slice(&[0]),
            &mut Vec::new(),
        );
    }
}
