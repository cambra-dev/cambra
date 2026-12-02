//! Binary scalar kernels shared by runtime evaluation and constant folding.
//!
//! `crate::interpreter::binop` dispatches columns to these kernels;
//! `crate::ccl::planning::const_fold` uses them on one-element operands.
//!
//! Kernels and operator enums live outside the interpreter so CCL does not depend on it.
//! `src/ccl/ops.rs` converts CCL's binary operator enum into [`BinOpKind`].

use std::iter::repeat_n;
use std::ops::{AddAssign, MulAssign, SubAssign};

use smol_str::{SmolStr, SmolStrBuilder};

use crate::view::View;

/// Kinds of binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOpKind {
    Arithmetic(ArithmeticKind),
    BoolLogic(LogicKind),
    Concat,
    Compare(CompareKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithmeticKind {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Pow,
}

/// Integer division rounding toward negative infinity.
pub(crate) trait IntFloorDiv: Copy {
    fn floor_div(self, divisor: Self) -> Self;
}

impl IntFloorDiv for i64 {
    fn floor_div(self, divisor: Self) -> Self {
        let quotient = self / divisor;
        if self % divisor != 0 && (self < 0) != (divisor < 0) {
            // A nonzero remainder excludes an exact MIN quotient, so subtraction cannot overflow.
            quotient - 1
        } else {
            quotient
        }
    }
}

impl IntFloorDiv for u64 {
    fn floor_div(self, divisor: Self) -> Self {
        self / divisor
    }
}

/// Integer exponentiation, the scalar behind [`ArithmeticKind::Pow`].
///
/// A separate trait because `**` has no `*Assign` operator to bound
/// [`zip_arithmetic`]'s element type by. The exponent is non-negative by typing, so the
/// two element types differ only in whether that has to be stated: `u64` has no negative
/// value to exclude.
pub(crate) trait IntPow: Copy {
    /// The multiplicative identity, which seeds [`Self::raised`] and is what
    /// `a ** 0` yields for every `a`.
    const ONE: Self;

    fn mul_wrapping(self, rhs: Self) -> Self;

    /// `self` raised to a non-negative `exponent`, by squaring, so the cost is
    /// logarithmic in `exponent`.
    ///
    /// Wrapping, so both profiles answer the same. The release profile sets no
    /// `overflow-checks`, and a plain `*` therefore panics on `2 ** 64` in debug and
    /// answers `0` in release. `zip_arithmetic`'s `+`, `-`, and `*` still use plain
    /// operators and retain that profile-dependent overflow behavior, tracked in the vault
    /// issue `interpreter-integer-arithmetic-divergences`. Integer division
    /// panics on zero divisors and on `i64::MIN // -1` in both profiles.
    fn raised(mut self, mut exponent: u64) -> Self {
        let mut acc = Self::ONE;
        while exponent > 0 {
            if exponent & 1 == 1 {
                acc = acc.mul_wrapping(self);
            }
            exponent >>= 1;
            if exponent > 0 {
                self = self.mul_wrapping(self);
            }
        }
        acc
    }

    fn int_pow(self, exponent: Self) -> Self;
}

impl IntPow for i64 {
    const ONE: Self = 1;

    fn mul_wrapping(self, rhs: Self) -> Self {
        i64::wrapping_mul(self, rhs)
    }

    fn int_pow(self, exponent: Self) -> Self {
        // The exponent is non-negative: `**` states `{Int | __elem >= 0}` of it
        // (`src/ccl/lower/exprs.rs`'s `pow_with_checked_exponent`), so a negative one is a
        // type error and never arrives. Asserted in every profile rather than in debug
        // alone: `unsigned_abs` would turn a negative exponent into a large positive one
        // and answer, so proceeding past this is a wrong number rather than a crash.
        assert!(exponent >= 0, "`**` states a non-negative exponent");
        self.raised(exponent.unsigned_abs())
    }
}

impl IntPow for u64 {
    const ONE: Self = 1;

    fn mul_wrapping(self, rhs: Self) -> Self {
        u64::wrapping_mul(self, rhs)
    }

    fn int_pow(self, exponent: Self) -> Self {
        self.raised(exponent)
    }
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
    StrictAnd,
    Nand,
    Or,
    StrictOr,
    Nor,
    Xor,
    Xnor,
}

/// Append `f(l[i], r[i])` for equal-length operands. The caller clears unwanted rows in `out`
/// and may reserve capacity. Two constants require one call to `f`, or none at zero length.
#[inline]
fn zip_views<T, R: Clone>(
    l: View<'_, T>,
    r: View<'_, T>,
    out: &mut Vec<R>,
    f: impl Fn(&T, &T) -> R,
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

pub(crate) fn zip_arithmetic<
    T: IntPow + IntFloorDiv + AddAssign<T> + SubAssign<T> + MulAssign<T>,
>(
    op: ArithmeticKind,
    l: View<'_, T>,
    r: View<'_, T>,
    out: &mut Vec<T>,
) {
    match op {
        ArithmeticKind::Add => zip_views(l, r, out, |&a, &b| {
            let mut x = a;
            x += b;
            x
        }),
        ArithmeticKind::Sub => zip_views(l, r, out, |&a, &b| {
            let mut x = a;
            x -= b;
            x
        }),
        ArithmeticKind::Mul => zip_views(l, r, out, |&a, &b| {
            let mut x = a;
            x *= b;
            x
        }),
        ArithmeticKind::FloorDiv => zip_views(l, r, out, |&a, &b| a.floor_div(b)),
        ArithmeticKind::Pow => zip_views(l, r, out, |&a, &b| a.int_pow(b)),
    }
}

pub(crate) fn zip_concat(l: View<'_, SmolStr>, r: View<'_, SmolStr>, out: &mut Vec<SmolStr>) {
    zip_views(l, r, out, |a, b| {
        let mut builder = SmolStrBuilder::new();
        builder.push_str(a);
        builder.push_str(b);
        builder.finish()
    });
}

pub(crate) fn zip_compare<T: PartialEq + PartialOrd>(
    op: CompareKind,
    l: View<'_, T>,
    r: View<'_, T>,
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
        LogicKind::And | LogicKind::StrictAnd => zip_views(l, r, out, |&a, &b| a & b),
        LogicKind::Nand => zip_views(l, r, out, |&a, &b| !(a & b)),
        LogicKind::Or | LogicKind::StrictOr => zip_views(l, r, out, |&a, &b| a | b),
        LogicKind::Nor => zip_views(l, r, out, |&a, &b| !(a | b)),
        LogicKind::Xor => zip_views(l, r, out, |&a, &b| a ^ b),
        LogicKind::Xnor => zip_views(l, r, out, |&a, &b| a == b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let two = 2;
        let sum = |l: View<'_, i64>, r: View<'_, i64>| {
            let mut out = Vec::new();
            zip_arithmetic(ArithmeticKind::Sub, l, r, &mut out);
            out
        };
        let want = |l: &[i64], r: &[i64]| l.iter().zip(r).map(|(a, b)| a - b).collect::<Vec<_>>();
        assert_eq!(sum(lsel, rsel), want(&lflat, &rflat));
        assert_eq!(sum(lsel, View::Slice(&rflat)), want(&lflat, &rflat));
        assert_eq!(sum(View::Slice(&lflat), rsel), want(&lflat, &rflat));
        assert_eq!(sum(lsel, View::repeated(&two, 3)), want(&lflat, &[2; 3]));
        assert_eq!(sum(View::repeated(&two, 3), rsel), want(&[2; 3], &rflat));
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
        let right: Vec<_> = cases.iter().map(|&(_, b, _)| b).collect();
        let expected: Vec<_> = cases.iter().map(|&(_, _, q)| q).collect();
        let mut out = Vec::new();
        zip_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&left),
            View::Slice(&right),
            &mut out,
        );
        assert_eq!(out, expected);
    }

    #[test]
    fn floor_division_satisfies_floor_bounds() {
        for a in -128_i64..=127 {
            for b in -128_i64..=127 {
                if b == 0 {
                    continue;
                }
                let q = i128::from(a.floor_div(b));
                let (a, b) = (i128::from(a), i128::from(b));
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
        zip_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[0_u64, 7, u64::MAX]),
            View::Slice(&[2, 2, 1]),
            &mut out,
        );
        assert_eq!(out, [0, 3, u64::MAX]);
    }

    #[test]
    #[should_panic(expected = "divide by zero")]
    fn floor_division_zero_divisor_panics() {
        zip_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[1_i64]),
            View::Slice(&[0]),
            &mut Vec::new(),
        );
    }

    #[test]
    #[should_panic(expected = "divide by zero")]
    fn floor_division_unsigned_zero_divisor_panics() {
        zip_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[1_u64]),
            View::Slice(&[0]),
            &mut Vec::new(),
        );
    }

    #[test]
    #[should_panic(expected = "divide with overflow")]
    fn floor_division_unrepresentable_quotient_panics() {
        zip_arithmetic(
            ArithmeticKind::FloorDiv,
            View::Slice(&[i64::MIN]),
            View::Slice(&[-1]),
            &mut Vec::new(),
        );
    }
}
