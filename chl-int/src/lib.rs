//! [`Int`], the representation of CHL's `Int`: an integer of any size.
//!
//! CHL's `Int` is unbounded. The SMT encoding of refinements already reads it that way
//! (`src/ccl/infer/solver/smt.rs` states `+` and `-` as exact integer arithmetic, and `^+`
//! refines its result by the exact sum), so a runtime that wrapped at 64 bits would answer
//! values the types say it cannot.
//!
//! An `Int` holds an `i64` inline and moves to a shared heap [`BigInt`] only for a value outside
//! `i64`, as a `SmolStr` holds a short string inline. Arithmetic on two inline values is the
//! checked machine operation, and only an overflow takes the heap path. The representation is
//! canonical: a value `i64` holds is always inline, so equality and hashing compare
//! representations.
//!
//! Nothing converts an `Int` to a machine integer silently. [`Int::to_i64`] answers `None` outside
//! `i64`, and [`Int::saturating_i64`] clamps to `i64`'s ends, which is exact only for a consumer
//! whose answer stops changing inside `i64`, such as a position clamped to a string length.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::iter::Sum;
use std::ops::{Add, AddAssign, Mul, Neg, Sub};
use std::str::FromStr;
use std::sync::Arc;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive};

/// An integer of any size. See the [module documentation](self).
#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(from = "Repr")]
pub struct Int(Repr);

// Normalize a decoded big value through the same constructor as arithmetic.
// Equality and hashing require every value that fits in i64 to be inline.
impl From<Repr> for Int {
    fn from(value: Repr) -> Self {
        match value {
            Repr::Small(n) => Self::small(n),
            Repr::Big(n) => Self::from_big(Arc::unwrap_or_clone(n)),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
enum Repr {
    Small(i64),
    /// A value outside `i64`, never one `Small` could hold.
    Big(Arc<BigInt>),
}

impl Default for Int {
    fn default() -> Self {
        Int::ZERO
    }
}

impl Int {
    pub const ZERO: Int = Int::small(0);
    pub const ONE: Int = Int::small(1);

    /// The `Int` equal to `n`.
    pub const fn small(n: i64) -> Int {
        Int(Repr::Small(n))
    }

    /// The `Int` that `bytes` write as an unsigned big-endian integer; no bytes write `0`.
    pub fn from_unsigned_be_bytes(bytes: &[u8]) -> Int {
        Int::from_big(BigInt::from_bytes_be(num_bigint::Sign::Plus, bytes))
    }

    fn from_big(n: BigInt) -> Int {
        match n.to_i64() {
            Some(small) => Int::small(small),
            None => Int(Repr::Big(Arc::new(n))),
        }
    }

    fn to_big(&self) -> Cow<'_, BigInt> {
        match &self.0 {
            Repr::Small(n) => Cow::Owned(BigInt::from(*n)),
            Repr::Big(n) => Cow::Borrowed(n),
        }
    }

    /// The `i64` equal to this value, or `None` where it is outside `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        self.as_i64().copied()
    }

    /// The number of bits of the magnitude: `0` for zero, and `64` for `i64::MIN`.
    pub fn bits(&self) -> u64 {
        match &self.0 {
            Repr::Small(n) => u64::from(u64::BITS - n.unsigned_abs().leading_zeros()),
            Repr::Big(n) => n.bits(),
        }
    }

    /// The `i64` this value holds inline, or `None` where it is outside `i64`: [`Int::to_i64`]
    /// by reference, for a view of machine integers to read in place.
    pub fn as_i64(&self) -> Option<&i64> {
        match &self.0 {
            Repr::Small(n) => Some(n),
            Repr::Big(_) => None,
        }
    }

    /// The `u64` equal to this value, or `None` where it is negative or above `u64::MAX`.
    pub fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            Repr::Small(n) => u64::try_from(*n).ok(),
            Repr::Big(n) => n.to_u64(),
        }
    }

    /// This value clamped to `i64`: `i64::MIN` below it, `i64::MAX` above it.
    ///
    /// Exact for a consumer whose answer is the same at every value beyond some bound inside
    /// `i64` (see the [module documentation](self)), and a silent change of value for any other.
    pub fn saturating_i64(&self) -> i64 {
        match &self.0 {
            Repr::Small(n) => *n,
            Repr::Big(n) if n.is_negative() => i64::MIN,
            Repr::Big(_) => i64::MAX,
        }
    }

    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Repr::Small(n) => *n < 0,
            Repr::Big(n) => n.is_negative(),
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    /// The absolute value. Total: `abs(i64::MIN)` is `2**63`.
    pub fn abs(&self) -> Int {
        match &self.0 {
            Repr::Small(n) => match n.checked_abs() {
                Some(a) => Int::small(a),
                None => Int::from_big(BigInt::from(*n).abs()),
            },
            Repr::Big(n) => Int::from_big(n.abs()),
        }
    }

    /// Division rounded toward negative infinity: `-7 // 3` is `-3`.
    ///
    /// # Panics
    ///
    /// On a zero divisor, which has no quotient: division by zero is partial in CHL (spec,
    /// "Partiality is not yet defined").
    pub fn floor_div(&self, divisor: &Int) -> Int {
        assert!(!divisor.is_zero(), "attempt to divide by zero");
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &divisor.0)
            && let Some(q) = checked_floor_div(*a, *b)
        {
            return Int::small(q);
        }
        Int::from_big(Integer::div_floor(&*self.to_big(), &*divisor.to_big()))
    }

    /// The remainder of [`Int::floor_div`], which takes the divisor's sign: `-7 mod 3` is `2`.
    ///
    /// # Panics
    ///
    /// On a zero divisor, as [`Int::floor_div`] does.
    pub fn floor_mod(&self, divisor: &Int) -> Int {
        assert!(
            !divisor.is_zero(),
            "attempt to calculate the remainder with a divisor of zero"
        );
        match (&self.0, &divisor.0) {
            // Every remainder of two `i64`s is one, but the machine remainder overflows on
            // `i64::MIN mod -1`, which is zero as every remainder by `-1` is.
            (Repr::Small(_), Repr::Small(-1)) => Int::ZERO,
            (Repr::Small(a), Repr::Small(b)) => Int::small(Integer::mod_floor(a, b)),
            _ => Int::from_big(Integer::mod_floor(&*self.to_big(), &*divisor.to_big())),
        }
    }

    /// This value raised to `exponent`, which is non-negative by typing (`**` states
    /// `{Int where _ >= 0}` of its exponent). `x ** 0` is `1` for every `x`.
    ///
    /// # Panics
    ///
    /// On a negative exponent, and where the result could not be held: an exponent above
    /// `u32::MAX` with a base other than `-1`, `0` or `1` gives a result of more than four
    /// billion bits. That is running out of memory, a resource limit rather than a value.
    pub fn pow(&self, exponent: &Int) -> Int {
        assert!(
            !exponent.is_negative(),
            "a negative exponent: {self} ** {exponent}"
        );
        if let Repr::Small(base) = self.0 {
            if let Some(e) = exponent.to_u64() {
                if let Some(p) = checked_pow(base, e) {
                    return Int::small(p);
                }
            } else {
                match base {
                    0 => return Int::ZERO,
                    1 => return Int::ONE,
                    -1 => {
                        return Int::small(if exponent.floor_mod(&Int::small(2)).is_zero() {
                            1
                        } else {
                            -1
                        });
                    }
                    _ => {}
                }
            }
        }
        let e = exponent
            .to_u64()
            .and_then(|e| u32::try_from(e).ok())
            .unwrap_or_else(|| panic!("an `Int` too large to hold: {self} ** {exponent}"));
        Int::from_big(num_traits::Pow::pow(&*self.to_big(), e))
    }
}

/// The power as a machine integer where it fits.
#[inline]
pub fn checked_pow(base: i64, exponent: u64) -> Option<i64> {
    match (base, exponent) {
        (_, 0) => Some(1),
        (0 | 1, _) => Some(base),
        (-1, _) => Some(if exponent & 1 == 0 { 1 } else { -1 }),
        _ => base.checked_pow(u32::try_from(exponent).ok()?),
    }
}

/// `a // b`, rounded toward negative infinity, or `None` for `i64::MIN // -1`: `2^63`, the one
/// quotient of two `i64`s outside `i64`. The machine-integer case of [`Int::floor_div`], which
/// the column kernel computes too.
///
/// # Panics
///
/// On a zero divisor.
#[inline]
pub fn checked_floor_div(a: i64, b: i64) -> Option<i64> {
    assert!(b != 0, "attempt to divide by zero");
    (a != i64::MIN || b != -1).then(|| Integer::div_floor(&a, &b))
}

impl Ord for Int {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            // A big value is beyond every small one, on the side its sign says.
            (Repr::Big(a), Repr::Small(_)) => match a.is_negative() {
                true => Ordering::Less,
                false => Ordering::Greater,
            },
            (Repr::Small(_), Repr::Big(b)) => match b.is_negative() {
                true => Ordering::Greater,
                false => Ordering::Less,
            },
            (Repr::Big(a), Repr::Big(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<i64> for Int {
    fn eq(&self, other: &i64) -> bool {
        self.0 == Repr::Small(*other)
    }
}

impl PartialEq<Int> for i64 {
    fn eq(&self, other: &Int) -> bool {
        other == self
    }
}

impl PartialOrd<i64> for Int {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        Some(self.cmp(&Int::small(*other)))
    }
}

impl PartialOrd<Int> for i64 {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(Int::small(*self).cmp(other))
    }
}

/// Integer types every value of which is an `i64`.
macro_rules! from_narrow {
    ($($t:ty),*) => {$(
        impl From<$t> for Int {
            fn from(n: $t) -> Int {
                Int::small(i64::from(n))
            }
        }
    )*};
}
from_narrow!(i8, i16, i32, i64, u8, u16, u32);

/// Integer types holding values past `i64`.
macro_rules! from_wide {
    ($($t:ty),*) => {$(
        impl From<$t> for Int {
            fn from(n: $t) -> Int {
                i64::try_from(n).map_or_else(|_| Int::from_big(BigInt::from(n)), Int::small)
            }
        }
    )*};
}
from_wide!(u64, usize, i128, u128);

impl From<BigInt> for Int {
    fn from(n: BigInt) -> Int {
        Int::from_big(n)
    }
}

impl From<&Int> for BigInt {
    fn from(n: &Int) -> BigInt {
        n.to_big().into_owned()
    }
}

/// Decimal digits with an optional leading `-` or `+`, as Rust's integer `FromStr` reads them:
/// any other text, a `_` separator among the digits included, is a [`ParseIntError`]. A caller
/// reading CHL's literals, whose digits a `_` may separate, removes the separators first.
impl FromStr for Int {
    type Err = ParseIntError;

    fn from_str(s: &str) -> Result<Int, ParseIntError> {
        let digits = s.strip_prefix(['-', '+']).unwrap_or(s);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ParseIntError);
        }
        match s.parse::<i64>() {
            Ok(small) => Ok(Int::small(small)),
            Err(_) => Ok(Int::from_big(
                s.parse::<BigInt>()
                    .expect("a sign and decimal digits read as a `BigInt`"),
            )),
        }
    }
}

/// Text [`Int`]'s `FromStr` refuses: it is not decimal digits after an optional `-` or `+`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseIntError;

impl fmt::Display for ParseIntError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("not decimal digits after an optional sign")
    }
}

impl std::error::Error for ParseIntError {}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(n) => fmt::Display::fmt(n, f),
            Repr::Big(n) => fmt::Display::fmt(n, f),
        }
    }
}

/// The digits, as `i64`'s `Debug` writes them, so a column of `Int`s debug-prints as a column of
/// `i64`s did.
impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// One operator on `&Int`. The inline case is the checked machine operation; an overflow, or a
/// big operand, takes the heap path.
macro_rules! binary_op {
    ($trait:ident, $method:ident, $checked:ident) => {
        impl $trait<&Int> for &Int {
            type Output = Int;

            fn $method(self, rhs: &Int) -> Int {
                if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &rhs.0)
                    && let Some(n) = a.$checked(*b)
                {
                    return Int::small(n);
                }
                Int::from_big($trait::$method(&*self.to_big(), &*rhs.to_big()))
            }
        }
    };
}
binary_op!(Add, add, checked_add);
binary_op!(Sub, sub, checked_sub);
binary_op!(Mul, mul, checked_mul);

/// The owned and mixed forms of an operator, forwarding to its form on `&Int`.
macro_rules! owned_forms_by_reference {
    ($trait:ident, $method:ident) => {
        impl $trait<Int> for Int {
            type Output = Int;

            fn $method(self, rhs: Int) -> Int {
                $trait::$method(&self, &rhs)
            }
        }

        impl $trait<&Int> for Int {
            type Output = Int;

            fn $method(self, rhs: &Int) -> Int {
                $trait::$method(&self, rhs)
            }
        }
    };
}
owned_forms_by_reference!(Sub, sub);
owned_forms_by_reference!(Mul, mul);

/// An owned sum adds into its left operand ([`AddAssign`]), so a fold summing big values
/// allocates only where a total is shared.
impl Add<Int> for Int {
    type Output = Int;

    fn add(mut self, rhs: Int) -> Int {
        self += &rhs;
        self
    }
}

impl Add<&Int> for Int {
    type Output = Int;

    fn add(mut self, rhs: &Int) -> Int {
        self += rhs;
        self
    }
}

impl Neg for &Int {
    type Output = Int;

    fn neg(self) -> Int {
        match &self.0 {
            Repr::Small(n) => match n.checked_neg() {
                Some(m) => Int::small(m),
                None => Int::from_big(-BigInt::from(*n)),
            },
            Repr::Big(n) => Int::from_big(-&**n),
        }
    }
}

impl Neg for Int {
    type Output = Int;

    fn neg(self) -> Int {
        -&self
    }
}

/// Adds in place where it can: the machine sum of two inline values, or a big value nothing
/// else shares. A shared big value takes the copying path, as `&Int + &Int` does.
impl AddAssign<&Int> for Int {
    fn add_assign(&mut self, rhs: &Int) {
        if let (Repr::Small(a), Repr::Small(b)) = (&mut self.0, &rhs.0)
            && let Some(n) = a.checked_add(*b)
        {
            *a = n;
            return;
        }
        if let Repr::Big(big) = &mut self.0
            && let Some(big) = Arc::get_mut(big)
        {
            match &rhs.0 {
                Repr::Small(n) => *big += *n,
                Repr::Big(n) => *big += &**n,
            }
            // Canonical: a sum back inside `i64` is held inline.
            if let Some(n) = big.to_i64() {
                self.0 = Repr::Small(n);
            }
            return;
        }
        *self = &*self + rhs;
    }
}

impl Sum for Int {
    fn sum<I: Iterator<Item = Int>>(iter: I) -> Int {
        iter.fold(Int::ZERO, |acc, n| acc + n)
    }
}

impl<'a> Sum<&'a Int> for Int {
    fn sum<I: Iterator<Item = &'a Int>>(iter: I) -> Int {
        iter.fold(Int::ZERO, |acc, n| acc + n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(s: &str) -> Int {
        s.parse().unwrap()
    }

    #[test]
    fn a_value_inside_i64_is_inline_whichever_way_it_was_made() {
        let back = &(&Int::small(i64::MAX) + &Int::ONE) - &Int::ONE;
        assert_eq!(back, Int::small(i64::MAX));
        assert!(matches!(back.0, Repr::Small(_)));
        assert!(matches!(Int::from(u64::MAX).0, Repr::Big(_)));
        assert!(matches!(
            big("-9223372036854775808").0,
            Repr::Small(i64::MIN)
        ));
    }

    #[test]
    fn arithmetic_past_i64_is_exact() {
        assert_eq!(
            &Int::small(i64::MAX) + &Int::ONE,
            big("9223372036854775808")
        );
        assert_eq!(
            &Int::small(i64::MIN) - &Int::ONE,
            big("-9223372036854775809")
        );
        assert_eq!(
            &Int::small(i64::MAX) * &Int::small(i64::MAX),
            big("85070591730234615847396907784232501249")
        );
        assert_eq!(-Int::small(i64::MIN), big("9223372036854775808"));
        assert_eq!(Int::small(i64::MIN).abs(), big("9223372036854775808"));
        assert_eq!(
            Int::small(2).pow(&Int::small(64)),
            big("18446744073709551616")
        );
        assert_eq!(
            Int::small(-1).pow(&big("100000000000000000001")),
            Int::small(-1)
        );
    }

    #[test]
    fn floor_division_and_remainder_agree_with_i128_at_the_edges() {
        let edges = [
            i64::MIN,
            i64::MIN + 1,
            -7,
            -3,
            -1,
            1,
            3,
            7,
            i64::MAX - 1,
            i64::MAX,
        ];
        for a in edges.iter().copied().chain([0]) {
            for b in edges {
                let (wa, wb) = (i128::from(a), i128::from(b));
                let q = wa.div_euclid(wb) - i128::from(wa.rem_euclid(wb) != 0 && wb < 0);
                assert_eq!(
                    Int::small(a).floor_div(&Int::small(b)),
                    Int::from(q),
                    "{a} // {b}"
                );
                assert_eq!(
                    Int::small(a).floor_mod(&Int::small(b)),
                    Int::from(wa - wb * q),
                    "{a} mod {b}"
                );
            }
        }
        let n = big("-100000000000000000000");
        assert_eq!(n.floor_div(&Int::small(3)), big("-33333333333333333334"));
        assert_eq!(n.floor_mod(&Int::small(3)), Int::small(2));
    }

    #[test]
    fn order_puts_big_values_beyond_small_ones_on_their_side() {
        let mut values = [
            big("100000000000000000000"),
            Int::small(i64::MAX),
            big("-100000000000000000000"),
            Int::small(0),
            Int::small(i64::MIN),
        ];
        values.sort();
        assert_eq!(
            values.iter().map(Int::to_string).collect::<Vec<_>>(),
            [
                "-100000000000000000000",
                "-9223372036854775808",
                "0",
                "9223372036854775807",
                "100000000000000000000"
            ]
        );
    }

    #[test]
    fn text_is_read_as_rust_reads_an_integer() {
        assert_eq!(big("+5"), Int::small(5));
        assert_eq!(big("-007"), Int::small(-7));
        assert_eq!(
            big("-100000000000000000000").to_string(),
            "-100000000000000000000"
        );
        for refused in ["", "-", "+", "1_0", "1_", "_1", "-+5", "+-5", " 1", "1.0"] {
            assert_eq!(refused.parse::<Int>(), Err(ParseIntError), "{refused:?}");
            assert!(refused.parse::<i64>().is_err(), "{refused:?}");
        }
        assert_eq!(
            "100_000_000_000_000_000_000".parse::<Int>(),
            Err(ParseIntError)
        );
    }

    #[test]
    fn adding_into_a_big_value_changes_only_that_value() {
        let shared = big("100000000000000000000");
        let mut total = shared.clone();
        total += &Int::ONE;
        assert_eq!(total, big("100000000000000000001"));
        assert_eq!(shared, big("100000000000000000000"));

        // Unshared now, so updated in place, and held inline once back inside `i64`.
        total += &big("-99999999999999999999");
        assert_eq!(total, Int::small(2));
        assert!(matches!(total.0, Repr::Small(2)));

        let mut total = Int::small(i64::MAX);
        total += &Int::ONE;
        assert_eq!(total, big("9223372036854775808"));
        assert_eq!(
            [big("9223372036854775808"), Int::small(-1)]
                .into_iter()
                .sum::<Int>(),
            Int::small(i64::MAX)
        );
    }

    #[test]
    fn saturating_clamps_only_values_outside_i64() {
        assert_eq!(Int::small(-5).saturating_i64(), -5);
        assert_eq!(big("100000000000000000000").saturating_i64(), i64::MAX);
        assert_eq!(big("-100000000000000000000").saturating_i64(), i64::MIN);
        assert_eq!(big("100000000000000000000").to_i64(), None);
    }
}
