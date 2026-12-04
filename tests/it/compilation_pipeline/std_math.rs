//! `std::math` as a program imports it: each function on constants, and the refinements of
//! `mod`'s divisor and `clamp`'s bounds (`docs/chl-spec.md`, "7.9 Math").

use std::time::Duration;

use cambra::int::Int;
use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::{check_compile_error, check_scalar};

fn check(expr: &str, expected: i64) {
    check_scalar(&format!("import std::math\n{expr}"), Value::int(expected));
}

#[rstest]
#[case::abs_of_a_negative("math::abs(-3)", 3)]
#[case::abs_of_a_positive("math::abs(4)", 4)]
#[case::sign_of_a_negative("math::sign(-5)", -1)]
#[case::sign_of_zero("math::sign(0)", 0)]
#[case::sign_of_a_positive("math::sign(9)", 1)]
#[case::max_of("math::max_of(2, 5)", 5)]
#[case::min_of("math::min_of(2, 5)", 2)]
#[case::clamp_above("math::clamp(15, 0, 10)", 10)]
#[case::clamp_below("math::clamp(-3, 0, 10)", 0)]
#[case::clamp_within("math::clamp(7, 0, 10)", 7)]
#[case::mod_of_a_negative("math::mod(-7, 3)", 2)]
#[case::mod_by_a_negative("math::mod(7, -3)", -2)]
#[case::mod_of_positives("math::mod(7, 3)", 1)]
#[case::mod_near_the_least_int("math::mod(-9223372036854775807, 3)", 2)]
#[case::mod_near_the_greatest_int("math::mod(9223372036854775807, -3)", -2)]
#[case::mod_of_min_by_minus_one("math::mod((-9223372036854775807 - 1), -1)", 0)]
#[case::mod_of_negatives("math::mod(-7, -3)", -1)]
#[case::per_element("sum([math::mod(n, 4) + math::abs(n) for n in [-5, 6, 7]])", 26)]
#[timeout(Duration::from_secs(10))]
fn a_math_function_answers(#[case] expr: &str, #[case] expected: i64) {
    check(expr, expected);
}

/// A divisor is refused where it is not known to be nonzero, so `mod` is total.
#[test]
fn a_divisor_must_be_nonzero() {
    check_compile_error(
        indoc! {"
            import std::math
            def bucket(value: Int, n: Int) => Int:
                math::mod(value, n)
            bucket(7, 2)
        "},
        "expected {Int where _ != 0}, found Int",
    );
}

/// `clamp` is refused where `high` is not known to be at least `low`.
#[test]
fn clamp_needs_high_at_least_low() {
    check_compile_error(
        "import std::math\nmath::clamp(5, 10, 0)",
        "Type mismatch for this call: expected {Int where _ >= 10}, found {Int where _ == 0}",
    );
}

/// A parameter refined to be positive is a divisor known to be nonzero.
#[test]
fn a_refined_divisor_is_accepted() {
    check_scalar(
        indoc! {"
            import std::math
            def bucket(value: Int, n: {Int where _ > 0}) => Int:
                math::mod(value, n)
            bucket(-7, 3)
        "},
        Value::int(2),
    );
}

#[test]
fn refined_math_results_are_usable() {
    check_scalar(
        indoc! {r#"
            import std::math
            def bounded(n: {Int where _ >= -1 and _ <= 1}) => Int:
                n
            def nonnegative(n: {Int where _ >= 0}) => Int:
                n
            bounded(math::sign(-4)) + nonnegative(math::abs(-4))
        "#},
        Value::int(3),
    );
}

/// `max_of` and `min_of` state their result's bounds, so a result meets a parameter its arguments
/// bound.
#[test]
fn max_of_and_min_of_bound_their_result() {
    check_scalar(
        indoc! {r#"
            import std::math
            def nonnegative(v: {Int where _ >= 0}) => Int:
                v
            def at_most_ten(v: {Int where _ <= 10}) => Int:
                v
            def f(a: Int, b: {Int where _ <= 10}) => Int:
                nonnegative(math::max_of(a, 0)) + at_most_ten(math::min_of(a, b))
            f(-3, 4) * 100 + f(7, 4)
        "#},
        Value::int(-289),
    );
}

/// `Int` is unbounded, so the least `i64` has a magnitude: `2^63`, one past `i64`.
#[test]
fn abs_past_i64_is_exact() {
    check_scalar(
        indoc! {"
            import std::math
            math::abs(-9223372036854775807 - 1)
        "},
        Value::Int(Int::from(1_i128 << 63)),
    );
}

/// A constant is computed when the program is linked, before the divisor's refinement is
/// checked, so a divisor of zero has no value rather than a result.
#[rstest]
#[case::mod_by_zero(indoc! {"
    import std::math
    limit = math::mod(5, 0)
    pub type Capped = {Int where _ <= limit}
    1
"}, "`math::mod` has no value at these arguments")]
fn a_constant_outside_the_domain_has_no_value(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}
