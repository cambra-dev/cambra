use indoc::indoc;

use super::helpers::{check_collection_tile, check_compile_error, check_scalar, make_int_list};

use cambra::interpreter::Value;

/// `int_to_uint`'s result is refined by `int_eq_uint` to equal its argument, so the solver
/// proves two conversions of one `Int` equal. CHL has no `UInt` literal, so the bound is a name.
#[test]
fn int_to_uint_result_equals_its_argument() {
    check_scalar(
        indoc! {r#"
z = int_to_uint(1)
y: {UInt where _ == z} = int_to_uint(1)
y == z
        "#},
        Value::Bool(true),
    )
}

#[test]
fn int_to_uint_of_a_different_int_is_not_equal() {
    check_compile_error(
        indoc! {r#"
z = int_to_uint(1)
y: {UInt where _ == z} = int_to_uint(2)
y
        "#},
        "Annotation mismatch",
    )
}

#[test]
fn int_to_uint_takes_an_int() {
    check_compile_error("int_to_uint(\"one\")", "Type mismatch")
}

#[test]
fn int_to_uint_takes_one_argument() {
    check_compile_error(
        "int_to_uint(1, 2)",
        "`int_to_uint` takes exactly one argument",
    )
}

/// No `UInt` equals a negative `Int`, so the conversion stops execution rather than produce a
/// value its refinement does not admit.
#[test]
#[should_panic(expected = "int_to_uint applied to the negative Int -1")]
fn int_to_uint_of_a_negative_int_panics() {
    check_scalar("int_to_uint(0 - 1)", Value::UInt(0))
}

/// A checked lookup's key is bounded by the range's base, `UInt`, so a key inside the range
/// answers `some`.
#[test]
fn list_lookup_checked_some() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(1)] == Option::some(2)
        "#},
        Value::Bool(true),
    )
}

/// A key outside the range types as a `UInt` and answers `none`.
#[test]
fn list_lookup_checked_negative() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(3)] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement entails the bound `__elem < 3`, so `{UInt | …} <: 0..3` holds.
#[test]
fn list_lookup_proven() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(1)]! == 2
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement refutes the bound, so the proven lookup is rejected. The key's type
/// is `int_to_uint`'s result at the argument `5`.
#[test]
fn list_lookup_rejected() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(5)]! == 2
        "#},
        "Type mismatch for this call: expected {UInt where _ < 3}, found {UInt where 5 == _}",
    )
}

/// A guard over a record field computed from a checked lookup, summed.
#[test]
fn a_guard_over_a_field_computed_from_a_checked_lookup() {
    check_scalar(
        indoc! {r#"
            prices = map(["pen": 150])
            os = [(s="pen", q=2), (s="cap", q=1)]
            ys = [(s=o.s, t=prices[o.s].unwrap_or(0) * o.q) for o in os]
            sum([y.t for y in ys if y.t > 0])
        "#},
        Value::Int(300),
    )
}

/// The comprehension of [`a_guard_over_a_field_computed_from_a_checked_lookup`] as the
/// program's result. Freshening a copied term meets two binding sites for one name, and
/// panics. Once it compiles, this returns the one positive total, `[300]`, and the
/// `should_panic` comes off.
#[test]
// Pinned on the failure rather than deferred: an `#[ignore]` reports the same green whether
// the gap closed, regressed, or went away, and nothing runs ignored tests here.
#[should_panic(expected = "freshening a copied term requires one binding site for each name")]
fn a_guard_over_a_field_computed_from_a_checked_lookup_as_the_result() {
    check_collection_tile(
        indoc! {r#"
            prices = map(["pen": 150])
            os = [(s="pen", q=2), (s="cap", q=1)]
            ys = [(s=o.s, t=prices[o.s].unwrap_or(0) * o.q) for o in os]
            [y.t for y in ys if y.t > 0]
        "#},
        make_int_list(&[300]),
    )
}
