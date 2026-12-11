use indoc::indoc;

use super::helpers::{check_compile_error, check_scalar};

use cambra::interpreter::Value;

/// A checked lookup's key is bounded by the range's base, `Int`, so a key inside the range
/// answers `some`.
#[test]
fn list_lookup_checked_some() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[1] == Option::some(2)
        "#},
        Value::Bool(true),
    )
}

/// A key past the range is an `Int` and answers `none`.
#[test]
fn list_lookup_checked_past_the_end() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[3] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// A negative key indexes no list, so it answers `none`.
#[test]
fn list_lookup_checked_negative() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[0 - 1] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement entails the bound `0 <= __elem and __elem < 3`, so `{Int | …} <: 0..3`
/// holds.
#[test]
fn list_lookup_proven() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[1]! == 2
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement refutes the bound, so the proven lookup is rejected.
#[test]
fn list_lookup_rejected() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[5]! == 2
        "#},
        "Type mismatch for this call: expected {Int where _ >= 0 and _ < 3}",
    )
}

/// A negative key refutes the bound's lower half.
#[test]
fn list_lookup_rejected_negative() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[0 - 1]! == 2
        "#},
        "Type mismatch for this call: expected {Int where _ >= 0 and _ < 3}",
    )
}
