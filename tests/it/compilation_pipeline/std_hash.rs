//! `std::hash` as a program imports it: each function on constants and on a collection's elements
//! (`docs/chl-spec.md`, "7.9 Hashing").

use std::time::Duration;

use cambra::interpreter::Value;
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::check_scalar;

fn check(expr: &str, expected: Value) {
    check_scalar(&format!("import std::hash\n{expr}"), expected);
}

#[rstest]
#[case::sha256_hex(
    r#"hash::sha256_hex("abc")"#,
    Value::String(SmolStr::new(
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    ))
)]
#[case::hmac_sha256_hex(
    r#"hash::hmac_sha256_hex("Jefe", "what do ya want for nothing?")"#,
    Value::String(SmolStr::new(
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
    ))
)]
#[case::sha256_int(r#"hash::sha256_int("héllo")"#, Value::int(4343819824053979717))]
#[case::per_element(
    r#"sum([hash::sha256_int(s) // 4611686018427387904 for s in ["", "abc", "héllo"]])"#,
    Value::int(1)
)]
#[timeout(Duration::from_secs(10))]
fn a_hash_function_answers(#[case] expr: &str, #[case] expected: Value) {
    check(expr, expected);
}
