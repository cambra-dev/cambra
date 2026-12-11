//! `std::hash` as a program imports it: each function on constants and on a collection's elements
//! (`docs/chl-spec.md`, "7.8 Hashing").

use std::time::Duration;

use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::{check_compile_error, check_scalar};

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
#[case::hmac_sha256(
    r#"hash::hmac_tag_to_hex(hash::hmac_sha256(hash::hmac_key_utf8("Jefe"), "what do ya want for nothing?"))"#,
    Value::String(SmolStr::new(
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
    ))
)]
#[case::hmac_tag_as_base64(
    r#"hash::hmac_tag_to_base64(hash::hmac_sha256(hash::hmac_key_utf8("Jefe"), "what do ya want for nothing?"))"#,
    Value::String(SmolStr::new("W9zBRr9gdU5qBCQmCJV1x1oAPwidJzmDnexYuWTsOEM="))
)]
#[case::a_tag_verifies(
    indoc! {r#"
        key = hash::hmac_key_utf8("Jefe")
        hash::hmac_verify(key, "m", hash::hmac_sha256(key, "m"))
    "#},
    Value::Bool(true)
)]
#[case::a_tag_of_another_message_does_not(
    indoc! {r#"
        key = hash::hmac_key_utf8("Jefe")
        hash::hmac_verify(key, "m", hash::hmac_sha256(key, "n"))
    "#},
    Value::Bool(false)
)]
#[case::a_received_base64_tag_verifies(
    indoc! {r#"
        key = hash::hmac_key_utf8("Jefe")
        hash::hmac_verify_base64(key, "what do ya want for nothing?", "W9zBRr9gdU5qBCQmCJV1x1oAPwidJzmDnexYuWTsOEM=")
    "#},
    Value::Bool(true)
)]
#[case::a_received_hex_tag_of_either_case_verifies(
    indoc! {r#"
        key = hash::hmac_key_utf8("Jefe")
        hash::hmac_verify_hex(key, "what do ya want for nothing?", "5BDCC146BF60754E6A042426089575C75A003F089D2739839DEC58B964EC3843")
    "#},
    Value::Bool(true)
)]
#[case::a_hex_tag_is_not_a_base64_tag(
    indoc! {r#"
        key = hash::hmac_key_utf8("Jefe")
        hash::hmac_verify_base64(key, "what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
    "#},
    Value::Bool(false)
)]
#[case::a_key_of_bytes_that_are_not_utf8(
    indoc! {r#"
        match hash::hmac_key_base64("/w=="):
            case Option::some(key): hash::hmac_tag_to_hex(hash::hmac_sha256(key, "m"))
            case Option::none: ""
    "#},
    Value::String(SmolStr::new(
        "ba195d2f23a7663e26d840eb8cd7ac549113d9f6a2cbaf3f8298303aedaa6138"
    ))
)]
#[case::sha256_int(
    r#"hash::sha256_int("héllo")"#,
    Value::Int(
        "27266598955776302384162412470401681156362214092355812932576774604444209152377"
            .parse()
            .expect("decimal digits")
    )
)]
#[case::hmac_per_element(
    indoc! {r#"
        k = hash::hmac_key_utf8("k")
        sum([1 if hash::hmac_verify(k, m, hash::hmac_sha256(k, "a")) else 0 for m in ["a", "b", "a"]])
    "#},
    Value::int(2)
)]
// The divisor is 2 ** 252 written out: `//` demands a divisor known to be nonzero, which a
// literal is.
#[case::per_element(
    r#"sum([hash::sha256_int(s) // 7237005577332262213973186563042994240829374041602535252466099000494570602496 for s in ["", "abc", "héllo"]])"#,
    Value::int(28)
)]
#[timeout(Duration::from_secs(10))]
fn a_hash_function_answers(#[case] expr: &str, #[case] expected: Value) {
    check(expr, expected);
}

/// A tag has no `==`, so a program cannot check one by comparing it, and nothing reads its
/// bytes as text.
#[rstest]
#[case::equality(
    r#"hash::hmac_sha256(hash::hmac_key_utf8("k"), "m") == hash::hmac_sha256(hash::hmac_key_utf8("k"), "m")"#,
    "No Equatable instance for `==`: operand 1 is std::hash::HmacSha256"
)]
#[case::base64_of_a_tag(
    r#"encoding::base64_encode(hash::hmac_sha256(hash::hmac_key_utf8("k"), "m"))"#,
    "expected String, found std::hash::HmacSha256"
)]
#[case::a_string_is_not_a_key(
    r#"hash::hmac_sha256("k", "m")"#,
    "expected std::hash::HmacKey, found String"
)]
#[case::building_a_tag(
    r#"hash::HmacSha256::new("00")"#,
    "`HmacSha256::new` is private to `std::hash`"
)]
fn a_tag_is_not_a_string(#[case] expr: &str, #[case] needle: &str) {
    check_compile_error(
        &format!("import std::hash\nimport std::encoding\n{expr}"),
        needle,
    );
}
