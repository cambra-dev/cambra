//! `std::encoding` as a program imports it: each function on constants and on a collection's
//! elements (`docs/chl-spec.md`, "7.8 Encoding").

use std::time::Duration;

use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::check_scalar;

fn check(expr: &str, expected: Value) {
    check_scalar(&format!("import std::encoding\n{expr}"), expected);
}

/// Each function's answer on constants.
#[rstest]
#[case::base64_encode(r#"encoding::base64_encode("héllo")"#, "aMOpbGxv")]
#[case::base64_decode(r#"encoding::base64_decode("aGk=").unwrap_or("?")"#, "hi")]
#[case::base64_reads_back(
    r#"encoding::base64_decode(encoding::base64_encode("a\nb")).unwrap_or("?")"#,
    "a\nb"
)]
#[case::base64_empty(r#"encoding::base64_decode("").unwrap_or("?")"#, "")]
#[case::url_empty(r#"encoding::url_decode("").unwrap_or("?")"#, "")]
#[case::base64_without_padding(r#"encoding::base64_decode("aGk").unwrap_or("?")"#, "?")]
#[case::base64_of_bytes_that_are_not_utf8(r#"encoding::base64_decode("/w==").unwrap_or("?")"#, "?")]
#[case::url_encode(r#"encoding::url_encode("a b/c?d=é")"#, "a%20b%2Fc%3Fd%3D%C3%A9")]
#[case::url_decode(r#"encoding::url_decode("a%20b%2fc+d").unwrap_or("?")"#, "a b/c+d")]
#[case::url_decode_keeps_a_stray_percent_and_plus(
    r#"encoding::url_decode("100%+1").unwrap_or("?")"#,
    "100%+1"
)]
#[case::url_decode_of_bytes_that_are_not_utf8(r#"encoding::url_decode("%e9").unwrap_or("?")"#, "?")]
#[case::html_escape(
    r#"encoding::html_escape("<b class='x'>&</b>")"#,
    "&lt;b class=&#x27;x&#x27;&gt;&amp;&lt;/b&gt;"
)]
#[case::json_quote(r#"encoding::json_quote('say "hi"\n')"#, r#""say \"hi\"\n""#)]
#[case::a_json_member(
    indoc! {r#"
        def json_member(name: String, value: String) => String:
            encoding::json_quote(name) + ": " + encoding::json_quote(value)
        json_member("a", 'say "hi"')
    "#},
    r#""a": "say \"hi\"""#
)]
#[timeout(Duration::from_secs(10))]
fn an_encoding_function_answers_a_constant(#[case] expr: &str, #[case] expected: &str) {
    check(expr, Value::String(SmolStr::new(expected)));
}

/// A function applies to each element of a collection, and a decoder's `Option` to each
/// element's.
#[rstest]
#[case::encoded_per_element(
    r#"sum([string::len(encoding::url_encode(w)) for w in ["a b", "é", "~"]])"#,
    Value::int(12)
)]
#[case::decoded_per_element(
    indoc! {r#"
        def decodes(s: String) => Int:
            match encoding::base64_decode(s):
                case Option::some(text):
                    string::len(text)
                case Option::none:
                    -1
        sum([decodes(s) for s in ["aGk=", "aGk", "8J+Zgg=="]])
    "#},
    Value::int(2)
)]
#[timeout(Duration::from_secs(10))]
fn an_encoding_function_applies_per_element(#[case] expr: &str, #[case] expected: Value) {
    check(&format!("import std::string\n{expr}"), expected);
}
