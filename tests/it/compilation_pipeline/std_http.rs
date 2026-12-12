//! `std::http`'s readers of a request target's path and query parameters and of a form's fields,
//! as a program imports them (`docs/chl-spec.md`, "7.3 Sources").

use std::time::Duration;

use cambra::interpreter::Value;
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::check_scalar;

#[rstest]
#[case::path(r#"http::path("/items?id=7")"#, "/items")]
#[case::a_path_without_a_query(r#"http::path("/items")"#, "/items")]
#[case::a_path_keeps_its_percent_encodings(r#"http::path("/a%20b?x")"#, "/a%20b")]
#[case::an_absolute_form_path(r#"http::path("http://example.com/greet?x")"#, "/greet")]
#[case::an_absolute_form_without_a_path(r#"http::path("http://example.com")"#, "/")]
#[case::query_param(r#"http::query_param("/items?id=7&q=a+b", "q").unwrap_or("?")"#, "a b")]
#[case::the_first_parameter_of_a_name(
    r#"http::query_param("/p?a=1&a=2", "a").unwrap_or("?")"#,
    "1"
)]
#[case::a_target_without_a_query(r#"http::query_param("/p", "a").unwrap_or("?")"#, "?")]
#[case::a_question_mark_inside_the_query(
    r#"http::query_param("/p?a=b?c", "a").unwrap_or("?")"#,
    "b?c"
)]
#[case::a_field_without_a_value(r#"http::form_field("q=a+b&flag", "flag").unwrap_or("?")"#, "")]
#[case::a_field_decodes(r#"http::form_field("msg=1%2B1%3D2", "msg").unwrap_or("?")"#, "1+1=2")]
#[case::an_invalid_first_value_is_not_skipped(
    r#"http::form_field("x=%e9&x=ok", "x").unwrap_or("?")"#,
    "?"
)]
#[case::an_invalid_name_is_skipped(
    r#"http::form_field("%e9=bad&&x=ok", "x").unwrap_or("?")"#,
    "ok"
)]
#[case::a_value_that_is_not_utf8(r#"http::form_field("x=%e9", "x").unwrap_or("?")"#, "?")]
#[timeout(Duration::from_secs(10))]
fn a_request_reader_answers_a_constant(#[case] expr: &str, #[case] expected: &str) {
    check_scalar(
        &format!("import std::http\n{expr}"),
        Value::String(SmolStr::new(expected)),
    );
}
