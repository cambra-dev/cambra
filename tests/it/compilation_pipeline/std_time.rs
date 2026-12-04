//! `std::time` as a program imports it: durations, instants, their operators, and the clock
//! reading (`docs/chl-spec.md`, "7.5 Time [Decided]").

use std::time::Duration;

use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::{check_compile_error, check_scalar};

/// The operators `std::time` declares on `Instant` and `Duration` compute on the nanosecond
/// counts, and the conversions read the counts back.
#[rstest]
#[case::durations_add("time::as_seconds(time::minutes(2) + time::seconds(30))", 150)]
#[case::durations_subtract(
    "time::as_milliseconds(time::seconds(2) - time::milliseconds(1))",
    1999
)]
#[case::a_duration_scales("time::as_seconds(time::hours(1) * 2)", 7200)]
#[case::a_duration_divides("time::as_seconds(time::hours(1) // 60)", 60)]
#[case::an_instant_advances(
    "time::unix_seconds(time::from_unix_seconds(10) + time::seconds(5))",
    15
)]
#[case::an_instant_recedes(
    "time::unix_seconds(time::from_unix_seconds(10) - time::seconds(15))",
    -5
)]
#[case::two_instants_differ(
    "time::as_seconds(time::from_unix_seconds(20) - time::from_unix_seconds(5))",
    15
)]
#[case::rounding_is_toward_negative_infinity("time::as_seconds(time::milliseconds(-1))", -1)]
#[case::negative_division_floors("time::as_nanoseconds(time::nanoseconds(-7) // 3)", -3)]
#[case::durations_divide_through_their_counts(indoc! {"
    hour = time::as_nanoseconds(time::hours(1))
    time::as_nanoseconds(time::days(1)) // hour if hour != 0 else 0
"}, 24)]
#[case::pre_epoch_seconds_floor("time::unix_seconds(time::from_unix_nanoseconds(-1))", -1)]
#[case::pre_epoch_nanoseconds_round_trip(
    "time::unix_nanoseconds(time::from_unix_nanoseconds(-123))",
    -123
)]
#[timeout(Duration::from_secs(10))]
fn time_arithmetic_computes_on_nanosecond_counts(#[case] expr: &str, #[case] expected: i64) {
    check_scalar(&format!("import std::time\n{expr}"), Value::int(expected));
}

/// `Instant` and `Duration` compare and order by their counts.
#[rstest]
#[case::instants_order("time::from_unix_seconds(1) < time::from_unix_seconds(2)")]
#[case::durations_order("time::minutes(1) >= time::seconds(60)")]
#[case::equal_durations("time::seconds(1) == time::milliseconds(1000)")]
#[case::unequal_instants("time::from_unix_seconds(1) != time::from_unix_nanoseconds(1)")]
#[case::a_reading_is_an_instant(indoc! {"
    t = time::now()
    t == t and t + time::seconds(1) > t
"})]
#[case::a_reading_round_trips(indoc! {"
    t = time::now()
    time::from_unix_nanoseconds(time::unix_nanoseconds(t)) == t
"})]
#[timeout(Duration::from_secs(10))]
fn time_values_compare_by_count(#[case] expr: &str) {
    check_scalar(&format!("import std::time\n{expr}"), Value::Bool(true));
}

#[rstest]
#[case::different_nominal_types(
    "time::seconds(1) == time::from_unix_seconds(1)",
    "No Equatable instance for `==`"
)]
#[case::raw_clock_is_private("time::clock()", "`clock` is private to module `std::time`")]
#[case::durations_do_not_divide(
    "time::days(1) // time::hours(1)",
    "annotated as {Int where _ != 0}, but inferred as std::time::Duration"
)]
fn time_respects_the_module_and_nominal_type_boundaries(#[case] expr: &str, #[case] error: &str) {
    check_compile_error(&format!("import std::time\n{expr}"), error);
}

#[rstest]
#[case::a_loop(indoc! {"
    total := 0
    for n in [1, 2, 3]:
        t = time::now()
        total += time::as_nanoseconds(t - t)
    total
"}, 0)]
#[case::a_transaction(indoc! {"
    delay: Cell(time::Duration) := time::seconds(0)
    for n in [1, 2, 3]:
        with begin():
            started = time::now()
            deadline = started + time::minutes(30)
            delay := deadline - started
    time::as_seconds(await_final(delay))
"}, 1800)]
#[timeout(Duration::from_secs(10))]
fn time_readings_work_in_writers(#[case] root: &str, #[case] expected: i64) {
    check_scalar(&format!("import std::time\n{root}"), Value::int(expected));
}
