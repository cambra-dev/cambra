//! Collections in a diagnostic, written in CHL (`src/ccl/design/diagnostics.md`, "How a
//! diagnostic writes a type").
//!
//! Each program annotates a collection as `Int` so the mismatch prints its inferred type.
//! A collection over an index range is an `Array`; one over any other domain is a
//! data-function type `D |=> V` over that domain; a sum is the collection type its funkind
//! names, or the `Box` of the alternatives it holds.

use std::time::Duration;

use indoc::indoc;
use rstest_log::rstest;

use super::helpers::{check_compile_error, run_pipeline};
use super::panic_message::panic_message;

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::list_literal("xs = [1, 2, 3]", "Array(3, {Int where _ == 1 or _ == 2 or _ == 3})")]
#[case::mapped_comprehension(
    indoc! {"
        xs = [1, 2, 3]
        ys = [x * 2 for x in xs]
    "},
    "Array(3, Int)"
)]
#[case::filtered_comprehension(
    indoc! {"
        xs = [1, 2, 3]
        ys = [x for x in xs if x > 1]
    "},
    "{Int where _ >= 0 and _ < 3 and xs[_]! > 1} |=> {Int where _ == 1 or _ == 2 or _ == 3}"
)]
#[case::filtered_tuples(
    indoc! {"
        xs = [(1, 2), (3, 4)]
        ys = [p for p in xs if p.0 > 1]
    "},
    "{Int where _ >= 0 and _ < 2 and xs[_]!.0 > 1} |=> {{{Int where _ == 1 or _ == 3}, \
     {Int where _ == 2 or _ == 4}} where _.0 == 1 and _.1 == 2 or _.0 == 3 and _.1 == 4}"
)]
// The join of the elements keeps which values occurred together (`docs/chl-spec.md`, "Joining
// tuples and records").
#[case::tuples_keep_which_values_occurred_together(
    "xs = [(0, 0), (1, 1)]",
    "Array(2, {{{Int where _ == 0 or _ == 1}, {Int where _ == 0 or _ == 1}} \
     where _.0 == 0 and _.1 == 0 or _.0 == 1 and _.1 == 1})"
)]
// A function the filter calls is a call; the collection it reads is an index.
#[case::filter_calling_a_function(
    indoc! {"
        def big(x):
            x > 1
        xs = [1, 2, 3]
        ys = [x for x in xs if big(x)]
    "},
    "{Int where _ >= 0 and _ < 3 and big(xs[_]!)} |=> {Int where _ == 1 or _ == 2 or _ == 3}"
)]
#[case::nested_comprehension(
    indoc! {"
        xs = [1, 2]
        ys = [10, 20]
        ps = [(x, y) for x in xs for y in ys]
    "},
    "{{Int where _ >= 0 and _ < 2}, {Int where _ >= 0 and _ < 2}} |=> {{Int where _ == 1 or _ == 2}, {Int where _ == 10 or _ == 20}}"
)]
#[case::map_literal(
    r#"m = map(["a": 1, "b": 2])"#,
    r#"{{String where _ == "a" or _ == "b"} where _ in ["a", "b"]} |=> {Int where _ == 1 or _ == 2}"#
)]
#[case::set_literal(
    "s = set([1, 2])",
    "{{Int where _ == 1 or _ == 2} where _ in [1, 2]} |=> {}"
)]
#[case::group_by(
    indoc! {"
        xs = [1, 2, 3]
        g = groupby(xs, \\x -> x > 1)
    "},
    "(k: {Bool where _ in [x > 1 for x in xs]}) |=> {Int where _ >= 0 and _ < 3 and (xs[_]! > 1) == k} |=> {Int where _ == 1 or _ == 2 or _ == 3}"
)]
// A key the compiler names is spelled apart from the program's own `k`.
#[case::group_by_beside_k(
    indoc! {"
        k = 1
        xs = [1, 2, 3]
        g = groupby(xs, \\x -> x + k)
    "},
    "(k1: {Int where _ in [x + k for x in xs]}) |=> {Int where _ >= 0 and _ < 3 and xs[_]! + k == k1} |=> {Int where _ == 1 or _ == 2 or _ == 3}"
)]
#[case::boxed_literal(
    "b = box([1, 2, 3])",
    "Box(Array(3, {Int where _ == 1 or _ == 2 or _ == 3}))"
)]
#[case::boxed_alternatives(
    indoc! {"
        c = True
        b = box([1, 2, 3]) if c else box([4, 5])
    "},
    "Box(Array(2, {Int where _ == 1 or _ == 2 or _ == 3 or _ == 4 or _ == 5}) | Array(3, {Int where _ == 1 or _ == 2 or _ == 3 or _ == 4 or _ == 5}))"
)]
// An empty alternative takes its element type from the join, which nothing downstream
// constrains (`src/ccl/design/type-inference.md`, "An unobservable variable takes the type
// of its position"). A fixed `unit` would collide with `Int` there.
#[case::boxed_empty_alternative(
    indoc! {"
        c = True
        b = box([1]) if c else box([])
    "},
    "Box(Array(0, {Int where _ == 1}) | Array(1, {Int where _ == 1}))"
)]
#[case::list("b: List(Int) = box([1, 2])", "List(Int)")]
#[case::map(
    indoc! {r#"
        m = map(["a": 1, "b": 2])
        b: Map(String, Int) = box(m)
    "#},
    "Map(String, Int)"
)]
#[case::source("b = stdin()", "Source(stdin, String)")]
#[case::feed(
    indoc! {"
        b: Feed(_)
        b << 1
    "},
    "‹not printable yet› |=> {Int where _ == 1}"
)]
fn a_collection_is_written_in_chl(#[case] binding: &str, #[case] inferred: &str) {
    let last = binding.trim_end().lines().last().expect("a binding");
    let name = last.split([' ', ':', '=']).next().expect("a name");
    let code = indoc::formatdoc!(
        r#"
        {}
        z: Int = {name}
        1
        "#,
        binding.trim_end()
    );
    check_compile_error(
        &code,
        &format!("annotated as Int, but inferred as {inferred}"),
    );
}

#[test]
fn a_group_key_is_distinct_from_a_tuple_parameters_name() {
    let code = indoc! {"
        def f(k: Int, n: Int):
            xs = [1, 2, 3]
            g = groupby(xs, \\x -> x + k)
            z: Int = g
            n
        f(1, 2)
    "};
    check_compile_error(
        code,
        "(k1: {Int where _ in [x + k for x in xs]}) |=> {Int where _ >= 0 and _ < 3 and xs[_]! + k == k1} |=> {Int where _ == 1 or _ == 2 or _ == 3}",
    );
}

/// A collection in a function nothing calls is written as it is at the top level: inference
/// drops the definition, and the message still names `xs` rather than the binder that named
/// the source.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_collection_in_a_function_nothing_calls_is_written_in_chl() {
    check_compile_error(
        indoc! {"
            def f(u):
                xs = [1, 2, 3]
                ys = [x for x in xs if x > 1]
                z: Int = ys
                1
            1
        "},
        "annotated as Int, but inferred as {Int where _ >= 0 and _ < 3 and xs[_]! > 1} |=> {Int where _ == 1 or _ == 2 or _ == 3}",
    );
}

/// A predicate's operators and an inference variable, written in CHL.
#[rstest]
#[timeout(Duration::from_secs(10))]
// `^` binds tighter than a comparison (`docs/chl-spec.md`, "2.3 Expression precedence").
#[case::xor(
    "z: {Bool where _ ^ True} = True",
    "annotated as {Bool where _ ^ True}"
)]
#[case::xor_of_a_comparison(
    "z: {Bool where (_ == True) ^ True} = True",
    "annotated as {Bool where (_ == True) ^ True}"
)]
// A `where` predicate extends to the closing `}`, so a disjunction needs no parentheses.
#[case::disjunction(
    "z: {Int where _ == 1 or _ == 2} = 3",
    "annotated as {Int where _ == 1 or _ == 2}"
)]
fn a_type_is_written_in_chl(#[case] code: &str, #[case] written: &str) {
    check_compile_error(&format!("{code}\n1\n"), written);
}

/// An inference variable is written in the checker's notation, so its two occurrences
/// read as one type.
#[test]
fn an_inference_variable_keeps_its_identity() {
    let code = indoc! {"
        def f(T, x: T) => T:
            x
        z: Int = f
        1
    "};
    let payload = std::panic::catch_unwind(|| run_pipeline(code)).expect_err("a mismatch");
    let msg = panic_message(&*payload);
    let inferred = msg
        .split("inferred as ")
        .nth(1)
        .and_then(|rest| rest.lines().next())
        .unwrap_or_else(|| panic!("an annotation mismatch; got: {msg}"));
    let (domain, codomain) = inferred
        .split_once(" => ")
        .unwrap_or_else(|| panic!("a function; got: {inferred}"));
    assert!(domain.starts_with("‹?"), "a variable; got: {inferred}");
    assert_eq!(domain, codomain);
}

/// A sum's witness read outside the sum is the keys of the value it is projected through,
/// written as the program wrote that value: a loop source's `elements` call is the
/// collection it iterates.
#[test]
fn a_projected_witness_names_the_collection_it_reads() {
    check_compile_error(
        indoc! {"
            c = sum([1]) > 0
            ys = [x for x in box([1, 2])] if c else [x for x in box([1, 2, 3])]
            sum(ys)
        "},
        "Conflicting Domains: ‹the keys of box([1, 2])› vs ‹the keys of box([1, 2, 3])›",
    );
}
