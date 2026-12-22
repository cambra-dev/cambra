//! Membership `e in c` and `e not in c` (`docs/chl-spec.md`, "Membership expressions
//! \[Decided\]"), and `len(c)` (`docs/chl-spec.md`, "7.1 Aggregates").
//!
//! Both count the items that iterating `c` yields: membership counts those equal to `e`, and
//! `len` counts them all. Iteration binds a collection's values, so membership in a map's or a
//! set's keys is written `k in keys(m)`.

use indoc::indoc;
use rstest_log::rstest;

use super::helpers::*;

/// A program whose one sink is `out`, with `body` the statements after its declaration.
fn with_out(body: &str) -> String {
    format!("out = test_sink()\n{body}\n")
}

#[rstest]
#[case::in_a_list(
    "out << (2 in [1, 2, 3], 5 in [1, 2, 3])",
    "[(): (_0: true, _1: false)]"
)]
#[case::not_in_a_list(
    "out << (2 not in [1, 2, 3], 5 not in [1, 2, 3])",
    "[(): (_0: false, _1: true)]"
)]
#[case::not_of_in("out << (not 2 in [1, 2, 3])", "[(): false]")]
#[case::an_empty_list("out << (1 in [], 1 not in [])", "[(): (_0: false, _1: true)]")]
#[case::a_map_s_keys(
    "out << (\"a\" in keys(map([(\"a\", 1)])), \"b\" in keys(map([(\"a\", 1)])))",
    "[(): (_0: true, _1: false)]"
)]
#[case::a_set_s_keys(
    "out << (3 in keys(set([3, 3, 4])), 5 in keys(set([3, 4])))",
    "[(): (_0: true, _1: false)]"
)]
#[case::a_map_s_values("out << (10 in values(map([(\"a\", 10)])))", "[(): true]")]
#[case::a_composite_item(
    "out << ((1, \"x\") in [(1, \"x\"), (2, \"y\")], (1, \"y\") in [(1, \"x\")])",
    "[(): (_0: true, _1: false)]"
)]
#[case::a_composite_key(
    "out << ((1, \"x\") in keys(map([((1, \"x\"), 5)])), (2, \"x\") in keys(map([((1, \"x\"), 5)])))",
    "[(): (_0: true, _1: false)]"
)]
#[case::a_comprehension_s_items(
    "out << (4 in [x * 2 for x in [1, 2]], 3 in [x * 2 for x in [1, 2]])",
    "[(): (_0: true, _1: false)]"
)]
#[case::in_a_guard(
    "out << sum([1 for k in [\"a\", \"q\", \"b\"] if k in [\"a\", \"b\"]])",
    "[(): 2]"
)]
#[case::in_a_guard_over_a_map_s_keys(indoc! {r#"
    m = map([("a", 1), ("b", 2)])
    out << sum([1 for k in ["a", "q", "b"] if k in keys(m)])
"#}, "[(): 2]")]
#[case::not_in_a_guard_over_a_set_s_keys(indoc! {r#"
    s = set(["a", "b"])
    out << sum([1 for k in ["a", "q", "b"] if k not in keys(s)])
"#}, "[(): 1]")]
#[case::in_an_element(
    "out << sum([1 if x in [2, 4] else 0 for x in [1, 2, 3, 4]])",
    "[(): 2]"
)]
#[case::in_a_def(indoc! {r#"
    def has(c, k):
        k in c
    out << (has([1, 2], 2), has(["a"], "b"))
"#}, "[(): (_0: true, _1: false)]")]
#[case::a_boxed_list(indoc! {r#"
    bl: List(String) = box(["a", "b"])
    out << ("a" in bl, sum([1 for k in ["a", "q"] if k in bl]))
"#}, "[(): (_0: true, _1: 1)]")]
#[case::a_boxed_map_s_keys(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1)]))
    ks = keys(bm)
    out << ("a" in keys(bm), sum([1 for k in ["a", "q"] if k in ks]))
"#}, "[(): (_0: true, _1: 1)]")]
#[case::a_map_of_lists(indoc! {r#"
    m = map([("a", box([1, 2])), ("b", box([3]))])
    out << sum([1 for xs in m if 2 in xs])
"#}, "[(): 1]")]
#[case::combined(indoc! {r#"
    m: Map(String, List(Int)) = box(map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))]))
    allowed = ["a", "c", "z"]
    out << sum([len(m[k]!) for k in keys(m) if k in allowed])
"#}, "[(): 2]")]
#[case::sizes_of_lists_holding_2(indoc! {r#"
    m = map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))])
    out << [len(xs) for xs in m if 2 in xs]
"#}, "[(): [\"a\": 2]]")]
fn membership(#[case] body: &str, #[case] expected: &str) {
    check_sink(&with_out(body), expected);
}

#[rstest]
#[case::a_list("out << len([1, 2, 3])", "[(): 3]")]
#[case::an_empty_list("out << len([])", "[(): 0]")]
#[case::a_filtered_comprehension("out << len([x for x in [1, 2, 3] if x > 1])", "[(): 2]")]
#[case::an_empty_filter("out << len([x for x in [1, 2, 3] if x > 5])", "[(): 0]")]
#[case::a_map("out << len(map([(\"a\", 1), (\"b\", 2)]))", "[(): 2]")]
#[case::a_set_of_repeats("out << len(set([1, 1, 2]))", "[(): 2]")]
#[case::an_empty_map(indoc! {r#"
    m: Map(String, Int) = empty_map()
    out << len(m)
"#}, "[(): 0]")]
#[case::a_boxed_map(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1), ("b", 2)]))
    out << len(bm)
"#}, "[(): 2]")]
#[case::a_composite_keyed_map("out << len(map([((1, \"x\"), 5), ((1, \"y\"), 6)]))", "[(): 2]")]
#[case::a_map_of_groups(indoc! {r#"
    g = groupby([1, 2, 3, 4, 5], \x -> x > 3)
    out << (len(g), sum([len(grp) * len(grp) for grp in g]))
"#}, "[(): (_0: 2, _1: 13)]")]
#[case::in_a_def(indoc! {r#"
    def size(c):
        len(c)
    out << (size([1, 2]), size(["a"]))
"#}, "[(): (_0: 2, _1: 1)]")]
#[case::emptiness("out << (len([]) == 0, len([1]) == 0)", "[(): (_0: true, _1: false)]")]
#[case::a_comparison_waits_for_the_count("out << (len([1, 2, 3]) > 2)", "[(): true]")]
fn length(#[case] body: &str, #[case] expected: &str) {
    check_sink(&with_out(body), expected);
}

/// Each feature inside a transaction over a cell. A sink fed in a transaction is keyed by the
/// transaction.
#[rstest]
#[case::membership_in_a_list_cell(indoc! {r#"
    xs: Cell(List(String)) := box(["a", "b"])
    out = test_sink()
    with begin():
        out << ("a" in xs, "z" in xs)
"#}, "[(_0: true, _1: false)]")]
#[case::membership_in_a_guard(indoc! {r#"
    xs: Cell(List(String)) := box(["a", "b"])
    out = test_sink()
    with begin():
        out << sum([1 for k in ["a", "q", "b"] if k in xs])
"#}, "[2]")]
#[case::membership_in_a_map_cell_s_keys(indoc! {r#"
    m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    with begin():
        out << ("a" in keys(m), "z" not in keys(m))
"#}, "[(_0: true, _1: true)]")]
#[case::membership_in_bound_keys(indoc! {r#"
    m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    with begin():
        ks = keys(m)
        out << sum([1 for k in ["a", "q", "b"] if k in ks])
"#}, "[2]")]
#[case::membership_in_an_empty_map_cell(indoc! {r#"
    m: Cell(Map(String, Int)) := empty_map()
    out = test_sink()
    with begin():
        out << ("a" in keys(m))
"#}, "[false]")]
#[case::a_count_of_a_map_cell(indoc! {r#"
    m: Cell(Map(String, List(Int))) := box(map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))]))
    out = test_sink()
    with begin():
        out << sum([len(m[k]!) for k in keys(m)])
"#}, "[3]")]
fn in_a_transaction(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// `check_sink(code, expected)` fails: a pinned compiler bug, which a fix turns into a passing
/// case above.
fn still_fails(code: &str, expected: &str) {
    let outcome = std::panic::catch_unwind(|| check_sink(code, expected));
    assert!(
        outcome.is_err(),
        "the program now answers {expected}; move it to the passing cases:\n{code}"
    );
}

/// Pinned compiler bugs that `in` and `len` reach, each also reached without them.
///
/// - `keys` of a sum (a boxed map, a map cell) written inside a comprehension's guard is refused
///   with "Collection domains have no common answer", as is
///   `sum([1 for y in keys(bm) if y == k]) > 0` there. Binding `keys(bm)` to a name outside the
///   loop compiles.
/// - `keys` of a sum compared to the loop's binder inside a comprehension's element panics at run
///   time iterating the key type's whole extent, as `sum([sum([1 for y in keys(bm) if y == k])
///   for k in ks])` does.
/// - A function that iterates a map cell passed to it, called in a transaction after another
///   transaction writes the cell, panics in the transaction phase ("the code around a store reads
///   its keys outside every `with begin():` block"); `len(m)` is such a call, as is a `def` of
///   one's own.
/// - A map literal of boxed sets, iterated with each set's keys counted, does not compile, with
///   `len` or with the count written out.
/// - A comprehension over a `groupby` result whose guard iterates the group panics in lambda
///   elimination of the guard's refinement predicate, with `in` or with the count written out.
/// - A comprehension over `keys` of a map cell, in a transaction, whose guard reads a list bound
///   outside the transaction does not compile, with `in` or with the count written out.
#[rstest]
#[case::keys_of_a_sum_in_a_guard(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    out << sum([1 for k in ["a", "q", "b"] if k in keys(bm)])
"#}, "[(): 2]")]
#[case::keys_of_a_sum_in_a_guard_counted(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    out << sum([1 for k in ["a", "q", "b"] if sum([1 for y in keys(bm) if y == k]) > 0])
"#}, "[(): 2]")]
#[case::keys_of_a_cell_in_a_guard(indoc! {r#"
    m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    with begin():
        out << sum([1 for k in ["a", "q", "b"] if k in keys(m)])
"#}, "[2]")]
#[case::keys_of_a_sum_in_an_element(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    out << sum([1 if k in keys(bm) else 0 for k in ["a", "q", "b"]])
"#}, "[(): 2]")]
#[case::keys_of_a_sum_in_an_element_counted(indoc! {r#"
    bm: Map(String, Int) = box(map([("a", 1), ("b", 2)]))
    out = test_sink()
    out << sum([sum([1 for y in keys(bm) if y == k]) for k in ["a", "q", "b"]])
"#}, "[(): 2]")]
#[case::len_of_a_written_cell(indoc! {r#"
    m: Cell(Map(String, Int)) := box(map([("a", 1)]))
    out = test_sink()
    with begin():
        m["b"] := 2
    with begin():
        out << len(m)
"#}, "[2]")]
#[case::a_def_iterating_a_written_cell(indoc! {r#"
    def size(c: Map(String, Int)) => Int:
        sum([1 for _ in c])
    m: Cell(Map(String, Int)) := box(map([("a", 1)]))
    out = test_sink()
    with begin():
        m["b"] := 2
    with begin():
        out << size(m)
"#}, "[2]")]
#[case::a_cell_s_keys_filtered_by_a_list(indoc! {r#"
    m: Cell(Map(String, List(Int))) := box(map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))]))
    allowed = ["a", "c"]
    out = test_sink()
    with begin():
        out << sum([len(m[k]!) for k in keys(m) if k in allowed])
"#}, "[2]")]
#[case::a_cell_s_keys_filtered_by_a_list_counted(indoc! {r#"
    m: Cell(Map(String, List(Int))) := box(map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))]))
    allowed = ["a", "c"]
    out = test_sink()
    with begin():
        out << sum([sum([1 for x in m[k]!]) for k in keys(m) if sum([1 for a in allowed if a == k]) > 0])
"#}, "[2]")]
#[case::a_map_of_sets(indoc! {r#"
    m = map([("a", box(set([1, 2]))), ("b", box(set([3])))])
    out = test_sink()
    out << sum([len(keys(s)) for s in m])
"#}, "[(): 3]")]
#[case::a_map_of_sets_counted(indoc! {r#"
    m = map([("a", box(set([1, 2]))), ("b", box(set([3])))])
    out = test_sink()
    out << sum([sum([1 for _ in keys(s)]) for s in m])
"#}, "[(): 3]")]
#[case::a_group_in_a_guard(indoc! {r#"
    g = groupby([1, 2, 3, 4, 5], \x -> x > 3)
    out = test_sink()
    out << sum([1 for grp in g if 4 in grp])
"#}, "[(): 1]")]
#[case::a_group_in_a_guard_counted(indoc! {r#"
    g = groupby([1, 2, 3, 4, 5], \x -> x > 3)
    out = test_sink()
    out << sum([1 for grp in g if sum([1 for x in grp if x == 4]) > 0])
"#}, "[(): 1]")]
fn pinned(#[case] code: &str, #[case] expected: &str) {
    still_fails(code, expected);
}

/// A pinned compiler bug that only the debug build's scope check reports: iterating `m[k]!` inside
/// a comprehension over `keys(m)`, where `m` is a map literal of boxed lists, leaves a type reading
/// the loop's binder where nothing binds it after lambda elimination. With debug assertions off,
/// the program answers correctly. Annotating `m` and boxing it compiles in both builds.
#[cfg(debug_assertions)]
#[rstest]
#[case::a_count_over_a_literal_map_s_entries(indoc! {r#"
    m = map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))])
    out = test_sink()
    out << sum([len(m[k]!) for k in keys(m)])
"#}, "[(): 3]")]
#[case::a_count_over_a_literal_map_s_entries_counted(indoc! {r#"
    m = map([("a", box([1, 2])), ("b", box([3])), ("c", box([]))])
    out = test_sink()
    out << sum([sum([1 for x in m[k]!]) for k in keys(m)])
"#}, "[(): 3]")]
fn pinned_in_debug_builds(#[case] code: &str, #[case] expected: &str) {
    still_fails(code, expected);
}

/// Programs that the interim rules refuse. Iteration binds values, so a set's items are `unit`
/// and a map's items are its values. A refinement predicate and a guard that use `in` are
/// `[Decided]` and not implemented.
#[rstest]
#[case::a_key_in_a_set(indoc! {r#"
    s = set(["a", "b"])
    ("a" in s)
"#}, "operand 2 is String, but the only type accepted there is {}")]
#[case::an_entry_in_a_map(indoc! {r#"
    m = map([("a", 1)])
    (("a", 1) in m)
"#}, "but the only type accepted there is Int")]
#[case::a_refinement_predicate(indoc! {r#"
    ks = ["a", "b"]
    Key = {String where _ in ks}
    k: Key = "a"
    k
"#}, "Annotation mismatch")]
#[case::a_guard_gives_no_key_evidence(indoc! {r#"
    m = map([("a", 1), ("b", 2)])
    sum([m[k]! for k in ["a", "q"] if k in keys(m)])
"#}, "no case for `Option::none`")]
fn refused(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}
