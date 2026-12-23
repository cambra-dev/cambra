//! Multi-generator comprehensions / joins, aggregates, group-by, and the
//! `test_new_compile` symbolic-CCL parity matrix (asserting both the lowered
//! CCL shape and the runtime tile).

use smol_str::SmolStr;
use std::collections::HashMap;
use std::sync::PoisonError;
use std::time::Duration;

use bit_set::BitSet;
use cambra::ccl::Type;
use cambra::ccl::context::GlobalContext;
use cambra::interpreter::tile_operators::scalar_tile_to_column_value;
use cambra::interpreter::{
    BaseType, ColumnValue, Extent, Predicate, TestDataSource, Tile, Value, sort_function_by_domain,
};
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;

fn planned_algebra(code: &str) -> String {
    use cambra::ccl::context::{CompileResultExt, compile_program};
    use cambra::ccl::{load::LoadedProgram, symbolic::symbolic};

    let program = LoadedProgram::test(code);
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    symbolic(&compiled.ast)
}

// ---------------------------------------------------------------------------
// Multi-generator comprehensions / joins
// ---------------------------------------------------------------------------
//
// The join tests check only the values of the resulting collection
// because the input key domain (cross-product indices) is an implementation
// detail.

// 30s: among the heaviest compiles here; reaches ~9.5s wall on a slow CI VM, so 10s would flake.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case(
    "[x + y for x in ['a', 'b'] for y in ['c', 'd', 'e']]",
    Tile::strings(&["ac", "ad", "ae", "bc", "bd", "be"])
)]
#[case(
    "[x + '_' for x in ['a', 'b'] for y in [True, False]]",
    Tile::strings(&["a_", "a_", "b_", "b_"])
)]
#[case(
    "[x + z + y for x in ['a', 'b'] for y in ['c', 'd'] for z in ['e', 'f']]",
    Tile::strings(&["aec", "afc", "aed", "afd", "bec", "bfc", "bed", "bfd"])
)]
#[case(
    "[x + y for x in ['a', 'b', 'c'] for y in ['b', 'c', 'e', 'f'] if x == y]",
    Tile::strings(&["bb", "cc"])
)]
#[case(
    "[x + y for x in [1, 1] for y in [2, 2, 3] if x + 1 == y]",
    Tile::Scalar(ColumnValue::ints(vec![3, 3, 3, 3]))
)]
#[case(
    "[x for x in [y for y in ['a', 'b', 'c', 'd'] if y != 'b'] if x < 'c']",
    Tile::strings(&["a"])
)]
#[case(
    "[x + y for x in ['a', 'b', 'c'] for y in ['b', 'c', 'd'] if x < y]",
    Tile::strings(&["ab", "ac", "ad", "bc", "bd", "cd"])
)]
#[case(
    "[x + y for x in ['a', 'b'] for y in ['c', 'd'] if x == y]",
    Tile::strings(&[])
)]
#[case(
    "[x + y + z for x in ['a', 'b'] for y in ['b', 'c'] for z in ['b', 'c'] if x != y if y == z]",
    Tile::strings(&["abb", "acc", "bcc"])
)]
#[case(
    "[x + y for x in ['a', 'b', 'c'] for y in ['a', 'b', 'c'] if x == y if x < 'c']",
    Tile::strings(&["aa", "bb"])
)]
#[case(
    "y = 'b'; [x for x in ['a', 'b', 'c'] for z in ['b', 'c'] if x == y]",
    Tile::strings(&["b", "b"])
)]
#[case(
    indoc::indoc! {r#"
        [a + b
                for a in [c + d for c in ['a'] for d in ['b', 'c'] if c < d]
                for b in [e + f for e in ['d', 'e'] for f in ['f'] if e < f]
            if a != b]"#},
    Tile::strings(&["abdf", "abef", "acdf", "acef"])
)]
#[case(
    "a = [1,2]; b = [10, 20]; [x + y for x in a for y in b]",
    Tile::Scalar(ColumnValue::ints(vec![11, 21, 12, 22]))
)]
#[case(
    "a = [1,2]; b = [10, 20]; [x + y for x in a for y in b if x == y // 10]",
    Tile::Scalar(ColumnValue::ints(vec![11, 22]))
)]
// Probe for a suspicious `zip`-substitution in the optimizer that
// `case_27` of `test_new_compile` (above) hinted at: under inference's
// tighter types, the optimizer rewrote a `cross × filter[a==b]` shape
// into `(.0, .1) ▷ zip`. That happens to be sound when the two
// iterables align element-wise, but `[1, 3] × [1, 2, 3] if a == b`
// breaks that alignment — the only equal pairs are `(1, 1)` and
// `(3, 3)`, so the correct answer is `[2, 6]`, not `zip`'s
// `[(1,1), (3,2)] ▷ filter → [(1,1)] → [2]`.
#[case(
    "[a + b for a in [1, 3] for b in [1, 2, 3] if a == b]",
    Tile::Scalar(ColumnValue::ints(vec![2, 6]))
)]
fn test_joins(#[case] code: &str, #[case] expected: Tile) {
    let result = sort_function_by_domain(run_pipeline(code));
    match result {
        Tile::DataFunction { codomain, .. } => {
            assert_eq!(scalar_tile_to_column_value(*codomain), expected);
        }
        other => panic!("expected collection, got: {other:?}"),
    }
}

/// A join's equality side holding a union is planned as a lifted term: the union is iterated, and
/// the pairs `(1, 3)` and `(2, 4)` give 3 + 8.
#[test]
fn a_join_side_holding_a_union() {
    check_scalar(
        "sum([a * b for a in [1, 2, 3] for b in [1, 2, 3, 4] if a + sum([1] ++ [1]) == b])",
        Value::int(11),
    );
}

/// A predicate over several arms of a hash join is reindexed onto the join's flat domain: its
/// `zip` application and the tuple of projections under it are rebuilt against that domain. The
/// predicate keeps `x = z ∈ {2, 3}` with `y = 10z`, giving `(2 + 20 + 2) + (3 + 30 + 3)`.
#[test]
fn a_multi_arm_predicate_on_a_hash_join() {
    check_scalar(
        indoc! {"
            sum([x + y + z
                for x in [1, 2, 3] for y in [30, 20, 10] for z in [1, 2, 3]
                if x == z if y == z * 10 if y - x > 15])
        "},
        Value::int(60),
    );
}

// ---------------------------------------------------------------------------
// Aggregates
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum([1,2,3])", Value::int(6))]
#[case("max([x + 1 for x in [1,2,3]])", Value::int(4))]
#[case("max([x + sum([1,2,3]) for x in [1,2,3]])", Value::int(9))]
// `Bool` is `Orderable`, with `False < True` (`docs/chl-spec.md`, "Trait requirements").
#[case("max([False, True, False])", Value::Bool(true))]
#[case("max([False, False])", Value::Bool(false))]
#[case("min([False, True, False])", Value::Bool(false))]
#[case("min([True, True])", Value::Bool(true))]
#[case("min([x + 1 for x in [1,2,3]])", Value::int(2))]
#[case("min([x + sum([1,2,3]) for x in [1,2,3]])", Value::int(7))]
#[case("min([-3, 5, 0])", Value::int(-3))]
#[case("min([7])", Value::int(7))]
fn test_aggregates(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Groupby
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    "[sum(x) for x in groupby([2,3,4,5], \\x -> x // 2)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![1, 2])), Box::new(Tile::Scalar(ColumnValue::ints(vec![5, 9]))), Predicate::True, BitSet::new())
)]
#[case(
    "[sum(x) for x in groupby([y + 10 for y in [2,3,4,5,6] if y < 6], \\x -> x // 2)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![6, 7])), Box::new(Tile::Scalar(ColumnValue::ints(vec![25, 29]))), Predicate::True, BitSet::new())
)]
// A filter over an **unmapped** source, keyed by the identity. `case_2` above filters too,
// but its comprehension maps (`y + 10`) and its key computes (`x // 2`), and either is
// enough to keep the group predicate off the shape this reaches: the predicate compiled at
// a base another refinement narrowed, whose own reads are the source collection. Declaring
// a compiled predicate the data function it is fixed it; before that, this met its own
// source at the incomparable kind at the post-planning wall.
#[case(
    "[sum(x) for x in groupby([x for x in [1,2,3] if x > 1], \\x -> x)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![2, 3])), Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))), Predicate::True, BitSet::new())
)]
fn test_groupby(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// A key function whose filtered comprehension reads a binding outside the group-by. The
/// comprehension's type names that binding, so the partition planning builds reads it too.
/// The fragment can read the name only in a type slot, not in its term.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Keys 5, 3, 0, 0: groups {1}, {2}, {3, 4}.
#[case::filtered_by_the_element(indoc! {r"
    ys = [1, 2, 3]
    sum([max(g) for g in groupby([1, 2, 3, 4], \x -> sum([z for z in ys if z > x]))])
"}, 7)]
// Keys 3, 4, 4, 5: groups {1}, {2, 3}, {4}.
#[case::filtered_by_another_binding(indoc! {r"
    ys = [1, 2, 3]
    k = 2
    sum([max(g) for g in groupby([1, 2, 3, 4], \x -> sum([z for z in ys if z > k]) + x // 2)])
"}, 8)]
fn a_group_by_key_filters_a_binding_outside_it(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

// A group-by whose element type is a singleton refinement (`[1]`, `[1, 1]`) keys the same
// as one whose elements only share a base type (`[1, 2]`). The singleton rides the group
// key's lower bounds, which a domain's reading meets
// (`src/ccl/design/type-inference.md`, "The collapse happens at the position").
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case(
    "[sum(x) for x in groupby([1], \\x -> x)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![1])), Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))), Predicate::True, BitSet::new())
)]
#[case(
    "[sum(x) for x in groupby([1, 1], \\x -> x)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![1])), Box::new(Tile::Scalar(ColumnValue::ints(vec![2]))), Predicate::True, BitSet::new())
)]
#[case(
    "[sum(x) for x in groupby([1, 2], \\x -> x)]",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![1, 2])), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2]))), Predicate::True, BitSet::new())
)]
fn a_groupby_over_a_singleton_element_literal(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// `set([…])` is a deduplicating re-keying constructor: the distinct
// elements become the present keys, each mapped to `unit` (the `Set(K) =
// Map(K, unit)` payload). Duplicate elements collapse via the `Drain` aggregate.
// See `src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby`
// now, constant-folding later".
//
// The domain (key) order is hash-nondeterministic and the uniform `Units`
// codomain isn't normalized by `sort_function_by_domain`, so compare the
// sorted key column and assert the codomain is `n` units.
fn check_set_keys(code: &str, sorted_keys: Tile, n: usize) {
    let Tile::DataFunction {
        domain, codomain, ..
    } = run_pipeline(code)
    else {
        panic!("`set` must build a Function");
    };
    let got = match *domain {
        Tile::Scalar(ColumnValue::Ints(v)) => {
            let mut v = v.as_small().unwrap().to_vec();
            v.sort_unstable();
            Tile::Scalar(ColumnValue::ints(v))
        }
        Tile::Scalar(ColumnValue::Strings(mut v)) => {
            v.sort_unstable();
            Tile::Scalar(ColumnValue::Strings(v))
        }
        units @ Tile::Scalar(ColumnValue::Units(_)) => units,
        other => panic!("unexpected key column: {other:?}"),
    };
    // Sorted but **not** deduplicated: deduplication is what is under test, so
    // normalizing it away here would leave the key column unasserted and only the
    // `Units(n)` codomain catching a `set` that kept its duplicates.
    assert_eq!(got, sorted_keys, "deduplicated keys");
    assert_eq!(
        *codomain,
        Tile::Scalar(ColumnValue::Units(n)),
        "unit payload"
    );
}

#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("set([1,2,2,3])", Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])), 3)]
#[case("set([3,1,2,1,3])", Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])), 3)]
#[case("set(['a','b','a'])", Tile::strings(&["a", "b"]), 2)]
// A literal whose elements share one singleton type keys like any other
// ([`a_groupby_over_a_singleton_element_literal`] carries the group-by it is built on).
#[case("set([1])", Tile::Scalar(ColumnValue::ints(vec![1])), 1)]
#[case("set([1, 1])", Tile::Scalar(ColumnValue::ints(vec![1])), 1)]
#[case::over_a_named_collection(indoc! {r#"
    t = [1, 2, 2, 3]
    set(t)
"#}, Tile::from_ints(vec![1, 2, 3]), 3)]
// Iterating a set reads its values, which are all `()`, so a set of a set has the one key `()`.
#[case::nested("set(set([1, 2, 2, 3]))", Tile::Scalar(ColumnValue::Units(1)), 1)]
#[case::nested_through_a_name(indoc! {r#"
    s = set([1, 2, 2, 3])
    set(s)
"#}, Tile::Scalar(ColumnValue::Units(1)), 1)]
#[case::nested_over_a_named_collection(indoc! {r#"
    t = [1, 2, 2, 3]
    set(set(t))
"#}, Tile::Scalar(ColumnValue::Units(1)), 1)]
fn test_set(#[case] code: &str, #[case] sorted_keys: Tile, #[case] n: usize) {
    check_set_keys(code, sorted_keys, n);
}

// `map([…])` is the value-carrying re-keying constructor: the distinct first
// components become the present keys, each mapped to its entry's second component
// via the `Sole` collapse. Same shape as `set` above at a different collapse
// (`src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby` now,
// constant-folding later").
//
// Key order is hash-nondeterministic, so compare entries sorted by key — sorting the
// key column alone would break its pairing with the value column, which is the thing
// under test.
fn check_map_entries(code: &str, mut expected: Vec<(Value, Value)>) {
    let Tile::DataFunction {
        domain, codomain, ..
    } = run_pipeline(code)
    else {
        panic!("`map` must build a Function");
    };
    let values @ Tile::Scalar(_) = *codomain else {
        panic!("`map`'s codomain must be a scalar column");
    };
    let mut got: Vec<(Value, Value)> = (0..domain.len())
        .map(|i| (domain.index_at(i), values.index_at(i)))
        .collect();
    got.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("comparable keys"));
    expected.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("comparable keys"));
    assert_eq!(got, expected, "keyed entries");
}

// The entry cases spell with `k: v` what the parenthesised cases spell with `(k, v)`:
// the entry pair is the two-tuple (`docs/chl-spec.md`, "2.4 Atoms"), so both reach `map`
// as the same list and nothing below the parser reads them differently.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("map([(1, 10), (2, 20)])", vec![(Value::int(1), Value::int(10)), (Value::int(2), Value::int(20))])]
#[case("map([(3, 30), (1, 10), (2, 20)])", vec![(Value::int(1), Value::int(10)), (Value::int(2), Value::int(20)), (Value::int(3), Value::int(30))])]
#[case("map([('a', 1), ('b', 2)])", vec![(Value::String("a".into()), Value::int(1)), (Value::String("b".into()), Value::int(2))])]
#[case("map([(1, 10)])", vec![(Value::int(1), Value::int(10))])]
#[case::entry_literal("map([1: 10, 2: 20])", vec![(Value::int(1), Value::int(10)), (Value::int(2), Value::int(20))])]
#[case::entry_comprehension("map([k: k * 10 for k in [1, 2]])", vec![(Value::int(1), Value::int(10)), (Value::int(2), Value::int(20))])]
fn test_map(#[case] code: &str, #[case] expected: Vec<(Value, Value)>) {
    check_map_entries(code, expected);
}

// BUG: a repeated key gives one group two entries, which `Sole` rejects at runtime. The spec makes
// a duplicate key in a map literal a *compile-time* error; enforcing it here is later
// than that, because only the key values decide it and planning's constant fold stops at
// the scalar (`src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby`
// now, constant-folding later"). `set` has no such fault — `Drain` absorbs duplicates,
// which is set semantics.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[should_panic(expected = "elements under one key")]
fn bug_duplicate_constant_map_key_panics_instead_of_compile_error() {
    run_pipeline("map([(1, 10), (2, 20), (1, 99)])");
}

// A `set(…)` value **nested as another comprehension's source**, read only for its keys:
// the element ignores the value, so the source survives only in its domain's membership
// refinement, and planning enumerates the members. Over a named collection, the source planning
// builds is headed by the name rather than an `iterate`, and the cleanup after planning keeps it
// all the same.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case::literal("sum([1 for k in set([1,2,2,3])])", 3)]
#[case::over_a_named_collection(indoc! {r#"
    t = [1, 2, 2, 3]
    sum([1 for k in set(t)])
"#}, 3)]
#[case::nested_over_a_named_collection(indoc! {r#"
    t = [1, 2, 2, 3]
    sum([1 for k in set(set(t))])
"#}, 1)]
#[case::nested_through_a_name(indoc! {r#"
    s = set([1, 2, 2, 3])
    sum([1 for k in set(s)])
"#}, 1)]
fn a_set_nested_as_a_comprehension_source_is_driven(#[case] code: &str, #[case] count: i64) {
    check_scalar(code, Value::int(count));
}

/// A set of a set fed to a sink. The outer set's key domain reads the inner set through a binder,
/// the temporary a literal is bound to or the name `t`, inside lambda bodies whose types are still
/// variables while the feed is typed. The binder's discharge, as the fed value leaves its scope,
/// reaches those variables (`Subst::under_binder`).
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_set_of_a_literal_s_set_fed_to_a_sink() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            out << set(set([1, 2, 2, 3]))
        "#},
        "[(): [(): ()]]",
    );
}

/// [`a_set_of_a_literal_s_set_fed_to_a_sink`] over a named collection.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_set_of_a_named_set_fed_to_a_sink() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            t = [1, 2, 2, 3]
            out << set(set(t))
        "#},
        "[(): [(): ()]]",
    );
}

// A bare `groupby(…)` is driven: the program tail is a chain head, which is where planning puts
// the iteration site, so the shape the nested source lacks is present here.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_bare_groupby_tail_is_driven() {
    run_pipeline("groupby([1,2,3,4], \\y -> y // 2)");
}
// 30s: among the heaviest compiles here; like `test_joins`, reaches ~9.5s wall on a slow CI VM.
#[rstest]
#[timeout(Duration::from_secs(30))]
// A literal's singleton refinement is erased before planning
// (`crate::ccl::erase_refinements`), which keeps refinements on data function domains only.
#[case(
    "1",
    "1:Int",
    Tile::Scalar(ColumnValue::ints(vec![1]))
)]
// Closed arithmetic reaches op conversion as the literal it computes, a whole chain of it
// in one planning pass (`src/ccl/planning/const_fold.rs`), so what these two pin is a
// symbolic form with no operator left in it. The cases below keep `add`, `eq` and `gt`
// because a binder is among their operands; `mul` is pinned at run time by
// `scalars_collections.rs`'s `arithmetic_and_comparison_on_computed_operands`.
#[case("1 + 2", "3:Int", Tile::Scalar(ColumnValue::ints(vec![3])))]
#[case(
    "1 + 2 - 3 * 4",
    "-9:Int",
    Tile::Scalar(ColumnValue::ints(vec![-9]))
)]
#[case(
    "[1,2,3]",
    "iterate ≫ [1, 2, 3]:(0..3 ⤇ Int)",
    make_int_list(&[1,2,3])
)]
#[case(
    "x = [1,2,3]; x",
    indoc::indoc! {r#"
        let x : (0..3 ⤇ Int) = iterate ≫ [1, 2, 3]
        in x:(0..3 ⤇ Int)"#},
    make_int_list(&[1,2,3])
)]
#[case(
    "x = [1,2,3]; [y + 10 for y in x]",
    indoc::indoc! {r#"
        let x : (0..3 ⤇ Int) = iterate ≫ [1, 2, 3]
        in x ≫ (id, 10 ▷ const) ▷ zip ≫ add:(0..3 ⤇ Int)"#},
    make_int_list(&[11,12,13])
)]
#[case(
    "[x + 10 + x for x in [1,2,3]]",
    "iterate ≫ [1, 2, 3] ≫ ((id, 10 ▷ const) ▷ zip ≫ add, id) ▷ zip ≫ add:(0..3 ⤇ Int)",
    make_int_list(&[12,14,16])
)]
// The use of `y` is folded to the literal `y` is bound to; the binding itself stays,
// nothing eliminating a `let` whose body no longer reads it.
#[case(
    "y = 10; [x + y for x in [1,2,3]]",
    indoc::indoc! {r#"
        let y : Int = 10
        in iterate ≫ [1, 2, 3] ≫ (id, 10 ▷ const) ▷ zip ≫ add:(0..3 ⤇ Int)"#},
    make_int_list(&[11,12,13])
)]
#[case(
    "[x for x in [False,True] if x]",
    "iterate ▷ ([false, true] ▷ restrict) ≫ cast([false, true]):({0..2 | __elem ▷ [false, true]} ⤇ Bool)",
    Tile::data_function(Tile::from_indices(vec![1]), Box::new(Tile::Scalar(ColumnValue::Bools(vec![true; 1]))), Predicate::True, BitSet::new()),
)]
#[case(
    "[x + 10 for x in [1,2,3] if x == 2]",
    "iterate ▷ (([1, 2, 3] ≫ (id, 2 ▷ const) ▷ zip ≫ eq) ▷ restrict) ≫ cast([1, 2, 3] ≫ (id, 10 ▷ const) ▷ zip ≫ add):({0..3 | __elem ▷ ([1, 2, 3] ≫ (id, 2 ▷ const) ▷ zip ≫ eq)} ⤇ Int)",
    Tile::data_function(Tile::from_indices(vec![1]), Box::new(Tile::Scalar(ColumnValue::ints(vec![12]))), Predicate::True, BitSet::new()),
)]
#[case(
    "[x + y for x in [1,2,3] for y in [10,20]]",
    "iterate ≫ (.0 ≫ [1, 2, 3], .1 ≫ [10, 20]) ▷ zip ≫ add:((0..3, 0..2) ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0, 0, 1, 1, 2, 2])),
            ("_1".into(), Tile::from_indices(vec![0, 1, 0, 1, 0, 1])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![11, 21, 12, 22, 13, 23]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[(x, y) for x in [1,2,3] for y in [10,20]]",
    "iterate ≫ (.0 ≫ [1, 2, 3], .1 ≫ [10, 20]) ▷ zip:((0..3, 0..2) ⤇ (Int, Int))",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0, 0, 1, 1, 2, 2])),
            ("_1".into(), Tile::from_indices(vec![0, 1, 0, 1, 0, 1])),
        ])), Box::new( Tile::record(HashMap::from([
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![10, 20, 10, 20, 10, 20]))),
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1, 1, 2, 2, 3, 3]))),
        ]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x for x in [1,2,3] for y in [10,20]]",
    "iterate ≫ .0 ≫ [1, 2, 3]:((0..3, 0..2) ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0, 0, 1, 1, 2, 2])),
            ("_1".into(), Tile::from_indices(vec![0, 1, 0, 1, 0, 1])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 1, 2, 2, 3, 3]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y for x in [1,2,3] if x == 2 for y in [10,20] if y == 10]",
    "iterate ▷ ((((.0 ≫ [1, 2, 3], 2 ▷ const) ▷ zip ≫ eq, (.1 ≫ [10, 20], 10 ▷ const) ▷ zip ≫ eq) ▷ zip ≫ and) ▷ restrict) ≫ cast((.0 ≫ [1, 2, 3], .1 ≫ [10, 20]) ▷ zip ≫ add):({(0..3, 0..2) | __elem ▷ (((.0 ≫ [1, 2, 3], 2 ▷ const) ▷ zip ≫ eq, (.1 ≫ [10, 20], 10 ▷ const) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![1])),
            ("_1".into(), Tile::from_indices(vec![0])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![12]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    // An identity comprehension collapses to `iterate ≫ [1, 2, 3]`; because
    // `wrap_with_iterate` stamps its result `Data` (an iterated collection is,
    // by construction, a domain the runtime sweeps), it displays `⤇` in parity
    // with the bare list literal `[1, 2, 3]` (case above) it denotes.
    //
    // These are **post-planning** types, so a `⇒` here does not mean inference
    // typed the collection as a compute function: lambda elimination and planning are
    // denotation-preserving but *not* kind-preserving — a reconstructed type is
    // canonicalized to `Compute` (`Type::without_pi_names`; see
    // `src/ccl/design/type-inference.md`, "4.6 Data vs compute functions"). So
    // the cases that keep `⤇` are the ones whose type rides through unrebuilt,
    // and the `⇒` cases below are all functions planning restructured (the
    // `uncurry`/`map_domain` joins). Inference itself types every comprehension
    // here `⤇`, let-bound and multi-source sources included.
    "[x for x in [x for x in [x for x in [1,2,3]]]]",
    "iterate ≫ [1, 2, 3]:(0..3 ⤇ Int)",
    make_int_list(&[1,2,3])
)]
#[case(
    "[x for x in [y for y in [1,2,3] if y < 3] if x < 2]",
    indoc::indoc! {r#"
        let __anf : ({0..3 | __elem ▷ ([1, 2, 3] ≫ (id, 3 ▷ const) ▷ zip ≫ lt)} ⤇ Int) = iterate ▷ (([1, 2, 3] ≫ (id, 3 ▷ const) ▷ zip ≫ lt) ▷ restrict) ≫ cast([1, 2, 3])
        in iterate ▷ (([1, 2, 3] ≫ (id, 3 ▷ const) ▷ zip ≫ lt) ▷ restrict) ▷ ((__anf ≫ (id, 2 ▷ const) ▷ zip ≫ lt) ▷ restrict) ≫ cast(__anf):({0..3 | __elem ▷ ([1, 2, 3] ≫ (id, 3 ▷ const) ▷ zip ≫ lt), __elem ▷ (cast([1, 2, 3]) ≫ (id, 2 ▷ const) ▷ zip ≫ lt)} ⤇ Int)"#},
    make_int_list(&[1])
)]
#[case(
    "[(x, x) for x in [(x, x) for x in [1,2,3]]]",
    "iterate ≫ [1, 2, 3] ≫ (id, id) ▷ zip ≫ (id, id) ▷ zip:(0..3 ⤇ ((Int, Int), (Int, Int)))",
    Tile::data_function(Tile::from_indices(vec![0, 1, 2]), Box::new(Tile::record(HashMap::from([
            ("_1".into(), Tile::record(HashMap::from([
                ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
                ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            ]))),
            ("_0".into(), Tile::record(HashMap::from([
                ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
                ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            ]))),
        ]))), Predicate::True, BitSet::new())
)]
#[case(
    "[x + y for x in ['a', 'b'] for y in ['c', 'd', 'e']]",
    "iterate ≫ (.0 ≫ [\"a\", \"b\"], .1 ≫ [\"c\", \"d\", \"e\"]) ▷ zip ≫ concat:((0..2, 0..3) ⤇ String)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0, 0, 0, 1, 1, 1])),
            ("_1".into(), Tile::from_indices(vec![0, 1, 2, 0, 1, 2])),
        ])), Box::new(Tile::strings(&["ac", "ad", "ae", "bc", "bd", "be"])), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + 10 for x in testsource1() if x < 15]",
    "iterate ▷ ((source(testsource1) ≫ (id, 15 ▷ const) ▷ zip ≫ lt) ▷ restrict) ≫ cast(source(testsource1) ≫ (id, 10 ▷ const) ▷ zip ≫ add):({source(testsource1) | __elem ▷ (source(testsource1) ≫ (id, 15 ▷ const) ▷ zip ≫ lt)} ⤇ Int)",
    make_int_stream(&[10, 20])
)]
#[case("sum([1,2,3])", "(iterate ≫ [1, 2, 3]) ▷ sum:Int", Tile::Scalar(ColumnValue::ints(vec![6])))]
// The result is **data** (`⤇`): a comprehension over a `groupby` is a
// collection keyed by the group key, and elimination now carries that kind
// across instead of rebuilding the type as a bare combinator `⇒`.
#[case(
    "[sum(x) for x in groupby([1,2,3,4], \\y -> y // 2)]",
    // The final `sum`'s domain is the honest present-key domain — the key type refined
    // by membership in what this group-by's key morphism produces, rather than the old
    // imprecise total `Int` (see `src/ccl/design/collections.md`, "`groupby`'s exact
    // type"). It rides this type annotation only; it is never executed (the group-by
    // is realized as `converse`), and the compiled tile below is unchanged. The
    // morphism inside it stays **pointful** — planning point-frees the predicates it
    // reifies into a `Restrict`, and this one it never reaches.
    "(iterate ≫ [1, 2, 3, 4] ≫ (id, 2 ▷ const) ▷ zip ≫ floor_div) ▷ converse ≫ [1, 2, 3, 4] ▷ map ≫ sum:({Int | __elem ▷ ((λ __iter_record : 0..4 → __iter_record ▷ [1, 2, 3, 4] ▷ (λ y : Int → y // 2)) ▷ collection_contains)} ⤇ Int)",
    Tile::data_function(Tile::Scalar(ColumnValue::ints(vec![0, 1, 2])), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 5, 4]))), Predicate::True, BitSet::new()))]
#[case(
    "[x + y for x in [1,2,3] for y in [2,3,4,5] if x == y]",
    "(iterate ≫ [1, 2, 3] ≫ (iterate ≫ [2, 3, 4, 5]) ▷ converse) ▷ uncurry ▷ map_domain ≫ cast((.0 ≫ [1, 2, 3], .1 ≫ [2, 3, 4, 5]) ▷ zip ≫ add):({(0..3, 0..4) | __elem ▷ ((.0 ≫ [1, 2, 3], .1 ≫ [2, 3, 4, 5]) ▷ zip ≫ eq)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![1, 2])),
            ("_1".into(), Tile::from_indices(vec![0, 1])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![4, 6]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y for x in [1,2,3] for y in [2,3,4,5] if y == x]",
    "(iterate ≫ [1, 2, 3] ≫ (iterate ≫ [2, 3, 4, 5]) ▷ converse) ▷ uncurry ▷ map_domain ≫ cast((.0 ≫ [1, 2, 3], .1 ≫ [2, 3, 4, 5]) ▷ zip ≫ add):({(0..3, 0..4) | __elem ▷ ((.1 ≫ [2, 3, 4, 5], .0 ≫ [1, 2, 3]) ▷ zip ≫ eq)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![1, 2])),
            ("_1".into(), Tile::from_indices(vec![0, 1])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![4, 6]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y + 1 for x in [1,2,3] for y in [2,3,4,5] if y - 2 == x + 2]",
    "(iterate ≫ ([1, 2, 3], 2 ▷ const) ▷ zip ≫ add ≫ (iterate ≫ ([2, 3, 4, 5], 2 ▷ const) ▷ zip ≫ sub) ▷ converse) ▷ uncurry ▷ map_domain ≫ cast(((.0 ≫ [1, 2, 3], .1 ≫ [2, 3, 4, 5]) ▷ zip ≫ add, 1 ▷ const) ▷ zip ≫ add):({(0..3, 0..4) | __elem ▷ (((.1 ≫ [2, 3, 4, 5], 2 ▷ const) ▷ zip ≫ sub, (.0 ≫ [1, 2, 3], 2 ▷ const) ▷ zip ≫ add) ▷ zip ≫ eq)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::from_indices(vec![3])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y + z for x in [1] for y in [1, 2] for z in [1, 2, 3] if x == y and y == z]",
    "(iterate ≫ [1] ≫ ((iterate ≫ [1, 2] ≫ (iterate ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ map_domain ≫ .0 ≫ [1, 2]) ▷ converse) ▷ uncurry ▷ ([1] ▷ flatten_domain) ▷ map_domain ≫ cast(((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, .2 ≫ [1, 2, 3]) ▷ zip ≫ add):({(0..1, 0..2, 0..3) | __elem ▷ (((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::from_indices(vec![0])),
            ("_2".into(), Tile::from_indices(vec![0])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![3]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
// x==z precedes y==z, so BFS visits z (arm 2) before y (arm 1), producing arm_order=[0,2,1].
// The permute_domain step in convert_loop_join restores canonical domain order.
#[case(
    "[x + y + z for x in [1] for y in [1, 2] for z in [1, 2, 3] if x == z and y == z]",
    "(iterate ≫ [1] ≫ ((iterate ≫ [1, 2, 3] ≫ (iterate ≫ [1, 2]) ▷ converse) ▷ uncurry ▷ map_domain ≫ .0 ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ ([1] ▷ flatten_domain) ▷ map_domain ▷ ([0, 2, 1] ▷ permute_domain) ▷ map_domain ≫ cast(((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, .2 ≫ [1, 2, 3]) ▷ zip ≫ add):({(0..1, 0..2, 0..3) | __elem ▷ (((.0 ≫ [1], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::from_indices(vec![0])),
            ("_2".into(), Tile::from_indices(vec![0])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![3]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y for x in [2] for y in [a + b for a in [1, 2] for b in [1, 2, 3] if a == b] if x == y]",
    indoc::indoc! {r#"
        let __anf : ({(0..2, 0..3) | __elem ▷ ((.0 ≫ [1, 2], .1 ≫ [1, 2, 3]) ▷ zip ≫ eq)} ⤇ Int) = (iterate ≫ [1, 2] ≫ (iterate ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ map_domain ≫ cast((.0 ≫ [1, 2], .1 ≫ [1, 2, 3]) ▷ zip ≫ add)
        in (iterate ≫ [2] ≫ ((iterate ≫ [1, 2] ≫ (iterate ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ map_domain ≫ __anf) ▷ converse) ▷ uncurry ▷ map_domain ≫ cast((.0 ≫ [2], .1 ≫ __anf) ▷ zip ≫ add):({(0..1, {(0..2, 0..3) | __elem ▷ ((.0 ≫ [1, 2], .1 ≫ [1, 2, 3]) ▷ zip ≫ eq)}) | __elem ▷ ((.0 ≫ [2], .1 ≫ cast((.0 ≫ [1, 2], .1 ≫ [1, 2, 3]) ▷ zip ≫ add)) ▷ zip ≫ eq)} ⤇ Int)"#},
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::record(HashMap::from([
                ("_0".into(), Tile::from_indices(vec![0])),
                ("_1".into(), Tile::from_indices(vec![0])),
            ]))),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![4]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y + z for x in [1] for y in [1, 2] for z in [1, 2, 3] if x == z and y == z and x + 1 == y]",
    "((iterate ≫ [1] ≫ (iterate ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ map_domain ≫ .1 ≫ [1, 2, 3] ≫ (iterate ≫ [1, 2]) ▷ converse) ▷ uncurry ▷ ([0] ▷ flatten_domain) ▷ map_domain ▷ (((.0 ≫ ([1], 1 ▷ const) ▷ zip ≫ add, .2 ≫ [1, 2]) ▷ zip ≫ eq) ▷ restrict) ▷ ([0, 2, 1] ▷ permute_domain) ▷ map_domain ≫ cast(((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, .2 ≫ [1, 2, 3]) ▷ zip ≫ add):({(0..1, 0..2, 0..3) | __elem ▷ ((((.0 ≫ [1], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and, ((.0 ≫ [1], 1 ▷ const) ▷ zip ≫ add, .1 ≫ [1, 2]) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![])),
            ("_1".into(), Tile::from_indices(vec![])),
            ("_2".into(), Tile::from_indices(vec![])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y + z for x in [1] for y in [1, 2] for z in [1, 2, 3] if x == z and y == z and y < 2]",
    "(iterate ≫ [1] ≫ ((iterate ≫ [1, 2, 3] ≫ (iterate ▷ ((([1, 2], 2 ▷ const) ▷ zip ≫ lt) ▷ restrict) ≫ [1, 2]) ▷ converse) ▷ uncurry ▷ map_domain ≫ .0 ≫ [1, 2, 3]) ▷ converse) ▷ uncurry ▷ ([1] ▷ flatten_domain) ▷ map_domain ▷ ([0, 2, 1] ▷ permute_domain) ▷ map_domain ≫ cast(((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, .2 ≫ [1, 2, 3]) ▷ zip ≫ add):({(0..1, 0..2, 0..3) | __elem ▷ ((((.0 ≫ [1], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and, (.1 ≫ [1, 2], 2 ▷ const) ▷ zip ≫ lt) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::from_indices(vec![0])),
            ("_2".into(), Tile::from_indices(vec![0])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![3]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
#[case(
    "[x + y + z for x in [1] for y in [1, 2] for z in [1, 2, 3] if x == z and y == z and x + y == z + 1]",
    "iterate ▷ (((((.0 ≫ [1], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and, ((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, (.2 ≫ [1, 2, 3], 1 ▷ const) ▷ zip ≫ add) ▷ zip ≫ eq) ▷ zip ≫ and) ▷ restrict) ≫ cast(((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, .2 ≫ [1, 2, 3]) ▷ zip ≫ add):({(0..1, 0..2, 0..3) | __elem ▷ ((((.0 ≫ [1], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq, (.1 ≫ [1, 2], .2 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and, ((.0 ≫ [1], .1 ≫ [1, 2]) ▷ zip ≫ add, (.2 ≫ [1, 2, 3], 1 ▷ const) ▷ zip ≫ add) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ Int)",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0])),
            ("_1".into(), Tile::from_indices(vec![0])),
            ("_2".into(), Tile::from_indices(vec![0])),
        ])), Box::new(Tile::Scalar(ColumnValue::ints(vec![3]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
/// Join where `y` acts as a lookup table connecting `x`-values to `z`-values via projections.
///
/// Verifies that multi-site tuple-element projection constraints (`y.0` and `y.1`)
/// are correctly inferred: `y` acquires type `Tuple([Int, Int])` from the list element type,
/// enabling both projections to type-check as `Int`.
#[case(
    "[(x , z) for x in [1,2,3] for y in [(3, 30), (2, 20), (1, 10)] for z in [20, 10, 30] if z == y.1 and y.0 == x]",
    "(iterate ≫ [1, 2, 3] ≫ ((iterate ≫ [(3, 30), (2, 20), (1, 10)] ≫ .1 ≫ (iterate ≫ [20, 10, 30]) ▷ converse) ▷ uncurry ▷ map_domain ≫ .0 ≫ [(3, 30), (2, 20), (1, 10)] ≫ .0) ▷ converse) ▷ uncurry ▷ ([1] ▷ flatten_domain) ▷ map_domain ≫ cast((.0 ≫ [1, 2, 3], .2 ≫ [20, 10, 30]) ▷ zip):({(0..3, 0..3, 0..3) | __elem ▷ (((.2 ≫ [20, 10, 30], .1 ≫ [(3, 30), (2, 20), (1, 10)] ≫ .1) ▷ zip ≫ eq, (.1 ≫ [(3, 30), (2, 20), (1, 10)] ≫ .0, .0 ≫ [1, 2, 3]) ▷ zip ≫ eq) ▷ zip ≫ and)} ⤇ (Int, Int))",
    Tile::data_function(Tile::record(HashMap::from([
            ("_0".into(), Tile::from_indices(vec![0, 1, 2])),
            ("_1".into(), Tile::from_indices(vec![2, 1, 0])),
            ("_2".into(), Tile::from_indices(vec![1, 0, 2])),
        ])), Box::new(Tile::record(HashMap::from([
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
        ]))), Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
            ("_2".into(), Predicate::True),
        ])), BitSet::new())
)]
fn test_new_compile(#[case] code: &str, #[case] expected_ccl: &str, #[case] expected_result: Tile) {
    use cambra::ccl::symbolic::symbolic;

    let mut ctx = GlobalContext::default();

    // Register testsource1 for source-based test cases.
    let data_source = TestDataSource::new(
        "testsource1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    data_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(0)),
            (Value::UInt(1), Value::int(10)),
            (Value::UInt(2), Value::int(20)),
        ]);
    data_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    ctx.register_source(data_source);

    let (expr, result) = run_pipeline_with_ctx(&mut ctx, code);
    assert_eq!(format!("{}:{}", symbolic(&expr), expr.ty), expected_ccl);
    let (result, expected_result) = (
        sort_function_by_domain(result),
        sort_function_by_domain(expected_result),
    );
    assert!(
        same_tile(&result, &expected_result),
        "{result:?}\n  is not\n{expected_result:?}"
    );
}

/// A **shared grouping**: bound once, used many times.
///
/// A `groupby` is a collection, so it is `let`-bound and compiled once behind a
/// `Memo`, with each use taking a `FanOut` slot — the same treatment any other
/// collection gets. Every case here uses one grouping more than once, which is
/// what the sharing is for: the partition is built once however many keys are
/// looked up or iterations run over it.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Two iterations of one grouping, aggregating differently.
#[case(
    indoc::indoc! {r#"
        g = groupby([1,2,3,4], \y -> y // 2)
        sum([sum(x) for x in g]) + sum([max(x) for x in g])"#},
    Value::int(18)
)]
// Three, including a repeat of the first.
#[case(
    indoc::indoc! {r#"
        g = groupby([1,2,3,4], \y -> y // 2)
        sum([sum(x) for x in g]) + sum([max(x) for x in g]) + sum([sum(x) for x in g])"#},
    Value::int(28)
)]
fn test_shared_grouping(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Groups at two keys are collections over two domains, each the rows its own key selects, so a
/// conditional between them has no join (`src/ccl/design/type-inference.md`, "A variable base
/// takes a guarded bound").
#[test]
fn a_conditional_between_groups_at_two_keys_has_no_join() {
    check_compile_error(
        indoc! {"
            g = groupby([1, 2, 3], \\x -> x > 1)
            c = 1 > 0
            sum([sum([sum([x for x in (g1 if c else g2)]) for g2 in g]) for g1 in g])
        "},
        "Collection domains have no common answer",
    );
}

/// Groups read at the keys of nested loops: the lookup of each group stands beneath every
/// enclosing loop's key (`src/interpreter/design-operators.md`, `MapResult`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::two_keys("sum([sum([sum(g1) + sum(g2) for g2 in g]) for g1 in g])", 24)]
#[case::three_keys(
    "sum([sum([sum([sum(g1) + sum(g2) + sum(g3) for g3 in g]) for g2 in g]) for g1 in g])",
    72
)]
#[case::their_elements(
    "sum([sum([sum([x for x in g1]) + sum([y for y in g2]) for g2 in g]) for g1 in g])",
    24
)]
#[case::beneath_a_list("sum([sum([sum(g2) + a for g2 in g]) for a in [1, 2]])", 18)]
#[case::a_boxed_group_at_the_inner_key(
    indoc! {"
        c = 1 > 2
        sum([sum([sum([x for x in (box(g1) if c else box(g2))]) for g2 in g]) for g1 in g])
    "},
    12
)]
// The inner comprehension reads no group of its own, so its keys are the grouping's.
#[case::the_outer_group_over_an_inner_loop_reading_none(
    "sum([sum([sum(g1) for g2 in g]) for g1 in g])",
    12
)]
#[case::the_outer_group_s_maximum_over_an_inner_loop_reading_none(
    "sum([sum([max(g1) for g2 in g]) for g1 in g])",
    8
)]
fn groups_read_at_the_keys_of_nested_loops(#[case] body: &str, #[case] expected: i64) {
    check_scalar(
        &format!("g = groupby([1, 2, 3], \\x -> x > 1)\n{body}"),
        Value::int(expected),
    );
}

/// Groups read at the keys of nested `for` loops. An inner loop's writer takes the pair of the
/// enclosing value and its position, and its group reads the pair's halves
/// (`src/ccl/design/ir.md`, "`Transact` — the domain-parameterized recurrence carrier").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::both_groups("t := t + sum(g1) + sum(g2)", 24)]
#[case::the_inner_group("t := t + sum(g2)", 12)]
#[case::the_outer_group("t := t + sum(g1)", 12)]
#[case::the_inner_group_s_elements(
    indoc! {"
        for x in g2:
            t := t + x
    "},
    12
)]
#[case::both_groups_elements(
    indoc! {"
        for x in g1:
            t := t + x
        for y in g2:
            t := t + y
    "},
    24
)]
#[case::their_maxima("t := t + max(g1) * max(g2)", 16)]
fn groups_read_at_the_keys_of_nested_for_loops(#[case] body: &str, #[case] expected: i64) {
    let body = body.lines().collect::<Vec<_>>().join("\n        ");
    check_scalar(
        &formatdoc! {r"
            g = groupby([1, 2, 3], \x -> x > 1)
            t := 0
            for g1 in g:
                for g2 in g:
                    {body}
            t
        "},
        Value::int(expected),
    );
}

/// A loop over the groups beneath a loop over one group's elements. The innermost store
/// finishes its row for the first element, and every reader releases that row, before the
/// next row's starting value exists: it waits on the outer loop. The drive still knows that
/// row was decided, so it goes on to the next one.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_groups_beneath_an_element(
    indoc! {"
        for g1 in g:
            for x in g1:
                for g2 in g:
                    t := t + x * sum(g2)
    "},
    36
)]
#[case::an_element_beneath_two_group_loops(
    indoc! {"
        for g1 in g:
            for g2 in g:
                for x in g1:
                    t := t + x * sum(g2)
    "},
    36
)]
fn a_group_loop_nested_with_an_element_loop(#[case] nest: &str, #[case] expected: i64) {
    let nest = nest.lines().collect::<Vec<_>>().join("\n    ");
    check_scalar(
        &formatdoc! {r"
            g = groupby([1, 2, 3], \x -> x > 1)
            t := 0
            {nest}
            t
        "},
        Value::int(expected),
    );
}

/// A loop over a group's filtered elements, fed out per group. The group is defined only at its
/// own keys, so the filter reading it runs after the one narrowing the keys to the group's.
#[rstest]
#[case::one_level(
    indoc! {r"
        for g1 in g:
            for q in [u for u in g1 if u > 1]:
                ch << q
    "},
    14
)]
#[case::beneath_another_group_loop(
    indoc! {r"
        for g1 in g:
            for g2 in g:
                for q in [u for u in g2 if u > 1]:
                    ch << q
    "},
    28
)]
fn a_group_s_filtered_elements_fed_per_group(#[case] body: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            ch: Feed(_)
            {body}sum([v for v in ch])
        "},
        Value::int(expected),
    );
}

/// An `if` in a loop over the outer element's group or boxed row. The guard becomes a filter on
/// the inner loop's domain, whose source reads the outer element, so the filtered source is that
/// element's collection read under the filter.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::fed_from_a_group(
    indoc! {r"
        g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
        ch: Feed(_)
        for g2 in g:
            for q in g2:
                if q > 1:
                    ch << q
        sum([v for v in ch])
    "},
    14
)]
// The guard reads the group as well as the element, so each filter stage's type holds the
// group's membership in every slot.
#[case::guarded_by_the_group(
    indoc! {r"
        g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
        ch: Feed(_)
        for g2 in g:
            for q in g2:
                if q > sum(g2) - 8:
                    ch << q
        sum([v for v in ch])
    "},
    8
)]
#[case::fed_from_a_boxed_row(
    indoc! {r"
        ch: Feed(_)
        for xs in [box([1, 2]), box([3, 4, 5])]:
            for q in xs:
                if q > 1:
                    ch << q
        sum([v for v in ch])
    "},
    14
)]
#[case::accumulated_from_a_boxed_row(
    indoc! {r"
        acc := 0
        for xs in [box([1, 2]), box([3, 4, 5])]:
            for q in xs:
                if q > 1:
                    acc := acc + q
        acc
    "},
    14
)]
#[case::both_branches_fed(
    indoc! {r"
        ch: Feed(_)
        for xs in [box([1, 2]), box([3, 4, 5])]:
            for q in xs:
                if q > 2:
                    ch << q
                else:
                    ch << 100
        sum([v for v in ch])
    "},
    212
)]
fn a_guard_in_a_loop_over_the_outer_element_s_collection(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// The sharing [`test_shared_grouping`] *describes*, pinned.
///
/// Those value assertions hold whether the partition is bucketized once or
/// rebuilt per use — a rebuild is slower, not wrong — so on their own they
/// leave the property untested. One `converse` is the bucketize step, so one
/// per program is the claim.
///
/// Note what this does **not** separate. Two routes deliver the sharing: a
/// `groupby` is a value binding rather than a generalized function
/// (`should_generalize`'s `FunKind::Data` arm), and, were it generalized,
/// `SpecKey` dedup would collapse identically-instantiated uses to one
/// specialization anyway. Every case here instantiates its uses identically,
/// so it passes on either route and holds only the user-visible property. A
/// case that told them apart would need uses that instantiate *differently*;
/// no such shape is reachable while a grouping's type is fully monomorphic.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Two uses.
#[case(
    indoc::indoc! {r#"
        g = groupby([1,2,3,4], \y -> y // 2)
        sum([sum(x) for x in g]) + sum([max(x) for x in g])"#}
)]
// Three, including a repeat of the first, so a second bucketize would show as a second
// `converse` whether or not the extra use aggregates differently.
#[case(
    indoc::indoc! {r#"
        g = groupby([1,2,3,4], \y -> y // 2)
        sum([sum(x) for x in g]) + sum([max(x) for x in g]) + sum([sum(x) for x in g])"#}
)]
// A grouping whose keys are its own elements, the shape the lookup spellings used.
#[case(indoc::indoc! {r#"
    g = groupby([1,1,2,2,3], \x -> x)
    sum([sum(x) for x in g]) + sum([max(x) for x in g])"#})]
fn test_grouping_built_once(#[case] code: &str) {
    use cambra::ccl::symbolic::symbolic;

    let mut ctx = GlobalContext::default();
    let (expr, _result) = run_pipeline_with_ctx(&mut ctx, code);
    let ccl = symbolic(&expr);
    assert_eq!(
        ccl.matches("converse").count(),
        1,
        "the grouping should be bucketized once however many uses it has; got:\n{ccl}"
    );
}

/// The checked lookup `c[k]` end to end: membership decided against the collection's
/// domain, answered as the `Option(𝑉)` the type promises.
///
/// The absent case is the one worth pinning. Absence is **decided** here rather than read
/// off an empty tile: an empty tile means "no rows known", which covers a key genuinely
/// missing and a producer that has not converged, so reading `Option::none` off it would make
/// the answer depend on how far the source had run. `CheckedLookup` withholds until the
/// domain is decided and only then answers `Option::none`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::map_present(
    indoc! {"
        m = map([(1, 10), (2, 20)])
        match m[1]:
            case Option::some(v):
                v
            case Option::none:
                0
    "},
    Value::int(10)
)]
#[case::map_absent(
    indoc! {"
        m = map([(1, 10), (2, 20)])
        match m[9]:
            case Option::some(v):
                v
            case Option::none:
                0
    "},
    Value::int(0)
)]
// A `Set(K)` is `Map(K, unit)`, so its lookup is membership as a value.
#[case::set_present(
    indoc! {"
        s = set([1, 2, 3])
        match s[2]:
            case Option::some(_):
                1
            case Option::none:
                0
    "},
    Value::int(1)
)]
#[case::set_absent(
    indoc! {"
        s = set([1, 2, 3])
        match s[9]:
            case Option::some(_):
                1
            case Option::none:
                0
    "},
    Value::int(0)
)]
fn checked_lookup_answers_presence(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A map whose values are products built per element answers a checked lookup with the
/// product as the `some` payload.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::present(
    indoc! {"
        m = map([(x, (x + 1, x * 2)) for x in [1, 2, 3]])
        match m[2]:
            case Option::some(v):
                v.0 * 100 + v.1
            case Option::none:
                0
    "},
    Value::int(304)
)]
#[case::absent(
    indoc! {"
        m = map([(x, (x + 1, x * 2)) for x in [1, 2, 3]])
        match m[9]:
            case Option::some(v):
                v.0 * 100 + v.1
            case Option::none:
                0
    "},
    Value::int(0)
)]
fn checked_lookup_of_a_product_value(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **product** keys a collection end to end: built, grouped, and looked up by a tuple or
/// a record.
///
/// One key value either way. A product key is spread over a column per field where it is
/// computed and held as one `Records` column where it is a collection's domain, so the
/// lookup pivots the first into the second and searches with a single value.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::map_over_tuples(
    indoc! {r#"
        m = map([((1, 2), 10), ((3, 4), 20)])
        sum([v for v in m])
    "#},
    Value::int(30)
)]
#[case::map_over_records(
    indoc! {r#"
        m = map([((a=1, b=2), 10), ((a=3, b=4), 20)])
        sum([v for v in m])
    "#},
    Value::int(30)
)]
#[case::group_by_a_tuple(
    indoc! {r#"
        g = groupby([(1, 2), (1, 2), (3, 4)], \x -> x)
        sum([sum([y.1 for y in grp]) for grp in g])
    "#},
    Value::int(8)
)]
#[case::group_by_a_record(
    indoc! {r#"
        g = groupby([(a=1, b=2), (a=1, b=2), (a=3, b=4)], \x -> x)
        sum([sum([y.b for y in grp]) for grp in g])
    "#},
    Value::int(8)
)]
// A key built from the element alone, a pair of it or a one-field record of it, which fuses into
// one column of records: `Converse` inverts only a column.
#[case::group_by_a_pair_of_the_element(
    indoc! {r#"
        g = groupby([1, 1, 2], \x -> (x, x))
        sum([sum(grp) for grp in g])
    "#},
    Value::int(4)
)]
#[case::group_by_a_one_field_record_of_the_element(
    indoc! {r#"
        g = groupby([1, 1, 2], \x -> (k=x))
        sum([sum(grp) for grp in g])
    "#},
    Value::int(4)
)]
// A component every key shares, which is the ordinary shape of keyed data — every row
// for one account, every order for one SKU. That component's type is its own singleton
// rather than the join two distinct values would give, so these are the cases that read
// a refinement at the invariant position (`src/ccl/design/type-inference.md`, "An
// invariant position reads both sides however the walk reached it").
#[case::map_over_tuples_sharing_a_component(
    indoc! {r#"
        m = map([((1, 2), 10), ((1, 4), 20)])
        sum([v for v in m])
    "#},
    Value::int(30)
)]
#[case::map_over_records_sharing_a_field(
    indoc! {r#"
        m = map([((a=1, b=2), 10), ((a=1, b=4), 20)])
        sum([v for v in m])
    "#},
    Value::int(30)
)]
#[case::one_entry_map_over_tuples(
    indoc! {r#"
        m = map([((1, 2), 10)])
        sum([v for v in m])
    "#},
    Value::int(10)
)]
fn a_product_keys_a_collection(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A tuple-keyed checked lookup, present and absent.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::present("(1, 2)", Value::int(10))]
#[case::absent("(9, 9)", Value::int(0))]
fn a_product_key_decides_presence(#[case] key: &str, #[case] expected: Value) {
    let code = indoc! {r#"
        m = map([((1, 2), 10), ((3, 4), 20)])
        match m[KEY]:
            case Option::some(v):
                v
            case Option::none:
                0
    "#}
    .replace("KEY", key);
    check_scalar(&code, expected);
}

/// A column the comparison's type does not name does not reach the answer, whichever
/// operand carries it.
///
/// Both operands are `{a: Int, b: Int}` at inference: typing rejects a comparison between
/// two different products, and the annotation on `t` is what narrows the argument's type.
/// Inlining then substitutes the argument for `t` and drops that annotation, so after it the
/// operand's type is `{a: Int, b: Int, c: Int}` as well as its tiling, and the post-inference
/// check admits the pair because the shapes nest (the vault issue
/// `type-checker-inlining-drops-a-narrowing-annotation`). The wider argument's column `c` is
/// therefore on the tile at the comparison, and `compare_records` reads the value at the
/// narrower type by excluding it. Both operand orders are pinned because a one-sided field
/// aborted the process in one order and answered `equal` in the other.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::wider_on_the_left("t == (a=1, b=2)")]
#[case::wider_on_the_right("(a=1, b=2) == t")]
fn a_surplus_column_does_not_reach_the_comparison(#[case] comparison: &str) {
    let code = formatdoc! {r#"
        def f(t: {{a: Int, b: Int}}):
            {comparison}

        if f((a=1, b=2, c=9)):
            1
        else:
            0
    "#};
    check_scalar(&code, Value::int(1));
}

/// Equality on a product, which is what a keyed collection's group predicate compares and
/// what a program can now write directly.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::tuple_equal("(1, 2) == (1, 2)", Value::int(1))]
#[case::tuple_unequal("(1, 2) == (1, 9)", Value::int(0))]
#[case::record_equal("(a=1, b=\"x\") == (a=1, b=\"x\")", Value::int(1))]
#[case::record_unequal("(a=1, b=\"x\") == (a=1, b=\"y\")", Value::int(0))]
#[case::nested("(1, (2, \"a\")) == (1, (2, \"a\"))", Value::int(1))]
#[case::not_equals("(1, 2) != (1, 9)", Value::int(1))]
fn products_compare_componentwise(#[case] comparison: &str, #[case] expected: Value) {
    check_scalar(
        &indoc::formatdoc!(
            r#"
        x = {comparison}
        1 if x else 0"#
        ),
        expected,
    );
}

/// Two spellings of one record type, fields written in different orders, compare as one
/// product.
///
/// A record literal's fields reach inference in one order however they are written, so the
/// annotation is the spelling that carries its own. Inference answers both operands on one
/// obligation and compares their shapes as field sets (`traits::product_shape`); read in
/// declaration order, `{b: Int, a: Int}` and `{a: Int, b: Int}` are two shapes and the
/// comparison is a type error.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::against_a_literal("(a=1, b=2)")]
#[case::against_an_annotation("u")]
fn record_types_in_two_field_orders_compare(#[case] right: &str) {
    let code = formatdoc! {r#"
        def f(t: {{b: Int, a: Int}}, u: {{a: Int, b: Int}}):
            t == {right}

        if f((a=1, b=2), (a=1, b=2)):
            1
        else:
            0
    "#};
    check_scalar(&code, Value::int(1));
}

/// A lookup into a group-by answers a key with its group, at a constant key and at a key that
/// varies per row, and so does a lookup into a comprehension over the groups.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::constant_key("g", "read(1)", "[(): 2]")]
#[case::per_row_keys("g", "[read(k) for k in [1, 5, 3]]", "[(): [2, 5, -1]]")]
#[case::comprehension_over_groups("t", "[read(k) for k in [1, 5, 3, 1]]", "[(): [2, 1, -1, 2]]")]
fn a_group_valued_lookup_returns_its_group(
    #[case] collection: &str,
    #[case] read: &str,
    #[case] expected: &str,
) {
    let code = formatdoc! {r#"
        g = groupby([1, 1, 5], \x -> x)
        t = [[1 for v in grp] for grp in g]
        def read(key):
            match {collection}[key]:
                case Option::some(grp):
                    sum(grp)
                case Option::none:
                    -1
        out = test_sink()
        out << {read}
    "#};
    check_sink(&code, expected);
}

/// A checked lookup **inside an iteration**, which is what currying buys.
///
/// `𝑐 ▷ lookup?` is a morphism, so a lookup whose collection does not vary eta-reduces to a
/// plain composition `keys ≫ (𝑐 ▷ lookup?)`. The collection is read once and each key
/// answered against it — where a pair argument would have had to lift the whole collection
/// into every row.
///
/// `match` is a statement, so the arms are reached through a `def`, which is the spelling
/// `docs/chl-spec.md`, "4.9 `match` — tag dispatch" gives for per-element dispatch.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::both_present("sum([or_zero(m[k]) for k in [1, 2]])", Value::int(30))]
#[case::one_absent("sum([or_zero(m[k]) for k in [1, 9]])", Value::int(10))]
#[case::all_absent("sum([or_zero(m[k]) for k in [8, 9]])", Value::int(0))]
// A **filtered** key stream, which is where the answer's row alignment is load-bearing. A
// `Restrict` marks a dropped key's row deleted rather than removing it, so a lookup that
// searched its inputs uncompacted would answer the filtered-out key as present and sum it
// (30 rather than 20 below), and would hand the answer a deletion set naming positions of a
// column it no longer shares.
#[case::filtered_keys("sum([or_zero(m[k]) for k in [1, 2, 3] if k > 1])", Value::int(20))]
#[case::filtered_to_absent("sum([or_zero(m[k]) for k in [1, 2, 3] if k > 2])", Value::int(0))]
// **Correlated**: an inner comprehension reading the outer binder, so the keys arrive as a
// group per outer row and each is answered where it sits. Scaled by the row, then keyed by it,
// then reading it beside the key: 10 + 20, (10 + 0) + (20 + 0), and (11 + 12) + (1 + 2).
#[case::correlated_scaled(
    "sum([sum([or_zero(m[k]) * r for k in [1, 9]]) for r in [1, 2]])",
    Value::int(30)
)]
#[case::correlated_key(
    "sum([sum([or_zero(m[k + r]) for k in [1, 9]]) for r in [0, 1]])",
    Value::int(30)
)]
#[case::correlated_beside_the_key(
    "sum([sum([or_zero(m[r]) + k for k in [1, 2]]) for r in [1, 9]])",
    Value::int(26)
)]
fn checked_lookup_over_a_key_stream(#[case] tail: &str, #[case] expected: Value) {
    let code = formatdoc! {"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m = map([(1, 10), (2, 20)])
        {tail}
    "};
    check_scalar(&code, expected);
}

/// A keyed annotation on a group-by, **compiled and run**. The annotation tests in
/// `tests/it/type_check.rs` pin what one types as; these pin that an annotated program
/// produces a value, which no type test sees.
///
/// `FullMap(_, _)` with the key elided is the only form a group-by satisfies — its domain
/// is the present-key domain and the surface cannot spell that refinement
/// (`src/ccl/design/collections.md`, "`groupby`'s exact type").
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case(
    indoc::indoc! {r#"
        g: FullMap(_, _) = groupby([1,2], \v -> v)
        sum([sum(v) for v in g])"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"
        g: FullMap(_, _) = groupby([1,2,3,4], \v -> v // 2)
        sum([sum(v) for v in g])"#},
    Value::int(10)
)]
// Bounded: `g` keeps the group-by's own type, binder included.
#[case(
    indoc::indoc! {r#"
        g <: FullMap(_, _) = groupby([1,2], \v -> v)
        sum([sum(v) for v in g])"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"
        g <: FullMap(_, _) = groupby([1,2,3,4], \v -> v // 2)
        sum([sum(v) for v in g])"#},
    Value::int(10)
)]
#[case(
    indoc::indoc! {r#"
        g: Map(_, _) = box(groupby([1,2,3], \x -> x))
        sum([sum(v) for v in g])"#},
    Value::int(6)
)]
fn a_keyed_annotation_compiles_and_runs(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A binop over **two projections of one grouped row** — the shape that pins a fan-in's
/// pairing depth.
///
/// Its arms are both `String ⤇ [0,2] ⤇ Int`: identical below the grouping, so nothing about
/// them says whether the pair belongs at the group or at the row. It belongs at the row,
/// which is where they were applied, and only the ambient iteration says so: a
/// `DataFunction` tiling names the levels a value has, not which of them it was applied over.
#[test]
fn a_binop_pairs_two_projections_at_the_grouped_row() {
    check_scalar(
        indoc! {r#"
            sales = [
                (region="west", amount=100, qty=2),
                (region="west", amount=200, qty=3),
                (region="east", amount=50,  qty=1),
            ]
            sum([sum([s.amount + s.qty for s in g]) for g in groupby(sales, \r -> r.region)])
        "#},
        Value::int(356),
    );
}

/// A tuple of two folds over each group pairs at the group's key. Each arm folds the rows
/// within a group away, so the arms hold one level where the grouped input holds two, and
/// the pair sits at the level they share.
#[test]
fn a_tuple_of_folds_pairs_at_the_group() {
    check_tile(
        indoc! {r#"
            sales = [
                (region="west", amount=100, qty=2),
                (region="east", amount=50,  qty=1),
                (region="west", amount=200, qty=4),
            ]
            [(sum([s.amount for s in g]), sum([s.qty for s in g])) for g in groupby(sales, \r -> r.region)]
        "#},
        Tile::data_function(
            Tile::strings(&["east", "west"]),
            Box::new(Tile::record(HashMap::from([
                ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![50, 300]))),
                ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![1, 6]))),
            ]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A tuple whose arms both keep the group's elements, a collection and a fold, is where a
/// pair at the group and a pair at the innermost level differ: `east` pairs `[1]` with 50 and
/// `west` pairs `[2, 4]` with 300.
#[test]
fn a_tuple_of_a_collection_and_a_fold_over_each_group() {
    check_tile(
        indoc! {r#"
            sales = [
                (region="west", amount=100, qty=2),
                (region="east", amount=50,  qty=1),
                (region="west", amount=200, qty=4),
            ]
            [([s.qty for s in g], sum([s.amount for s in g])) for g in groupby(sales, \r -> r.region)]
        "#},
        Tile::data_function(
            Tile::strings(&["east", "west"]),
            Box::new(Tile::record(HashMap::from([
                (
                    "_0".into(),
                    Tile::grouped(
                        vec![0, 1],
                        Tile::from_indices(vec![1, 0, 2]),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 4]))),
                        Predicate::True,
                        BitSet::new(),
                    ),
                ),
                ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![50, 300]))),
            ]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A tuple of a filtered collection and a fold over each group, where the filter empties the
/// collection of two groups: `east` and `north` keep no row of it, and with the fold filtered too
/// they sum to 0. A group itself is never empty; an emptied inner collection is the nearest case.
/// The pipeline helper runs each `sales` row as its own morsel (`run_pipeline`), so the collection
/// arm's rows reach the tuple's `Zip` one at a time, beneath the group keys it pairs at
/// (`src/interpreter/notifications.rs`, `through_values`).
#[rstest]
#[case::a_filtered_collection(
    "sum([s.amount for s in g])",
    vec![50, 7, 300],
)]
#[case::a_filtered_collection_and_fold(
    "sum([s.amount for s in g if s.qty > 1])",
    vec![0, 0, 300],
)]
fn a_tuple_of_a_fold_and_a_collection_the_filter_empties_for_some_groups(
    #[case] fold: &str,
    #[case] sums: Vec<i64>,
) {
    check_tile(
        &formatdoc! {r#"
            sales = [
                (region="west", amount=100, qty=2),
                (region="east", amount=50,  qty=1),
                (region="west", amount=200, qty=4),
                (region="north", amount=7,  qty=0),
            ]
            [([s.qty for s in g if s.qty > 1], {fold}) for g in groupby(sales, \r -> r.region)]
        "#},
        Tile::data_function(
            Tile::strings(&["east", "north", "west"]),
            Box::new(Tile::record(HashMap::from([
                (
                    "_0".into(),
                    // The groups' rows are stated complete, the two rows the filter emptied
                    // included.
                    Tile::grouped(
                        vec![0, 0, 0],
                        Tile::from_indices(vec![0, 2]),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 4]))),
                        Predicate::True,
                        BitSet::new(),
                    ),
                ),
                ("_1".into(), Tile::Scalar(ColumnValue::ints(sums))),
            ]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// Three `sales` rows over two regions, then `rest`.
fn sales_program(rest: &str) -> String {
    formatdoc! {r#"
        sales = [
            (region="west", amount=100, qty=2),
            (region="west", amount=200, qty=4),
            (region="north", amount=40, qty=1),
        ]
        {rest}
    "#}
}

/// A comprehension over `sales` grouped by region, with `body` reading each group `g`.
///
/// `qty > 2` keeps only west's `amount=200` row, so the filtered per-region sums are north `0`
/// and west `200`, and the unfiltered ones are north `40` and west `300`.
fn per_region_program(body: &str) -> String {
    sales_program(&format!(
        r"[{body} for g in groupby(sales, \r -> r.region)]"
    ))
}

/// A per-region collection over [`per_region_program`]'s keys, `north` then `west`.
fn per_region(value: Tile) -> Tile {
    Tile::data_function(
        Tile::strings(&["north", "west"]),
        Box::new(value),
        Predicate::True,
        BitSet::new(),
    )
}

/// A product of per-region columns, one `(field, [north, west])` pair per component.
fn per_region_product(fields: &[(&str, [i64; 2])]) -> Tile {
    per_region(Tile::record(
        fields
            .iter()
            .map(|(name, column)| {
                (
                    SmolStr::from(*name),
                    Tile::Scalar(ColumnValue::ints(column.to_vec())),
                )
            })
            .collect(),
    ))
}

/// The filter excludes the second order, and the key separates the two survivors.
#[test]
fn a_group_by_over_a_filtered_cell_separates_the_surviving_orders() {
    check_sink(
        indoc! {r#"
        xs: Cell(Map(String, {sku: String, qty: Int})) := box(map([("a", (sku="p", qty=2)), ("b", (sku="p", qty=1)), ("c", (sku="q", qty=4))]))
        out = test_sink()
        def view() => Map(String, Int) requires Transaction:
            box([sum([o.qty for o in g]) for g in groupby([o for o in values(xs) if o.qty > 1], \o -> o.sku)])
        with begin():
            out << view()
    "#},
        r#"[["p": 2, "q": 4]]"#,
    );
}

/// The position of each item belongs to one order. The second sum counts every live order,
/// including one whose item list is empty.
#[rstest]
#[case::filtered("1", "0", "[6]")]
#[case::overlapping_positions("1", "1", "[10]")]
#[case::cancelled("0", "0", "[0]")]
fn group_lines_beside_the_filtered_orders_they_came_from(
    #[case] first: &str,
    #[case] second: &str,
    #[case] expected: &str,
) {
    check_sink(
        &formatdoc! {r#"
            orders: Cell(Map(Int, {{items: List(Int), status: Int}})) := empty_map()
            out = test_sink()
            def report() => Int requires Transaction:
                live = [o for o in values(orders) if o.status > 0]
                lines = [it for o in live for it in o.items]
                rows = [sum(g) for g in groupby(lines, \l -> l)]
                sum(rows) + sum([o.status for o in live])
            with begin():
                orders[1] := (items=box([2, 3]), status={first})
                orders[2] := (items=box([2]), status={second})
                orders[3] := (items=box([]), status={second})
                orders[4] := (items=box([20]), status=0)
                out << report()
        "#},
        expected,
    );
}

/// A filtered per-group aggregate on its own applies its filter, as one in a product does
/// ([`a_filtered_per_group_aggregate_in_a_product_keeps_its_filter`]).
#[test]
fn a_bare_filtered_per_group_aggregate_keeps_its_filter() {
    check_tile(
        &per_region_program("sum([s.amount for s in g if s.qty > 2])"),
        per_region(Tile::Scalar(ColumnValue::ints(vec![0, 200]))),
    );
}

/// A filtered per-group aggregate placed in a tuple or a record keeps its filter, as it does
/// alone ([`a_bare_filtered_per_group_aggregate_keeps_its_filter`]): north `0` and west `200`
/// beside the unfiltered `40` and `300`. In a product the aggregate's input heads the chain of a
/// `zip` component, `(𝑚 ≫ sum, …) ▷ zip`, and the per-group filter is inserted at that head
/// (`src/ccl/planning/per_group_filter.rs`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::beside_a_constant(
    "(1, F)",
    per_region_product(&[("_0", [1, 1]), ("_1", [0, 200])])
)]
#[case::one_tuple("(F,)", per_region_product(&[("_0", [0, 200])]))]
#[case::record_field("(k=F)", per_region_product(&[("k", [0, 200])]))]
#[case::beside_the_unfiltered_sum(
    "(F, sum([s.amount for s in g]))",
    per_region_product(&[("_0", [0, 200]), ("_1", [40, 300])])
)]
fn a_filtered_per_group_aggregate_in_a_product_keeps_its_filter(
    #[case] product: &str,
    #[case] pinned: Tile,
) {
    let body = product.replace("F", "sum([s.amount for s in g if s.qty > 2])");
    check_tile(&per_region_program(&body), pinned);
}

/// A filtered comprehension over each row beside an aggregate of the row keeps its filter: the
/// two read the row through the components of one `zip`, in a tuple or as a binary operator's
/// operands, whether the comprehension is aggregated or stands as a collection.
#[rstest]
#[case::in_a_tuple(
    "(sum([z for z in g if z > 1]), sum(g))",
    "[(): [(_0: 5, _1: 6), (_0: 15, _1: 15)]]"
)]
#[case::added_to_the_unfiltered_sum("sum([z for z in g if z > 1]) + sum(g)", "[(): [11, 30]]")]
#[case::added_to_the_maximum("sum([z for z in g if z > 1]) + max(g)", "[(): [8, 21]]")]
#[case::a_collection_in_a_tuple(
    "([z for z in g if z > 1], sum(g))",
    "[(): [(_0: [1: 2, 2: 3], _1: 6), (_0: [4, 5, 6], _1: 15)]]"
)]
fn a_filtered_comprehension_beside_another_over_each_row_keeps_its_filter(
    #[case] row: &str,
    #[case] expected: &str,
) {
    check_sink(
        &indoc::formatdoc!(
            r#"
            out = test_sink()
            out << [{row} for g in [[1, 2, 3], [4, 5, 6]]]
            "#
        ),
        expected,
    );
}

#[test]
fn a_group_by_over_a_group_by_in_a_function() {
    check_sink(
        indoc! {r#"
            xss = [box([2, 3]), box([4])]
            out = test_sink()

            def f(m: List(List(Int))) => Int:
                lines = [it for o in m for it in o]
                rev = [sum(g) for g in groupby(lines, \l -> l)]
                sum([max(g) for g in groupby(rev, \t -> 0)])

            out << f(box(xss))
        "#},
        "[(): 4]",
    );
}

#[test]
fn each_region_takes_the_maximum_of_its_own_store_totals() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(Int, {region: String, store: String, qty: Int})) := empty_map()
            out = test_sink()
            def report() => Map(String, Int) requires Transaction:
                lines = [(o.region, o.store, o.qty) for o in values(orders)]
                rows = [(max([l.0 for l in g]), sum([l.2 for l in g])) for g in groupby(lines, \l -> l.1)]
                top = [max([r.1 for r in g]) for g in groupby(rows, \r -> r.0)]
                box(top)
            with begin():
                orders[1] := (region="eu", store="shop_a", qty=6)
                orders[2] := (region="eu", store="shop_a", qty=8)
                orders[3] := (region="eu", store="shop_b", qty=5)
                orders[4] := (region="us", store="shop_c", qty=15)
                out << report()
        "#},
        r#"[["eu": 14, "us": 15]]"#,
    );
}

/// A filter inside each group, over elements that hold a collection of their own: the filter
/// takes the group's own level, and each element's collection stays whole beneath it. The
/// group `a > 1` keeps `a = 2` and `a = 3`, whose `xs` sum to 6 and 9; the other group's only
/// element fails the filter.
#[test]
fn a_per_group_filter_keeps_each_elements_collection() {
    check_scalar(
        "sum([sum([sum(s.xs) for s in g if s.q > 1]) for g in groupby([(k=a > 1, q=a, xs=[a * j for j in [1, 2]]) for a in [1, 2, 3]], \\x -> x.k)])",
        Value::int(15),
    );
}

/// A two-arm zip with one constant arm over grouped rows pairs at the groups' keys, as the
/// same pairing does through the generic zip. The fast path compiles to `MapResultToConst`,
/// which pairs at the level the zip is converted at rather than at the innermost one.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::group_then_const(
    r"[(g, 1) for g in groupby([1, 2, 3, 4], \v -> v // 2)]",
    r"[(g, sum(g) * 0 + 1) for g in groupby([1, 2, 3, 4], \v -> v // 2)]"
)]
#[case::const_then_group(
    r"[(1, g) for g in groupby([1, 2, 3, 4], \v -> v // 2)]",
    r"[(sum(g) * 0 + 1, g) for g in groupby([1, 2, 3, 4], \v -> v // 2)]"
)]
#[case::fold_then_const(
    r"[(sum(g), 1) for g in groupby([1, 2, 3, 4], \v -> v // 2)]",
    r"[(sum(g), sum(g) * 0 + 1) for g in groupby([1, 2, 3, 4], \v -> v // 2)]"
)]
fn a_zip_with_a_constant_arm_pairs_at_the_groups(#[case] fast: &str, #[case] generic: &str) {
    assert_eq!(
        sort_tile_collections(run_pipeline(fast)),
        sort_tile_collections(run_pipeline(generic)),
    );
}

/// A group-by whose groups the element never reads: planning enumerates its present keys,
/// the image of the key function, two here.
#[test]
fn counting_the_groups_of_a_group_by() {
    check_scalar(
        r"sum([1 for g in groupby([1, 2, 3], \x -> x // 2)])",
        Value::int(2),
    );
}

/// A filter over a group-by's groups. The filter's predicate reads each group at the element
/// it tests, and the group's domain, a refinement of its own, reads that element one
/// refinement out. The groups sum to 1, 5 and 4.
#[test]
fn a_filter_over_the_groups_of_a_group_by() {
    check_scalar(
        r"sum([sum(g) for g in groupby([1, 2, 3, 4], \e -> e // 2) if sum(g) > 3])",
        Value::int(9),
    );
}

/// A group-by in a conditional's guard: the guard becomes each leg's filter, which planning
/// lifts from its uncompiled predicate and plans as the tree, so the group-by is recognized there
/// too.
#[rstest]
#[case::summing_the_groups(r"1 if 0 < sum([sum(g) for g in groupby([1, 1, 2], \e -> e)]) else 0")]
#[case::counting_the_groups(r"1 if 0 < sum([1 for g in groupby([1, 1, 2], \e -> e)]) else 0")]
fn a_group_by_in_a_guard(#[case] program: &str) {
    check_scalar(program, Value::int(1));
}

/// A comprehension over each group of a group-by ranges over the group's own keys, which differ
/// per group. A filter on the group's elements is a per-group filter, and a group it empties maps
/// to `[]`: `x > 2` keeps nothing of the group `[1, 2]`. A filter reading the outer element makes
/// the inner comprehension correlated, each element summing the elements of its group greater
/// than it. An inner comprehension reading only the outer element ranges over the group the
/// enclosing value holds, directly or as a record's field.
#[rstest]
#[case::filtered(
    r"out << [[y for y in g if y > 1] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 2], [2: 3, 3: 4, 4: 5], [5: 6, 6: 7, 7: 8]]]"
)]
#[case::filtered_beside_the_sum(
    r"out << [([y for y in g if y > 1], sum(g)) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [(_0: [1: 2], _1: 3), (_0: [2: 3, 3: 4, 4: 5], _1: 12), (_0: [5: 6, 6: 7, 7: 8], _1: 21)]]"
)]
#[case::summed_per_element(
    r"out << [[sum([y for y in g]) for x in g] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[3, 3], [2: 12, 3: 12, 4: 12], [5: 21, 6: 21, 7: 21]]]"
)]
#[case::summed_per_filtered_element(
    r"out << [[sum([y for y in g]) for x in g if x > 1] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 3], [2: 12, 3: 12, 4: 12], [5: 21, 6: 21, 7: 21]]]"
)]
#[case::correlated(
    r"out << [[sum([y for y in g if y > x]) for x in g] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[2, 0], [2: 9, 3: 5, 4: 0], [5: 15, 6: 8, 7: 0]]]"
)]
#[case::correlated_over_filtered_elements(
    r"out << [[sum([y for y in g if y > x]) for x in g if x > 1] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 0], [2: 9, 3: 5, 4: 0], [5: 15, 6: 8, 7: 0]]]"
)]
#[case::summed_per_element_of_a_group_filtered_to_empty(
    r"out << [[sum([y for y in g]) for x in g if x > 2] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[], [2: 12, 3: 12, 4: 12], [5: 21, 6: 21, 7: 21]]]"
)]
#[case::correlated_over_a_group_filtered_to_empty(
    r"out << [[sum([y for y in g if y > x]) for x in g if x > 2] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[], [2: 9, 3: 5, 4: 0], [5: 15, 6: 8, 7: 0]]]"
)]
#[case::reading_only_the_filtered_element(
    r"out << [[sum([x for y in g]) for x in g if x > 1] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 4], [2: 9, 3: 12, 4: 15], [5: 18, 6: 21, 7: 24]]]"
)]
#[case::reading_only_the_element_beside_a_record_field(
    r"out << [[sum([x for y in r.g]) for x in [1, 2]] for r in [(g=g, n=1) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]]",
    "[(): [[2, 4], [3, 6], [3, 6]]]"
)]
fn a_comprehension_over_each_group_of_a_group_by(#[case] row: &str, #[case] expected: &str) {
    check_sink(
        &indoc::formatdoc!(
            r#"
        out = test_sink()
        {row}
        "#
        ),
        expected,
    );
}

/// An inner comprehension reading only the outer element, one level further in. The enclosing
/// value holds the group inside the pair with `z`. Refinement erasure removes the refinement the
/// filter on `x` put on that pair, so `collection_typed_at` (`src/ccl/planning/correlated.rs`)
/// finds the collection.
#[test]
fn a_comprehension_reading_only_the_element_under_a_further_level() {
    check_sink(
        indoc! {r"
            out = test_sink()
            out << [[[sum([x for y in g]) for x in g if x > 1] for z in [1]] for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]
        "},
        "[(): [[[1: 4]], [[2: 9, 3: 12, 4: 15]], [[5: 18, 6: 21, 7: 24]]]]",
    );
}

/// A group-by result held in two places, each iterated through `Iterable::elements`: the middle
/// operand of a chained comparison, which lowering places in both comparisons, and a group-by
/// nested in a key, which the key domain's predicate and the partition each hold.
#[rstest]
#[case::in_a_chained_comparison(
    r"0 < sum([sum(g) for g in groupby([1, 1, 2], \e -> e)]) < 100",
    Value::Bool(true)
)]
#[case::in_a_guard_s_chained_comparison(
    r"1 if 0 < sum([sum(g) for g in groupby([1, 1, 2], \e -> e)]) < 100 else 0",
    Value::int(1)
)]
#[case::nested_in_a_key(
    r"sum([sum(g) for g in groupby([1, 1, 2], \e -> sum([sum(h) for h in groupby([1, 1, 2], \f -> f)]))])",
    Value::int(4)
)]
fn a_group_by_held_twice_is_iterated(#[case] program: &str, #[case] expected: Value) {
    check_scalar(program, expected);
}

/// A group-by whose key function computes its key with a nested collection, a union, or a
/// conditional. The key function appears in the key domain's predicate and in the partition's,
/// and each copy's nested refinements read that copy's own parameter.
#[rstest]
#[case::a_filter_reading_the_element(indoc! {r#"
    out = test_sink()
    out << sum([sum(g) for g in groupby([1, 1, 2], \e -> sum([z for z in [1, 2, 3] if z > e]))])
"#}, "[(): 4]")]
#[case::a_conditional_on_the_element(indoc! {r#"
    out = test_sink()
    out << sum([sum(g) for g in groupby([1, 1, 2], \e -> (e if e > 1 else 0))])
"#}, "[(): 4]")]
#[case::a_union(indoc! {r#"
    out = test_sink()
    out << sum([sum(g) for g in groupby([1, 1, 2], \e -> sum([1, 2] ++ [3, 4]))])
"#}, "[(): 4]")]
#[case::a_conditional_collection(indoc! {r#"
    c: Bool = True
    out = test_sink()
    out << sum([sum(g) for g in groupby([1, 2, 3, 4], \e -> e // sum(box([1, 2]) if c else box([3, 4, 5])))])
"#}, "[(): 10]")]
#[case::a_filter_in_the_key_reads_the_binder(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum(g) for g in groupby([1, 1, 2], \e -> sum([z for z in [1, 2, 3] if z > i]))])
"#}, "[4, 4]")]
fn a_group_by_whose_key_computes_with_a_collection(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// A group-by under a loop whose key reads the loop's binder, over a source the loop's binder
/// filters: under `i = 1` the source is `[2, 3]`, two groups, and under `i = 2` it is `[3]`,
/// one.
#[test]
fn a_group_by_under_a_loop_over_a_source_the_loop_filters() {
    check_scalar(
        indoc! {r#"
            out: Feed(Int)
            for i in [1, 2]:
                out << sum([1 for g in groupby([x for x in [1, 2, 3] if x > i], \e -> e // i)])
            sum([v for v in out])
        "#},
        Value::int(3),
    );
}

/// A group-by under two loops whose key reads both binders: `[1, 2, 3]` keyed by `e // (i + j)`
/// has two groups where `i + j` is 2 or 3, and one where it is 4.
#[test]
fn a_group_by_under_a_nest_whose_key_reads_both_loops() {
    check_scalar(
        indoc! {r#"
            out: Feed(_)
            for i in [1, 2]:
                for j in [1, 2]:
                    out << sum([1 for g in groupby([1, 2, 3], \e -> e // (i + j))])
            sum([v for v in out])
        "#},
        Value::int(7),
    );
}

/// A group-by under a loop whose key reads the loop's binder, in shapes the compiler does not
/// compile yet. Each is refused as a compiler gap rather than reaching a later pass.
#[rstest]
#[case::whose_key_is_a_tuple(
    indoc! {r#"
        out: Feed(_)
        for i in [1, 2]:
            out << sum([1 for g in groupby([1, 2, 3], \e -> (e // i, e))])
        sum([v for v in out])
    "#},
    "and is a tuple or record is not supported yet"
)]
fn a_group_by_under_a_loop_not_compiled_yet(#[case] code: &str, #[case] gap: &str) {
    check_compile_error(code, gap);
}

/// A per-group count whose body does not read the row, `sum([1 for s in g])`. The body that reads
/// the row is `a_binop_pairs_two_projections_at_the_grouped_row`.
#[test]
fn a_per_group_count_that_ignores_the_row() {
    check_tile(
        &per_region_program("sum([1 for s in g])"),
        per_region(Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
    );
}

/// A `groupby` over a comprehension of records bound to a name first. The same comprehension
/// written inline as the `groupby` source is the `groupby_source` row of
/// `tests/it/generated_pairs.rs`, for its `rec_comp` and `rec_filtered` fillers.
#[test]
fn a_groupby_over_a_bound_comprehension_of_records() {
    check_tile(
        &sales_program(indoc! {r#"
            rows = [s for s in sales]
            [sum([s.amount for s in g]) for g in groupby(rows, \r -> r.region)]
        "#}),
        per_region(Tile::Scalar(ColumnValue::ints(vec![40, 300]))),
    );
}

/// Two per-group collections held in a record, over one bound grouping or each calling
/// `groupby(sales, …)` inline.
#[rstest]
#[case::one_bound_grouping(indoc! {r#"
    gs = groupby(sales, \r -> r.region)
    a = [sum([s.amount for s in g]) for g in gs]
    b = [sum([s.qty for s in g]) for g in gs]
    "#})]
#[case::two_inline_groupings(indoc! {r#"
    a = [sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)]
    b = [sum([s.qty for s in g]) for g in groupby(sales, \r -> r.region)]
    "#})]
fn two_per_group_collections_held_in_a_record(#[case] bindings: &str) {
    check_tile(&per_region_record(bindings), expected_per_region_record());
}

/// [`sales_program`] with `bindings`, answering the record `(a=a, b=b)`.
fn per_region_record(bindings: &str) -> String {
    sales_program(&format!("{bindings}(a=a, b=b)"))
}

/// The per-region amount and quantity sums of [`per_region_record`], as `(a=…, b=…)`.
fn expected_per_region_record() -> Tile {
    Tile::record(
        [
            (
                "a",
                per_region(Tile::Scalar(ColumnValue::ints(vec![40, 300]))),
            ),
            ("b", per_region(Tile::Scalar(ColumnValue::ints(vec![1, 6])))),
        ]
        .into_iter()
        .map(|(name, tile)| (SmolStr::from(name), tile))
        .collect(),
    )
}

/// A nested `for` over a group's rows, `[r for g in groupby(xs, \s -> s) for r in g]`, runs to
/// completion. It runs in a `cambra` child process with a time limit, so unbounded recursion,
/// which aborts or exhausts the process rather than unwinding, fails this test alone.
#[test]
fn a_nested_for_over_a_groups_rows() {
    // A healthy run of a program this size takes well under a second, so a few seconds already
    // shows it does not finish. The child's address space is capped as well, so a runaway
    // recursion fails this test rather than exhausting the machine.
    const LIMIT: Duration = Duration::from_secs(5);
    const ADDRESS_SPACE_KIB: u32 = 1_500_000;
    let path = std::env::temp_dir().join(format!(
        "cambra_nested_for_over_a_group_{}.cambra",
        std::process::id()
    ));
    std::fs::write(
        &path,
        indoc::indoc! {r#"
            import std::io::stdout
            import std::string
            xs = [1, 2]
            for row in [r for g in groupby(xs, \s -> s) for r in g]:
                stdout::writeln(string::from_int(row))
            "#},
    )
    .expect("the program file is written");
    let mut child = std::process::Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -v {ADDRESS_SPACE_KIB}; exec \"$0\" \"$1\""))
        .arg(crate::it::cli::executable())
        .arg(&path)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the command line spawns");
    // Drained while the child runs, so a child that fills the pipe is not blocked writing it.
    let mut stderr = child.stderr.take().expect("stderr is piped");
    let reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = std::io::Read::read_to_end(&mut stderr, &mut bytes);
        bytes
    });
    let started = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait on cambra") {
            break status;
        }
        if started.elapsed() > LIMIT {
            let _ = child.kill();
            let _ = child.wait();
            let _ = std::fs::remove_file(&path);
            panic!("the program did not finish within {LIMIT:?}");
        }
        std::thread::sleep(Duration::from_millis(100));
    };
    let stderr = reader.join().expect("cambra's stderr is read");
    let _ = std::fs::remove_file(&path);
    assert!(
        status.success(),
        "the program runs to completion; stderr:\n{}",
        String::from_utf8_lossy(&stderr)
    );
}

/// A comprehension's element type reads its key, and the consumer's element variable is one type
/// for every key: its lower bound crosses the key binder as a join
/// (`src/ccl/design/type-inference.md`, "The invariant"). The refinement reading the key is
/// dropped wherever it stands in a covariant position, so a refined component of a tuple or a
/// record joins as a refined scalar does.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case::scalar("sum([1 for u in set([x ^+ 1 for x in [1, 2, 3]])])")]
#[case::tuple_first("sum([1 for u in set([(x ^+ 1, 0) for x in [1, 2, 3]])])")]
#[case::tuple_second("sum([1 for u in set([(0, x ^+ 1) for x in [1, 2, 3]])])")]
#[case::record("sum([1 for u in set([(a=x ^+ 1, b=0) for x in [1, 2, 3]])])")]
#[case::nested("sum([1 for u in set([((x ^+ 1, 0), (b=x ^+ 2)) for x in [1, 2, 3]])])")]
fn a_set_of_key_dependent_elements(#[case] code: &str) {
    check_scalar(code, Value::int(3));
}

/// A generator whose key ranges over a read collection's own domain, narrowed by a binding outside
/// the refinement, composes with the collection: the values are paired, `▷ strength_over`, rather
/// than every key of the unfiltered source looked up again. A collection the term builds, as a
/// filtered comprehension reading the enclosing value, keeps its correlated site
/// (`src/ccl/design/optimization.md`, "A generator over a sum composes with its source").
#[rstest]
#[case::a_filter_over_a_let_bound_list(
    indoc! {"
        ys = [1, 2, 3, 4]
        xs = [z for z in ys if z > 2]"},
    "[[x + y for x in xs] for y in [10, 20]]",
    "[(): [[2: 13, 3: 14], [2: 23, 3: 24]]]",
    "xs ▷ const ▷ strength_over"
)]
#[case::a_group_beside_its_own_aggregate(
    "",
    r"[[x + sum(g) for x in g] for g in groupby([1, 2, 3, 4, 5], \x -> x // 2)]",
    "[(): [[2], [1: 7, 2: 8], [3: 13, 4: 14]]]",
    "(id, sum) ▷ strength_over"
)]
#[case::a_group_filter_is_the_only_read_of_the_outer_row(
    r#"rows = [(n=1, ok=True, s="a"), (n=2, ok=False, s="bb"), (n=3, ok=True, s="a"), (n=4, ok=True, s="ccc")]"#,
    r"[[sum([r.n for r in g if r.n > y]) for g in groupby(rows, \e -> e.n // 2)] for y in [1, 3]]",
    "[(): [[0, 5, 4], [0, 0, 4]]]",
    "▷ curry_over"
)]
#[case::a_loop_writer_over_a_filtered_list(
    indoc! {"
        ys = [1, 2, 3, 4]
        xs = [z for z in ys if z > 2]
        acc := 0
        for i in [1, 2]:
            acc := acc + sum([x + acc for x in xs])"},
    "acc",
    "[(): 28]",
    "(xs ▷ const, .0) ▷ strength_over"
)]
#[case::a_built_collection_its_scope_filters(
    "ys = [1, 2, 3]",
    "[sum([x * y + 1 for x in [z for z in [1, 2, 3, 4] if z > y]]) for y in ys]",
    "[(): [12, 16, 13]]",
    "▷ curry_over"
)]
fn a_generator_over_a_collection_its_scope_narrows(
    #[case] setup: &str,
    #[case] result: &str,
    #[case] expected: &str,
    #[case] planned_site: &str,
) {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::load::LoadedProgram;
    check_sink(
        &format!("{setup}\nout = test_sink()\nout << {result}\n"),
        expected,
    );
    let program = LoadedProgram::test(format!("{setup}\n{result}"));
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    let planned = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(planned.contains(planned_site), "{planned}");
    assert!(!planned.contains("curry_over ▷ strength_over"), "{planned}");
}

/// A filtered generator over a group splits into the filtered group and the element function, so
/// the filtered group's values are paired, `▷ filter_values ▷ map` under the strength, rather
/// than every source row ranged over and found again by its key. A filter reading the enclosing
/// value, a group bound outside the innermost comprehension, and a generator over a collection
/// built from the group keep the correlated site (`src/ccl/design/optimization.md`, "A filtered
/// generator over a group composes with the group").
#[rstest]
#[case::a_filter_on_the_group(
    "[[sum([x + y for x in g if x > 2]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]",
    "▷ filter_values ▷ map",
    "curry_over"
)]
#[case::two_filters_on_the_group(
    "[[sum([x + y for x in g if x > 1 if x < 6]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 25, 29, 0], [0, 45, 49, 0]]]",
    "▷ filter_values ▷ map",
    "curry_over"
)]
#[case::a_filter_reading_the_enclosing_value(
    "[[sum([x + y for x in g if x > y // 10]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 25, 29, 16], [0, 23, 49, 26]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_filter_aggregating_the_group(
    "[[sum([x + y for x in g if x >= max(g)]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[11, 13, 15, 16], [21, 23, 25, 26]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_filter_reading_a_comprehension_over_the_group(
    "[[sum([x + y for x in g if x * sum([1 for z in g]) > 4]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::an_element_reading_a_value_bound_inside_the_group_loop(
    "[[sum([x + z for x in g if x > 2]) for z in [1, 2]] for g in GROUPS]",
    "[(): [[0, 0], [4, 5], [11, 13], [7, 8]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::three_levels_with_the_group_between(
    "[[[sum([x + y + z for x in g if x > 2]) for z in [1, 2]] for g in GROUPS] for y in [10, 20]]",
    "[(): [[[0, 0], [14, 15], [31, 33], [17, 18]], [[0, 0], [24, 25], [51, 53], [27, 28]]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_generator_over_a_mapped_group(
    "[[sum([x + y for x in [z * 2 for z in g]]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[12, 30, 38, 22], [22, 50, 58, 32]]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
fn a_filtered_generator_over_a_group_pairs_the_groups_values(
    #[case] result: &str,
    #[case] expected: &str,
    #[case] planned_site: &str,
    #[case] absent: &str,
) {
    let result = result.replace("GROUPS", r"groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)");
    check_sink(&format!("out = test_sink()\nout << {result}\n"), expected);
    let planned = planned_algebra(&result);
    assert!(planned.contains(planned_site), "{planned}");
    assert!(!planned.contains(absent), "{planned}");
}

/// A filter may read a constant of the program besides its element and the group: the filtered
/// group then still reads only the group, and is paired as an unfiltered one is. A name bound
/// inside a comprehension or a loop body may read the enclosing value, so a filter reading one
/// keeps the correlated site, and so does an element that reads only constants besides the
/// group (`src/ccl/design/optimization.md`, "A filtered generator over a group composes with the
/// group").
#[rstest]
#[case::a_filter_reading_a_constant(
    indoc! {r"
        t = 2
        out << [[sum([x + y for x in g if x > t]) for g in GROUPS] for y in [10, 20]]"},
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]",
    "▷ filter_values ▷ map",
    "curry_over"
)]
#[case::an_element_reading_only_a_constant(
    indoc! {r"
        t = 1
        out << [sum([x + t for x in g if x > 2]) for g in GROUPS]"},
    "[(): [0, 4, 11, 7]]",
    "▷ filter_values ▷ map",
    "strength_over"
)]
#[case::a_filter_reading_a_name_a_loop_body_binds(
    indoc! {r"
        for y in [10, 20]:
            t = y // 5
            out << [sum([x + y for x in g if x > t]) for g in GROUPS]"},
    "[[0, 13, 29, 16], [0, 0, 25, 26]]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_filter_reading_a_match_payload(
    indoc! {r"
        o = `some(2)
        r = match o:
            case `some(t):
                sum([sum([sum([x + y for x in g if x > t]) for g in GROUPS]) for y in [10, 20]])
            case `none:
                0
        out << r"},
    "[(): 156]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_filter_reading_a_let_in_a_match_arm(
    indoc! {r"
        o = `some(2)
        r = match o:
            case `some(t):
                u = t + 0
                sum([sum([sum([x + y for x in g if x > u]) for g in GROUPS]) for y in [10, 20]])
            case `none:
                0
        out << r"},
    "[(): 156]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
#[case::a_filter_reading_a_let_of_constants(
    indoc! {r"
        s = 1
        t = s + 1
        out << [[sum([x + y for x in g if x > t]) for g in GROUPS] for y in [10, 20]]"},
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]",
    "▷ filter_values ▷ map",
    "curry_over"
)]
#[case::a_filter_reading_a_loop_carried_variable(
    indoc! {r"
        t := 0
        acc := 0
        for y in [10, 20]:
            acc := acc + sum([sum([x + y for x in g if x > t]) for g in GROUPS])
            t := y // 5
        out << acc"},
    "[(): 179]",
    "▷ curry_over",
    "curry_over ▷ strength_over"
)]
fn a_filtered_generator_reading_a_constant(
    #[case] code: &str,
    #[case] expected: &str,
    #[case] planned_site: &str,
    #[case] absent: &str,
) {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::load::LoadedProgram;
    let code = code.replace("GROUPS", r"groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)");
    let code = format!("out = test_sink()\n{code}\n");
    check_sink(&code, expected);
    let program = LoadedProgram::test(&code);
    let mut ctx = GlobalContext::default();
    ctx.register_test_sink("out");
    let compiled = compile_program(&mut ctx, &program).unwrap_or_render(&program);
    let planned = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(planned.contains(planned_site), "{planned}");
    assert!(!planned.contains(absent), "{planned}");
}

/// A generator over a dependent collection, one whose values' types name their keys, composes
/// with the collection: the outer strength pairs each `y` with the collection's values rather than
/// with its keys and a lookup of each value by key. A group-by is then planned with one
/// `converse` instead of two. A collection built from the enclosing value keeps its correlated
/// site (`src/ccl/design/optimization.md`, "A generator over a dependent source composes with its
/// source").
#[rstest]
#[case::a_sum_over_each_group(
    "[[sum([x + y for x in g]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[11, 25, 29, 16], [21, 45, 49, 26]]]",
    "▷ map) ▷ const ▷ strength_over ≫ ((.1, .0) ▷ strength_over",
    1
)]
#[case::a_filter_on_each_group(
    "[[sum([x + y for x in g if x > 2]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::aggregates_from_both_sides_of_strength(
    "[[sum([x + 1 for x in g]) - max(h) for h in GROUPS] for g in GROUPS]",
    "[(): [[1, -1, -3, -4], [6, 4, 2, 1], [10, 8, 6, 5], [6, 4, 2, 1]]]",
    "≫ max) ▷ const, ((id, 1 ▷ const) ▷ zip ≫ add) ▷ map ≫ sum) ▷ strength_over ≫ ((.0, .1) ▷ zip ≫ sub) ▷ map",
    2
)]
#[case::correlated_inner_source_reads_the_original_outer_group(
    "[[sum(g) - x for x in g] for g in GROUPS]",
    "[(): [[0], [1: 3, 2: 2], [3: 5, 4: 4], [5: 0]]]",
    "(id, sum) ▷ strength_over ≫ ((.0, .1) ▷ zip ≫ sub) ▷ map",
    1
)]
#[case::each_group_s_sum_beside_the_outer_value(
    "[[sum(g) + y for g in GROUPS] for y in [10, 20]]",
    "[(): [[11, 15, 19, 16], [21, 25, 29, 26]]]",
    "▷ map ≫ sum) ▷ const ▷ strength_over ≫ ((.1, .0) ▷ zip ≫ add) ▷ map",
    1
)]
#[case::map_the_group_before_its_sum(
    "[[sum([x + 1 for x in g]) + y for g in GROUPS] for y in [10, 20]]",
    "[(): [[12, 17, 21, 17], [22, 27, 31, 27]]]",
    "add) ▷ map ≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::a_direct_fold_and_a_mapped_fold_keep_their_own_values(
    "[[(sum([x + 1 for x in g]) + y) - sum(g) for g in GROUPS] for y in [10, 20]]",
    "[(): [[11, 12, 12, 11], [21, 22, 22, 21]]]",
    "add) ▷ map ≫ sum, sum) ▷ zip) ▷ const ▷ strength_over",
    1
)]
#[case::distinct_maps_feeding_the_same_fold(
    "[[(sum([x + 1 for x in g]) + y) - sum([x * 2 for x in g]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[10, 7, 3, 5], [20, 17, 13, 15]]]",
    "mul) ▷ map ≫ sum) ▷ zip) ▷ const ▷ strength_over",
    1
)]
#[case::a_group_filter_before_the_map_and_fold(
    "[[sum([x + 1 for x in g if x > 2]) + y for g in GROUPS] for y in [10, 20]]",
    "[(): [[10, 14, 21, 17], [20, 24, 31, 27]]]",
    "add) ▷ map ≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::same_map_and_fold_shared_in_two_arms(
    "[[(sum([x + 1 for x in g]) + y) - sum([x + 1 for x in g]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[10, 10, 10, 10], [20, 20, 20, 20]]]",
    "add) ▷ map ≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::different_group_filters_keep_distinct_sums(
    "[[(sum([x + 1 for x in g if x > 2]) + y) - sum([x + 1 for x in g if x > 4]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[10, 14, 15, 10], [20, 24, 25, 20]]]",
    "sum) ▷ zip) ▷ const ▷ strength_over",
    1
)]
#[case::empty_outer_rows_allow_a_shared_group_sum(
    "[[sum([x + 1 for x in g]) + y for g in GROUPS] for y in [1, 2] if y < 0]",
    "[(): []]",
    "add) ▷ map ≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::a_division_by_the_row_value_stays_in_its_nonzero_branch(
    "[[sum([x // y for x in g]) if y != 0 else 0 for g in GROUPS] for y in [0, 2]]",
    "[(): [[0, 0, 0, 0], [0, 2, 4, 3]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::filtered_outer_rows_get_the_mapped_group_sums(
    "[[sum([x + 1 for x in g]) + y for g in GROUPS] for y in [10, 20] if y > 10]",
    "[(): [1: [22, 27, 31, 27]]]",
    "add) ▷ map ≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::a_conditional_mapped_fold_keeps_its_guard(
    "[[sum([x + 1 for x in g]) + y if y > 0 else 0 for g in GROUPS] for y in [0, 1]]",
    "[(): [[0, 0, 0, 0], [3, 8, 12, 8]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::a_row_dependent_inner_filter_keeps_the_fold_with_its_row(
    "[[sum([x + 1 for x in g if x > y]) + y for g in GROUPS] for y in [2, 4]]",
    "[(): [[2, 6, 13, 9], [4, 4, 10, 11]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::two_scalar_reads_of_the_group(
    "[[(sum(g) + y) - max(g) for g in GROUPS] for y in [10, 20]]",
    "[(): [[10, 12, 14, 10], [20, 22, 24, 20]]]",
    "(sum, max) ▷ zip) ▷ const ▷ strength_over",
    1
)]
#[case::repeated_reads_share_one_group_sum(
    "[[(sum(g) + y) * (sum(g) - y) for g in GROUPS] for y in [1, 2]]",
    "[(): [[0, 24, 80, 35], [-3, 21, 77, 32]]]",
    "≫ sum) ▷ const ▷ strength_over ≫ (((.1, .0) ▷ zip ≫ add, (.1, .0) ▷ zip ≫ sub) ▷ zip ≫ mul) ▷ map",
    1
)]
#[case::a_conditional_group_sum_keeps_its_gate(
    "[[sum(g) + y if y > 0 else 0 for g in GROUPS] for y in [0, 1]]",
    "[(): [[0, 0, 0, 0], [2, 6, 10, 7]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::an_empty_outer_iteration_keeps_its_broadcast_guard(
    "[[sum(g) + y for g in GROUPS] for y in [1, 2] if y < 0]",
    "[(): []]",
    "≫ sum) ▷ const ▷ strength_over",
    1
)]
#[case::a_filter_reading_the_outer_value(
    "[[sum([x + y for x in g if x > y // 10]) for g in GROUPS] for y in [10, 20]]",
    "[(): [[0, 25, 29, 16], [0, 23, 49, 26]]]",
    "▷ map) ▷ const ▷ strength_over",
    1
)]
#[case::a_collection_filtered_per_key(
    "[[sum([x + y for x in c]) for c in [[z for z in [1, 2, 3, 4, 5, 6] if z > k] for k in [1, 2, 3]]] for y in [10, 20]]",
    "[(): [[70, 58, 45], [120, 98, 75]]]",
    "▷ curry_over) ▷ const ▷ strength_over ≫ ((.1, .0) ▷ strength_over",
    0
)]
#[case::a_group_by_of_a_collection_built_from_the_outer_value(
    r"[[sum(g) for g in groupby([v + y for v in [1, 2, 3, 4]], \x -> x // 2)] for y in [10, 20]]",
    "[(): [[5: 11, 6: 25, 7: 14], [10: 21, 11: 45, 12: 24]]]",
    "▷ curry_over ≫ sum) ▷ curry_over",
    1
)]
#[case::a_filter_reading_the_enclosing_value_through_its_type(
    "[[sum([x + y for x in c]) for c in [[z for z in [1, 2, 3, 4, 5, 6] if z > k + y] for k in [1, 2, 3]]] for y in [0, 1]]",
    "[(): [[20, 18, 15], [22, 18, 13]]]",
    "▷ curry_over) ▷ zip ≫ (.1, .0 ≫ .0) ▷ strength_over",
    0
)]
#[case::two_fields_of_the_enclosing_record(
    "[[sum([x + r.a * r.b for x in g]) for g in GROUPS] for r in [(a=1, b=2), (a=3, b=4)]]",
    "[(): [[3, 9, 13, 8], [13, 29, 33, 18]]]",
    "(.1, (.0 ≫ .a, .0 ≫ .b) ▷ zip ≫ (id ≫ .0, id ≫ .1) ▷ zip ≫ mul) ▷ strength_over",
    1
)]
#[case::each_group_s_sum_beside_a_field_of_the_enclosing_record(
    "[[sum(g) + r.a for g in GROUPS] for r in [(a=1, b=2), (a=3, b=4)]]",
    "[(): [[2, 6, 10, 7], [4, 8, 12, 9]]]",
    "≫ sum) ▷ const, .a) ▷ strength_over ≫ ((.1, .0) ▷ zip ≫ add) ▷ map",
    1
)]
#[case::each_collection_s_sum_beside_a_field_of_the_enclosing_record(
    "[[sum(g) + r.a for g in [[z for z in [1, 2, 3, 4, 5, 6] if z > k] for k in [1, 2, 3]]] for r in [(a=1, b=2), (a=3, b=4)]]",
    "[(): [[21, 19, 16], [23, 21, 18]]]",
    "≫ sum) ▷ const, .a) ▷ strength_over ≫ ((.1, .0) ▷ zip ≫ add) ▷ map",
    0
)]
fn a_generator_over_a_dependent_collection_composes_with_it(
    #[case] result: &str,
    #[case] expected: &str,
    #[case] planned_site: &str,
    #[case] converses: usize,
) {
    let result = result.replace("GROUPS", r"groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)");
    check_sink(&format!("out = test_sink()\nout << {result}\n"), expected);
    let planned = planned_algebra(&result);
    assert!(planned.contains(planned_site), "{planned}");
    assert_eq!(planned.matches("converse").count(), converses, "{planned}");
}

#[rstest]
#[case::outer(
    "[sum([x + (y // 3) for x in xs]) for y in ys]",
    "strength_over ≫ ((.1, .0) ▷ zip ≫ add) ▷ map",
    "Function [ (): Function [ u0: 10, u1: 14 ] ]"
)]
#[case::inner(
    "[sum([(x // 2) + y for x in xs]) for y in ys]",
    "(xs ▷ map_domain ≫ xs ≫ (id, 2 ▷ const) ▷ zip ≫ floor_div) ▷ const ▷ strength_over",
    "Function [ (): Function [ u0: 9, u1: 17 ] ]"
)]
fn one_sided_division_moves_before_strength(
    #[case] expression: &str,
    #[case] placement: &str,
    #[case] expected: &str,
) {
    use cambra::ccl::context::{CompileResultExt, compile_program};
    use cambra::ccl::load::LoadedProgram;
    use cambra::ccl::symbolic::symbolic;
    use cambra::interpreter::dispatcher::run_program;

    let mut ctx = GlobalContext::default();
    for (name, values) in [("source1", [2, 8]), ("source2", [2, 6])] {
        let source =
            TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
        {
            let mut source = source.write().unwrap();
            source.add_data(&[
                (Value::UInt(0), Value::int(values[0])),
                (Value::UInt(1), Value::int(values[1])),
            ]);
            source.set_yield_predicate(Predicate::True);
        }
        ctx.register_source(source);
    }
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(formatdoc! {"
        out = test_sink()
        xs = source1()
        ys = source2()
        out << {expression}
    "});
    let mut program = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let plan = symbolic(&program.ast);
    run_program(&mut program, 1).unwrap();
    assert_eq!(sink.value().unwrap().to_string(), expected);
    assert!(plan.contains(placement), "{plan}");
    assert_eq!(plan.matches("floor_div").count(), 1, "{plan}");
    let (before_strength, _) = plan.split_once("strength_over").unwrap();
    assert!(before_strength.contains("floor_div"), "{plan}");
}

/// Both sides project an amount from their group elements before pairing the sums.
#[rstest]
#[case::record("", "(amount=1)", "(amount=2)", "(amount=3)", "p.amount")]
#[case::nominal(
    "type Price = {amount: Int}",
    "Price::new(amount=1)",
    "Price::new(amount=2)",
    "Price::new(amount=3)",
    "p.extract().amount"
)]
fn field_sums_move_before_strength(
    #[case] decl: &str,
    #[case] first: &str,
    #[case] second: &str,
    #[case] third: &str,
    #[case] amount: &str,
) {
    use cambra::ccl::context::{CompileResultExt, compile_program};
    use cambra::ccl::load::LoadedProgram;
    let setup = format!(
        "{decl}\nprices = [{first}, {second}, {third}]\ngroups = groupby(prices, \\p -> {amount} // 2)"
    );
    let result = format!(
        "[[sum([{amount} for p in g]) - sum([{amount} for p in h]) for h in groups] for g in groups]"
    );
    check_sink(
        &format!("{setup}\nout = test_sink()\nout << {result}\n"),
        "[(): [[0, -4], [4, 0]]]",
    );
    let program = LoadedProgram::test(format!("{setup}\n{result}"));
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    let planned = cambra::ccl::symbolic::symbolic(&compiled.ast);
    let projection = if decl.is_empty() {
        ".amount"
    } else {
        "(variant_project(`new) ≫ .amount)"
    };
    let fold = format!("{projection} ▷ map ≫ sum");
    assert!(
        planned.contains(&format!("{fold}) ▷ const, {fold}) ▷ strength_over")),
        "{planned}"
    );
}

#[rstest]
#[case::record(
    "boxes = [(values=[1, 2]), (values=[4, 5])]",
    "b.values",
    ".values ≫ sum) ▷ strength_over"
)]
#[case::nominal(
    "type Boxed = {values: Array(2, Int)}\nboxes = [Boxed::new(values=[1, 2]), Boxed::new(values=[4, 5])]",
    "b.extract().values",
    "variant_project(`new) ≫ .values ≫ sum) ▷ strength_over"
)]
fn sum_of_a_collection_field_moves_before_strength(
    #[case] setup: &str,
    #[case] values: &str,
    #[case] site: &str,
) {
    use cambra::ccl::context::{CompileResultExt, compile_program};
    use cambra::ccl::load::LoadedProgram;
    let result = format!("[[sum({values}) + y for y in [10, 20]] for b in boxes]");
    check_sink(
        &format!("{setup}\nout = test_sink()\nout << {result}\n"),
        "[(): [[13, 23], [19, 29]]]",
    );
    let program = LoadedProgram::test(format!("{setup}\n{result}"));
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    let planned = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(planned.contains(site), "{planned}");
}

/// Nested generators over one dependent source, read as a variable or as a projection, compose
/// each with the source without one chain capturing the other's key: each chain rebinds the
/// source's type under a fresh binder (`src/ccl/design/optimization.md`, "A generator over a
/// dependent source composes with its source").
#[rstest]
#[case::over_a_variable(indoc! {r"
    gs = groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)
    out << [[sum(g) + sum(h) for h in gs] for g in gs]"})]
#[case::over_a_projection(indoc! {r"
    p = (groupby([1, 2, 3, 4, 5, 6], \x -> x // 2), 1)
    out << [[sum(g) + sum(h) for h in p.0] for g in p.0]"})]
fn nested_generators_over_one_dependent_source_keep_their_keys(#[case] code: &str) {
    check_sink(
        &format!("out = test_sink()\n{code}\n"),
        "[(): [[2, 6, 10, 7], [6, 10, 14, 11], [10, 14, 18, 15], [7, 11, 15, 12]]]",
    );
}

/// A group-by of each group of a group-by variable, under a filtered generator whose value the
/// innermost element reads, gives the same values as on the correlated plan. The generator over
/// the groups has a type that spells each group as `k ▷ gs`, so it does not compose with `gs`
/// and keeps its correlated site (`src/ccl/design/optimization.md`, "A generator over a
/// dependent source composes with its source").
#[test]
fn a_group_by_of_each_group_under_a_filtered_generator() {
    let groups = r"gs = groupby([2, 4, 6, 8], \x -> x // 2)";
    let result = r"[[[sum(h) + r.a for h in groupby(g, \x -> x // 2)] for g in gs] for r in [(a=1, b=2), (a=3, b=4)] if r.a > 0]";
    check_sink(
        &format!("out = test_sink()\n{groups}\nout << {result}\n"),
        "[(): [[1: [1: 3], 2: [2: 5], 3: [3: 7], 4: [4: 9]], [1: [1: 5], 2: [2: 7], 3: [3: 9], 4: [4: 11]]]]",
    );
    let planned = planned_algebra(&format!("{groups}\n{result}"));
    assert!(
        planned.contains("gs ▷ map_domain ▷ const ▷ strength_over"),
        "{planned}"
    );
    assert_eq!(planned.matches("converse").count(), 2, "{planned}");
}

/// Known bug, on main before the composition too: without the filter on the outermost generator,
/// the group-by of each group meets the post-lambda-elim invariant-domain check with two spellings
/// of one group, `gs[σ.1]` and the pair's `.1`.
#[rstest]
#[case::reading_a_record_field(indoc! {r"
    gs = groupby([2, 4, 6, 8], \x -> x // 2)
    out << [[[sum(h) + r.a for h in groupby(g, \x -> x // 2)] for g in gs] for r in [(a=1, b=2), (a=3, b=4)]]"})]
#[case::a_filter_on_each_group(indoc! {r"
    gs = groupby([2, 4, 6, 8], \x -> x // 2)
    out << [[[x + y for x in g if x > 2] for g in gs] for y in [1, 2]]"})]
#[should_panic(expected = "post-lambda-elim produced an invalid tree")]
fn a_group_of_a_group_by_variable_under_an_enclosing_generator(#[case] code: &str) {
    check_sink(&format!("out = test_sink()\n{code}\n"), "");
}

/// A generator over a group-by whose element reads a loop's binder beside each group's sum,
/// accumulated across the loop.
#[test]
fn each_group_s_sum_beside_a_loop_binder_accumulates() {
    check_sink(
        indoc! {r"
            out = test_sink()
            acc := 0
            for i in [1, 2]:
                acc := acc + sum([sum(g) + i for g in groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)])
            out << acc
        "},
        "[(): 54]",
    );
}

/// The pushed group sum is shared across two outer rows. The rows read the balance on
/// opposite sides of its write; weighting the first read distinguishes their order.
#[test]
fn strength_pushdown_preserves_reads_before_and_after_a_write() {
    let code = indoc! {r"
        balance: Cell(Int) := 3
        results: Feed(Int)
        with begin():
            before = balance
            balance := balance + 2
            after = balance
            ys = [10 * before if k == 0 else after for k in [0, 1]]
            groups = groupby([1, 2, 3], \x -> x // 2)
            results << sum([sum([sum(g) + y for g in groups]) for y in ys])
        sum(results)
    "};
    let (plan, tile) = run_pipeline_with_ctx(&mut GlobalContext::default(), code);
    let planned = cambra::ccl::symbolic::symbolic(&plan);
    assert!(
        planned.contains("≫ sum) ▷ const ▷ strength_over"),
        "{planned}"
    );
    assert_eq!(
        scalar_tile_to_column_value(tile).as_single().unwrap(),
        Value::int(82)
    );
}
