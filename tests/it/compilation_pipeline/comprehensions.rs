//! List and generator comprehensions: basic mappings, let capture, tuple
//! bodies, filters, and UDFs used inside / containing comprehension filters.

use std::collections::HashMap;
use std::time::Duration;

use bit_set::BitSet;
use cambra::interpreter::{
    ColumnValue, Predicate, Tile, Value, sort_function_by_domain, tuple_field,
};
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;

#[test]
fn nested_conditional_does_not_capture_a_sibling_arms_division() {
    check_scalar(
        "sum([10 // x if x > 1 else (10 // x if x != 0 else 0) for x in [2, 1, 0]])",
        Value::int(15),
    );
}

// ---------------------------------------------------------------------------
// Basic list comprehensions
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("[x for x in [10, 20]]", make_int_list(&[10, 20]))]
#[case("[42 for x in [10, 20]]", make_int_list(&[42, 42]))]
#[case("[y for y in [x for x in [10, 20]]]", make_int_list(&[10, 20]))]
#[case("[x + 2 for x in [10, 20]]", make_int_list(&[12, 22]))]
// Nested *filtered* comprehensions (filter over a filtered comprehension). At
// depth ≥3 this used to panic in lambda-elim: a refinement predicate carrying a
// nested refinement over `__elem` made `is_free` mis-report the (bound) element
// binder as free, tripping the "value-dependent dependent function" guard.
#[case("[a for a in [b for b in [1, 2, 3, 4] if b < 3] if a < 3]", make_int_list(&[1, 2]))]
#[case(
    "[a for a in [b for b in [c for c in [1, 2, 3, 4] if c < 3] if b < 3] if a < 3]",
    make_int_list(&[1, 2])
)]
fn test_comprehensions(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// ---------------------------------------------------------------------------
// Comprehensions with let capture
// ---------------------------------------------------------------------------
//
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("y = 5; [x + y for x in [10, 20]]", make_int_list(&[15, 25]))]
#[case("y = 1; z = [1,2,3]; [x + y for x in z]", make_int_list(&[2, 3, 4]))]
#[case("y = 1; z = [(1, 'a'),(2, 'b'),(3, 'c')]; [x.0 + y for x in z]", make_int_list(&[2, 3, 4]))]
fn test_comprehensions_let_capture(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// ---------------------------------------------------------------------------
// Comprehensions with tuple body
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("[(y, y).1 for y in [10, 20]]", make_int_list(&[10, 20]))]
#[case("[y.0 for y in [(10, 'a'), (20, 'b')]]", make_int_list(&[10, 20]))]
#[case(
    "[(y, 100) for y in [(10, 'a'), (20, 'b')]]",
    Tile::data_function(Tile::from_indices(vec![0, 1]), Box::new(Tile::record(HashMap::from([
            (
                tuple_field(0),
                Tile::record(HashMap::from([
                    (tuple_field(0), Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                    (
                        tuple_field(1),
                        Tile::Scalar(ColumnValue::Strings(vec![
                            "a".into(),
                            "b".into(),
                        ])),
                    ),
                ])),
            ),
            (tuple_field(1), Tile::Scalar(ColumnValue::ints(vec![100, 100]))),
        ]))), Predicate::True, BitSet::new())
)]
fn test_comprehensions_tuple_body(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// ---------------------------------------------------------------------------
// Filtered comprehensions
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("[x for x in [1, 2, 3] if x < 0]", make_int_list(&[]))]
#[case("[x for x in [1, 2, 3] if x > 0]", make_int_list(&[1, 2, 3]))]
#[case("[x for x in [1, 2, 3] if x > 10]", make_int_list(&[]))]
#[case(
    "[x for x in [1, 2, 3] if x == 2]",
    Tile::data_function(Tile::from_indices(vec![1]), Box::new(Tile::Scalar(ColumnValue::ints(vec![2]))), Predicate::True, BitSet::new())
)]
#[case(
    "[x for x in [1, 2, 3, 4, 5] if x > 1 if x < 5]",
    Tile::data_function(Tile::from_indices(vec![1, 2, 3]), Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3, 4]))), Predicate::True, BitSet::new())
)]
fn test_comprehensions_filtered(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// A filter that **aggregates a collection**. The restrict evaluates the predicate per
/// element, and the aggregate's operand is an iteration site inside it.
#[rstest]
#[timeout(Duration::from_secs(10))]
// The predicate reads no element: `sum([1, 2]) > 2` holds, so every element stays.
#[case::constant("sum([q for q in [1, 2, 3] if sum([1, 2]) > 2])", 6)]
// `q > 2` keeps 3.
#[case::beside_the_element("sum([q for q in [1, 2, 3] if q > max([1, 2])])", 3)]
// A named collection, the control: a `let`-bound collection is an iteration site at its
// binding, so it needs none of the filter's planning. `q > 1` keeps 2 + 3.
#[case::named_collection(
    indoc! {r"
        zs = [1, 2]
        sum([q for q in [1, 2, 3] if q > sum(zs) - 2])
    "},
    5
)]
// A filtered collection: `sum([z for z in [1, 2] if z > 1])` is 2, so `q > 2` keeps 3.
#[case::filtered_collection(
    "sum([q for q in [1, 2, 3] if q > sum([z for z in [1, 2] if z > 1])])",
    3
)]
// A boxed source: `q > 2` keeps 3.
#[case::boxed_source("sum([q for q in box([1, 2, 3]) if q > sum([1, 1])])", 3)]
// A conditional collection: the first leg is taken, and `q > 2` keeps 3.
#[case::conditional_source(
    indoc! {r"
        c: Bool = True
        sum([q for q in (box([1, 2, 3]) if c else box([4])) if q > sum([1, 1])])
    "},
    3
)]
// Two generators, the filter on the first: `q > 2` keeps the pairs (3, 10) and (3, 20).
#[case::two_generators(
    "sum([q + r for q in [1, 2, 3] for r in [10, 20] if q > sum([1, 1])])",
    36
)]
// A per-group filter: groups [1], [2, 3] and [4], and `x > 1` keeps 2, 3 and 4.
#[case::per_group(
    r"sum([sum([x for x in g if x > sum([0, 1])]) for g in groupby([1, 2, 3, 4], \v -> v // 2)])",
    9
)]
// An equi-join whose key side aggregates: `a == b + 1` keeps (2, 1) and (3, 2).
#[case::join_key(
    "sum([a for a in [1, 2, 3] for b in [1, 2, 3] if a == b + max([0, 1])])",
    5
)]
// The same, the aggregate on the other side.
#[case::join_key_left(
    "sum([a for a in [1, 2, 3] for b in [1, 2, 3] if a - sum([1, 0]) == b])",
    5
)]
// A filter bounded by an aggregate over the element: 1 and 2 stay, and 3 does not exceed 1 + 2.
#[case::correlated_bound(
    "sum([q for q in [1, 2, 3] if q > sum([z for z in [1, 2] if z < q])])",
    3
)]
// A filter reading the element: `x` stays where a larger element remains to sum above 1.
#[case::correlated_filter(
    "sum([x for x in [1, 2, 3] if sum([z for z in [1, 2, 3] if z > x]) > 1])",
    3
)]
// A conditional collection: the sum is 2, so `q > 2` keeps 3.
#[case::conditional_collection(
    indoc! {r"
        c: Bool = True
        sum([q for q in [1, 2, 3] if q > sum([1, 1] if c else [3, 4])])
    "},
    3
)]
// A conditional between rows of different domains: the sum is 1, so `q > 1` keeps 2 + 3.
#[case::boxed_conditional(
    indoc! {r"
        c: Bool = True
        sum([q for q in [1, 2, 3] if q > sum(box([1]) if c else box([3, 4]))])
    "},
    5
)]
fn a_filter_aggregates_a_collection(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A filter whose predicate aggregates a comprehension filtered by the outer element: the
/// predicate runs as a correlated site of its own.
#[test]
fn a_filter_aggregating_a_correlated_comprehension() {
    check_sink(
        indoc! {r#"
        out = test_sink()
        out << sum([x for x in [1, 2, 3] if sum([z for z in [1, 2, 3] if z > x]) > 1])
    "#},
        "[(): 3]",
    );
}

/// A filter reading a binding of the loop body that writes a mutable variable. The binding
/// stays a binding in the writer, and the comprehension's type names it in its refinement,
/// so the binding is discharged there.
#[test]
fn a_filter_reading_a_binding_of_a_writing_loop_body() {
    check_sink(
        indoc! {r#"
        out = test_sink()
        acc := 1
        for r in [1, 2]:
            t = acc + r
            acc := sum([z for z in [1, 2, 3, 4] if z > t])
            out << acc
    "#},
        "[7, 0]",
    );
}

/// A loop-body binding holding a comprehension that reads an earlier binding, aggregated
/// beside a read of that binding. The comprehension takes the binding's value; the read
/// beside it shares the binding.
#[test]
fn a_comprehension_binding_reading_a_binding_of_a_writing_loop_body() {
    check_sink(
        indoc! {r#"
        out = test_sink()
        acc := 2
        for r in [1, 2]:
            t = acc + r
            xs = [z * t for z in [1, 2, 3, 4] if z > t]
            acc := acc + 1
            out << sum(xs) + t
    "#},
        "[15, 5]",
    );
}

/// A binding of an `if` arm read by a comprehension in the same arm. The arm's bindings stay
/// apart from the loop body's, and the comprehension reads the one it needs under its map.
#[test]
fn a_comprehension_reading_a_binding_of_its_arm() {
    check_sink(
        indoc! {r#"
        out = test_sink()
        x := 0
        for i in [1, 2, 3]:
            if i > 1:
                t = i + 1
                x += sum([z * t for z in [1, 2, 3, 4] if z > t])
            out << x
    "#},
        "[0, 12, 12]",
    );
}

/// A sum over a comprehension reading an earlier sum twice. Both sums stay bindings of the
/// loop body, and the second reads the first under its map.
#[test]
fn a_sum_reading_an_earlier_sum_of_the_loop_body() {
    check_sink(
        indoc! {r#"
        out = test_sink()
        x := 0
        for i in [1, 2, 3]:
            a = sum([z + i for z in [1, 2]])
            b = sum([z + a + a for z in [1, 2]])
            x += b + b
            out << x
    "#},
        "[46, 108, 186]",
    );
}

// A *let-bound* (and therefore generalized) UDF referenced from inside a
// filter predicate. The predicate's `f(x)` use lives inside the cast-target
// refinement, not the main expression tree — exercising the coalesce walk's
// specialization of uses reachable only through refinement predicates.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_udf_used_inside_filter_predicate() {
    let code = indoc::indoc! {r#"
        f = \x -> x > 1
        [x for x in [1, 2, 3] if f(x)]"#};
    check_tile(
        code,
        Tile::data_function(
            Tile::from_indices(vec![1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// The dual of the test above: the generalized definition itself *contains*
// the filter, so the specialization clone carries a cast-target refinement.
// Exercises `freshen_expr_types`' predicate-cell de-aliasing for anchored
// (cast-target) predicates.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_udf_containing_filter() {
    let code = indoc::indoc! {r#"
        f = \xs -> [x for x in xs if x > 1]
        f([1, 2, 3])"#};
    check_tile(
        code,
        Tile::data_function(
            Tile::from_indices(vec![1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// ---------------------------------------------------------------------------
// Generator expressions — equivalent to list comprehensions
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("(x for x in [10, 20])", make_int_list(&[10, 20]))]
#[case("(x + 2 for x in [10, 20])", make_int_list(&[12, 22]))]
fn test_generator_expressions(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// Filtered generator expression — parity with filtered list comp.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    "(x for x in [1, 2, 3, 4, 5] if x > 2)",
    Tile::data_function(Tile::from_indices(vec![2, 3, 4]), Box::new(Tile::Scalar(ColumnValue::ints(vec![3, 4, 5]))), Predicate::True, BitSet::new())
)]
fn test_generator_expression_filtered(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// A **filtered comprehension as a loop source**. Recorded here as a shape that failed the
/// post-planning typecheck on the `Transact` it becomes; it compiles now that a compiled
/// refinement predicate is declared the column it is, the `Transact`'s own filter having
/// been the predicate that met its source at the incomparable kind.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_filtered_comprehension_drives_a_mutation_loop() {
    check_scalar(
        indoc! {r"
            x = [1, 2, 3]
            total := 0
            for y in [z for z in x if z > 1]:
                total += y
            total"},
        Value::int(5),
    );
}

/// A filter over a same-domain conditional source is applied. The source is bound ahead of the
/// comprehension and realized in its binding, so the filter's predicate reads the binder rather
/// than holding a copy of the conditional, and restricts the realized union like any collection.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {r"
    c: Bool = True
    sum([y for y in ([1, 5] if c else [3, 4]) if y > 2])"}, Value::int(5))]
#[case(indoc! {r"
    c: Bool = False
    sum([y for y in ([1, 5] if c else [3, 4]) if y > 2])"}, Value::int(7))]
fn a_filter_over_a_same_domain_conditional_is_applied(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A filter over a `++` source restricts the positional union of its operands' keys: bound ahead
/// like any filtered source, each key is an arm's tag with that arm's index, and the restrict
/// matches it as one value.
#[rstest]
#[case::inline("sum([y for y in ([1, 5] ++ [3, 4]) if y > 2])")]
#[case::let_bound(indoc! {r"
    xs = [1, 5] ++ [3, 4]
    sum([y for y in xs if y > 2])"})]
fn a_filter_over_a_union_source_is_applied(#[case] code: &str) {
    check_scalar(code, Value::int(12));
}

/// A **filtered inner comprehension over the outer row**, which the filter narrows.
///
/// The inner source is the outer binder, so the filter's refinement reads it, and
/// `lambda_elim` moves it onto the pair the curried morphism takes. The narrowing then lives
/// only in the curry's type. A bare element (`v for v in r`) reduces that curry to `map(id)`,
/// and an element function (`v * 2`) to `map(𝑔)`, the control that kept its filter all
/// along. Unfiltered, these answer 10, 20 and 10.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::bare_element("sum([sum([v for v in r if v > 1]) for r in [[1, 2], [3, 4]]])", 9)]
#[case::element_function(
    "sum([sum([v * 2 for v in r if v > 1]) for r in [[1, 2], [3, 4]]])",
    18
)]
#[case::over_a_group(
    indoc! {r"
        g = groupby([1, 2, 3, 4], \v -> v // 2)
        sum([sum([x for x in grp if x > 1]) for grp in g])
    "},
    9
)]
// The collection is a projection of the row, which the filter reads too.
#[case::over_a_projection_of_the_row(
    "sum([sum([v for v in r.xs if v > 1]) for r in [(xs=[1, 2]), (xs=[3, 4])]])",
    9
)]
fn a_filtered_inner_comprehension_over_the_outer_row_keeps_its_filter(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// A filtered inner comprehension over a **projection of the outer row** keeps its filter. The
/// filter reads the row only through the projection, so the chain the curry reduces to,
/// `.xs ≫ map(id)`, states the narrowing on `map` over the row carried through `.xs`, and
/// planning materializes it as a per-group filter. Inside a `with begin():` block a mutable
/// variable arrives as a projection of the transaction's snapshot tuple, so a filtered
/// comprehension over a map-valued one is the same shape (`mut_var_in_block`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::bare_element(
    "sum([sum([v for v in r.xs if v > 1]) for r in [(xs=[1, 2]), (xs=[3, 4])]])",
    9
)]
#[case::element_function(
    "sum([sum([v * 2 for v in r.xs if v > 1]) for r in [(xs=[1, 2]), (xs=[3, 4])]])",
    18
)]
#[case::max(
    "sum([max([v for v in r.xs if v > 1]) for r in [(xs=[1, 2]), (xs=[3, 4])]])",
    6
)]
#[case::mut_var_in_block(indoc! {r"
    m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
    n: Cell(Int) := 0
    for r in [1, 2]:
        with begin():
            n := sum([v for v in m if v > 0])
    await_final(n)
"}, 10)]
fn a_filtered_inner_comprehension_over_a_projected_row_keeps_its_filter(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// A filter reading the outer row other than through the projection it narrows, `r.lim`
/// beside `r.xs`: the narrowing has no spelling over the projected values alone, so the curried
/// inner comprehension stays curried, and its filter is kept.
#[rstest]
#[case::summed(
    "sum([sum([v for v in r.xs if v > r.lim]) for r in [(xs=[1, 2], lim=1), (xs=[3, 4], lim=3)]])",
    6
)]
#[case::a_limit_per_row(
    "sum([sum([v for v in r.xs if v > r.lim]) for r in [(xs=[1, 2], lim=0), (xs=[3, 4], lim=4)]])",
    3
)]
#[timeout(Duration::from_secs(10))]
fn a_filter_reading_the_row_beside_its_projection_keeps_its_filter(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// The same per row, with no outer aggregate.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_filter_reading_the_row_beside_its_projection_keeps_its_filter_per_row() {
    check_tile(
        "[sum([v for v in r.xs if v > r.lim]) for r in [(xs=[1, 2], lim=1), (xs=[3, 4], lim=3)]]",
        make_int_list(&[2, 4]),
    );
}

/// The same with **no outer aggregate**, so the narrowed collection per row is the answer's
/// row: `[1, 2]` keeps `2`, and `[3, 4]` keeps both.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_filtered_inner_comprehension_per_row_without_an_outer_aggregate() {
    check_tile(
        "[sum([v for v in r if v > 1]) for r in [[1, 2], [3, 4]]]",
        make_int_list(&[2, 7]),
    );
}

/// A **let-bound filtered comprehension, filtered again.** Recorded above as a shape that
/// panicked with `no entry found for key`; it compiles now, and the pair with
/// `test_filtered_comprehension_over_a_filtered_literal` below keeps both placements of the
/// inner comprehension covered.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_refiltered_let_bound_comprehension() {
    check_scalar(
        indoc! {r"
            x = [z for z in [1, 2, 3] if z > 1]
            sum([y for y in x if y < 3])"},
        Value::int(2),
    );
}

/// The inlined counterpart of the let-bound case above — filtering a filtered comprehension
/// works when the inner one sits directly in the generator. Pins that the binding, not the
/// nesting, is what the case above trips over.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_filtered_comprehension_over_a_filtered_literal() {
    check_scalar(
        "sum([y for y in [z for z in [1, 2, 3] if z > 1] if y < 3])",
        Value::int(2),
    );
}

/// A transactional collection read **as a collection**, once per transaction.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_transaction("[1]", 3)]
#[case::three_transactions("[1, 2, 3]", 9)]
fn a_value_binder_reads_a_transactional_map(#[case] rows: &str, #[case] total: i64) {
    check_scalar(
        &format!(
            indoc! {r#"
                m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
                n: Cell(Int) := 0
                for r in {}:
                    with begin():
                        n := n + sum([v for v in m])
                await_final(n)
            "#},
            rows
        ),
        Value::int(total),
    );
}

/// A transactional map read back after a keyed write in the same transaction: the comprehension's
/// source is the `insert` result rather than a store read (`src/ccl/design/optimization.md`,
/// "A generator over a sum composes with its source"). Each transaction writes `b := 10` and
/// then sums `{a: 1, b: 10}`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::identity("v", 22)]
#[case::element_function("v * 2", 44)]
fn a_transactional_map_reads_back_after_a_keyed_write(#[case] element: &str, #[case] total: i64) {
    check_scalar(
        &format!(
            indoc! {r#"
                m: Cell(Map(String, Int)) := box(map([("a", 1)]))
                n: Cell(Int) := 0
                for r in [1, 2]:
                    with begin():
                        m["b"] := 10
                        n := n + sum([{} for v in m])
                await_final(n)
            "#},
            element
        ),
        Value::int(total),
    );
}

/// A comprehension over a transactional collection read whose element function also reads
/// the loop binder: each transaction's collection is composed with a function of that
/// transaction's row (`src/ccl/design/optimization.md`, "A generator over a sum composes with
/// its source").
#[rstest]
#[timeout(Duration::from_secs(10))]
// `{a: 1}` summed as `1 + r` for `r` in 1, 2.
#[case::store_read(
    indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1)]))
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                n := n + sum([v + r for v in m])
        await_final(n)
    "#},
    5
)]
// `{a: 1, b: 10}` after the write, summed as `(1 + r) + (10 + r)`.
#[case::after_a_keyed_write(
    indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1)]))
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                m["b"] := 10
                n := n + sum([v + r for v in m])
        await_final(n)
    "#},
    28
)]
// A map that differs per transaction: each writes `m[r] := 10 * r`, so the first sums
// `{0: 1, 1: 10}` as `(1 + 1) + (10 + 1)` = 13 and the second `{0: 1, 1: 10, 2: 20}` as
// `(1 + 2) + (10 + 2) + (20 + 2)` = 37. Pairing every row with one row's collection gives
// another total.
#[case::a_map_each_transaction_changes(
    indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 1)]))
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                m[r] := 10 * r
                n := n + sum([v + r for v in m])
        await_final(n)
    "#},
    50
)]
// `{x: 1, y: 2}` summed as `(1 + r) + (2 + r)` for `r` in 1, 2, 3.
#[case::record_field(
    indoc! {r#"
        s: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1), ("y", 2)])))
        n: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                n := n + sum([v + r for v in s.b])
        await_final(n)
    "#},
    21
)]
fn a_comprehension_over_a_transactional_map_reads_its_enclosing_scope(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// A collection-valued field of a transactional record, iterated inside a transaction.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_value_binder_reads_a_collection_field_of_a_transactional_record() {
    check_scalar(
        indoc! {r#"
            s: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1), ("y", 2)])))
            n: Cell(Int) := 0
            for r in [1, 2, 3]:
                with begin():
                    n := n + sum([v for v in s.b])
            await_final(n)
        "#},
        Value::int(9),
    );
}

/// A nested collection literal is a **level per nesting**, so a chain of aggregates collapses
/// one level each to reach the integers.
///
/// The literal builds the table it denotes rather than a column of materialized maps, so
/// nothing opens a level on the way in — the levels are there from the start.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::depth_two("sum([sum([v for v in xs]) for xs in [[1, 2], [3, 4]]])", 10)]
#[case::depth_three(
    "sum([sum([sum([v for v in ys]) for ys in xs]) for xs in [[[1, 2], [3, 4]]]])",
    10
)]
#[case::depth_four(
    "sum([sum([sum([sum([v for v in zs]) for zs in ys]) for ys in xs]) \
     for xs in [[[[1, 2], [3, 4]]]]])",
    10
)]
fn a_nested_collection_literal_is_a_level_per_nesting(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A row whose elements a filter all drops maps to `[]` under an aggregate per element: `[1, 2]`
/// sums to 3, which `sum(xs) > 10` drops. The aggregate keeps a key with nothing beneath it
/// (`src/interpreter/design-operators.md`, "Aggregation and extraction").
#[test]
fn an_aggregate_per_element_keeps_a_row_its_filter_empties() {
    check_sink(
        indoc! {r"
            out = test_sink()
            out << [[sum(xs) for xs in r if sum(xs) > 10] for r in [[[1, 2]], [[5, 6]]]]
        "},
        "[(): [[], [11]]]",
    );
}

/// `Sole` and `Drain` fold a collection whole, so the adapter leaves one materialized.
///
/// `map()` collapses each key's group with `Sole`, and a value that is itself a collection
/// is the element that fold yields — opening it would hand `Sole` the keys instead.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::map_of_collections(
    indoc! {r#"
        mm = map([("a", [1, 2]), ("b", [3, 4])])
        sum([sum([v for v in vs]) for vs in mm])
    "#},
    10
)]
fn a_whole_collection_fold_keeps_its_element_materialized(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// A filtered comprehension's source rides the cast-target refinement as well
/// as the term, and the two copies are compared structurally. A `Let` outside
/// the comprehension is read freely by the predicate copy, so `inline`'s
/// list-element move has to reach both: rewriting the term alone leaves
/// `[1, 3, 5]` under a type still describing `[1, a, 5]`, which op-conversion
/// rejects as a non-constant element.
#[test]
fn a_let_outside_a_filtered_comprehension_moves_into_both_copies_of_its_source() {
    check_scalar(
        indoc! {r#"
            a = 3
            sum([x for x in [1, a, 5] if x > 2])
        "#},
        Value::int(8),
    )
}
/// A **correlated** inner comprehension — its body reads the outer binder, so each outer row
/// gets its own inner pass. `lambda_elim` writes that as `curry(𝑔)` over the outer collection,
/// where `𝑔` takes the pair of the outer value and the inner element, and op-conversion pairs
/// them (`src/interpreter/design-operators.md`, "A correlated inner comprehension").
///
/// The **uncorrelated** case is beside it because it compiles by a different route and always
/// did: a body closing over nothing outer leaves a `const`, computed once and broadcast.
///
/// One case reaches op-conversion with its `curry` intact, which is the second of the two
/// routes a correlated site has and the only coverage of it:
/// `body_ignores_the_inner_element`. Deleting either route drops a program the other does
/// not serve.
#[rstest]
#[timeout(Duration::from_secs(10))]
// 1*(1+2+3) + 2*(1+2+3).
#[case::correlated("sum([sum([v * r for v in [1, 2, 3]]) for r in [1, 2]])", 18)]
// A **collection** source, whose domain no extent describes: 1*(1+2) + 2*(1+2).
#[case::collection_source(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        sum([sum([v * r for v in c]) for r in [1, 2]])
    "#},
    9
)]
// A correlated **filter** beside a correlated body, the filter riding the pair it filters
// (`src/ccl/planning/correlated.rs`): 1*(2+3) + 2*3.
#[case::correlated_filter("sum([sum([v * r for v in [1, 2, 3] if v > r]) for r in [1, 2]])", 11)]
// The same filter on a comprehension that a second generator flattens, rather than summed
// per row: (2 + 3) + 3.
#[case::correlated_filter_flattened(
    "sum([q for r in [1, 2] for q in [v for v in [1, 2, 3] if v > r]])",
    8
)]
// A filter reading only the element, beside a body that reads the outer binder. It rides
// the pair like a correlated one, since neither inner-source builder narrows the inner
// domain itself, and stays on the component too, which states what the element is.
// 1*(2+3) + 2*(2+3).
#[case::uncorrelated_filter("sum([sum([v * r for v in [1, 2, 3] if v > 1]) for r in [1, 2]])", 15)]
// The same over a **collection** source: the source is matched at the component's
// membership, not at the filter the component also carries. 1*2 + 2*2.
#[case::uncorrelated_filter_over_a_collection(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        sum([sum([v * r for v in c if v > 1]) for r in [1, 2]])
    "#},
    6
)]
// Both together. The element-only bound is the one that bites at `r = 1`, so dropping
// either filter changes the answer — unlike `v > 1` beside `v > r`, where `v > r` implies
// it at every `r` and the case would pass with the first filter gone. 1*3 + 2*3.
#[case::both_filters(
    "sum([sum([v * r for v in [1, 2, 3] if v > 2 if v > r]) for r in [1, 2]])",
    9
)]
// (1+2+3) twice, the inner sum shared.
#[case::uncorrelated("sum([sum([v for v in [1, 2, 3]]) for r in [1, 2]])", 12)]
// The outer binder outside the inner comprehension: 1*6 + 2*6, by the same broadcast.
#[case::outer_binder_outside("sum([r * sum([v for v in [1, 2, 3]]) for r in [1, 2]])", 18)]
// A body that reads the outer binder and **never applies the inner source**, so `𝑔` is a
// projection with no source in it for planning to name. It compiles by the second route —
// op-conversion reading the domain off the type — which nothing else here covers: 3*(1+2).
#[case::body_ignores_the_inner_element("sum([sum([r for v in [1, 2, 3]]) for r in [1, 2]])", 9)]
// The same route with a filter, element-only and correlated: the inner domain is read off
// the type and the filter rides the pair. 2 * (1 + 2), then 2 * 1 + 1 * 2.
#[case::body_ignores_the_inner_element_filtered(
    "sum([sum([r for v in [1, 2, 3] if v > 1]) for r in [1, 2]])",
    6
)]
#[case::body_ignores_the_inner_element_correlated_filter(
    "sum([sum([r for v in [1, 2, 3] if v > r]) for r in [1, 2]])",
    4
)]
fn a_correlated_inner_comprehension_runs_per_outer_row(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A correlated inner comprehension with **no aggregate over it**: the pairing is the whole
/// compilation, and the curried tile is the answer.
///
/// Every other case here sums, which hides that `MapAggregate` is a consumer rather than a
/// requirement — `Product` emits a collection per row, and a comprehension that yields one
/// keeps it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_inner_comprehension_without_an_aggregate() {
    // `r` ranges over [1, 2] and `v` over [1, 2], so row `r` holds [r, 2r].
    check_tile(
        "[[v * r for v in [1, 2]] for r in [1, 2]]",
        Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 2, 4]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A comprehension over several generators is keyed by the flat tuple of their positions, one
/// component per generator, at any number of them and over boxed sources alike.
#[rstest]
#[case::four_generators(indoc! {r#"
    out = test_sink()
    out << [a + b + c + d for a in [1, 2] for b in [10] for c in [100, 200] for d in [1000]]
"#}, "[(): [(_0: 0, _1: 0, _2: 0, _3: 0): 1111, (_0: 0, _1: 0, _2: 1, _3: 0): 1211, \
       (_0: 1, _1: 0, _2: 0, _3: 0): 1112, (_0: 1, _1: 0, _2: 1, _3: 0): 1212]]")]
#[case::filtered_between_generators(indoc! {r#"
    out = test_sink()
    out << [(x, y, z) for x in [1, 2, 3] for y in [1, 2, 3] if x < y for z in [1, 2, 3] if y < z]
"#}, "[(): [(_0: 0, _1: 1, _2: 2): (_0: 1, _1: 2, _2: 3)]]")]
#[case::over_boxed_sources(indoc! {r#"
    c: Bool = True
    out = test_sink()
    out << [x + y + z for x in (box([1]) if c else box([1, 2])) for y in [10, 20] for z in (box([100]) if c else box([100, 200]))]
"#}, "[(): [(_0: 0, _1: 0, _2: 0): 111, (_0: 0, _1: 1, _2: 0): 121]]")]
fn several_generators_key_by_the_tuple_of_positions(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// A tuple annotation over a comprehension keyed by a dependent tuple panics in inference: the
/// lower bound recorded for the inner generator's keys reads the outer key's binder
/// (`__uncurry_k0`) outside the scope binding it. Without the annotation both run
/// (`an_inner_generator_over_the_outer_element_keys_by_a_dependent_tuple`). Pinned until
/// inference keeps the binder in scope; the sums are then `expected`.
#[rstest]
#[case::over_boxed_rows("[x for xs in [box([1, 2]), box([3])] for x in xs]", 6)]
#[case::over_groups(r"[x for g in groupby([1, 2, 3, 4], \e -> e // 2) for x in g]", 10)]
#[should_panic(expected = "the bound left its binder's scope without a mediating discharge")]
fn a_tuple_annotation_over_a_dependent_tuple_keyed_comprehension(
    #[case] comprehension: &str,
    #[case] expected: i64,
) {
    check_sink(
        &format!("ys: {{_, _}} |=> Int = {comprehension}\nout = test_sink()\nout << sum(ys)\n"),
        &format!("[(): {expected}]"),
    );
}

/// A comprehension whose inner generator ranges over the outer element is keyed by a dependent
/// tuple: each outer key has its own inner keys, the positions of the row it selects.
#[rstest]
#[case::over_boxed_rows(indoc! {r#"
    out = test_sink()
    out << [x for xs in [box([1, 2]), box([3])] for x in xs]
"#}, "[(): [(_0: 0, _1: 0): 1, (_0: 0, _1: 1): 2, (_0: 1, _1: 0): 3]]")]
#[case::over_groups(indoc! {r#"
    out = test_sink()
    out << [x for g in groupby([1, 2, 3, 4], \e -> e // 2) for x in g]
"#}, "[(): [(_0: 0, _1: 0): 1, (_0: 1, _1: 1): 2, (_0: 1, _1: 2): 3, (_0: 2, _1: 3): 4]]")]
#[case::summed(indoc! {r#"
    out = test_sink()
    out << sum([x for xs in [box([1, 2]), box([3])] for x in xs])
"#}, "[(): 6]")]
#[case::in_a_definition(indoc! {r#"
    def f(xss):
        [x for xs in xss for x in xs]
    out = test_sink()
    out << sum(f([box([1, 2]), box([3])]))
"#}, "[(): 6]")]
#[case::filtered(indoc! {r#"
    out = test_sink()
    out << [x for xs in [box([1, 2, 3]), box([4, 5])] for x in xs if x > 2]
"#}, "[(): [(_0: 0, _1: 2): 3, (_0: 1, _1: 0): 4, (_0: 1, _1: 1): 5]]")]
#[case::over_a_field_of_the_row(indoc! {r#"
    rows = [(id=1, tags=box([10, 20])), (id=2, tags=box([30]))]
    out = test_sink()
    out << [t for r in rows for t in r.tags]
"#}, "[(): [(_0: 0, _1: 0): 10, (_0: 0, _1: 1): 20, (_0: 1, _1: 0): 30]]")]
#[case::over_a_field_of_the_row_filtered(indoc! {r#"
    rows = [(id=1, tags=box([10, 20])), (id=2, tags=box([30]))]
    out = test_sink()
    out << [r.id + t for r in rows for t in r.tags if t > 10]
"#}, "[(): [(_0: 0, _1: 1): 21, (_0: 1, _1: 0): 32]]")]
#[case::three_levels(indoc! {r#"
    out = test_sink()
    out << [x for xss in [box([box([1, 2]), box([3])]), box([box([4])])] for xs in xss for x in xs]
"#}, "[(): [(_0: 0, _1: 0, _2: 0): 1, (_0: 0, _1: 0, _2: 1): 2, (_0: 0, _1: 1, _2: 0): 3, \
       (_0: 1, _1: 0, _2: 0): 4]]")]
#[case::values_over_the_inner_keys(indoc! {r#"
    out = test_sink()
    out << [[x for x in xs] for xss in [box([box([1, 2]), box([3])]), box([box([4])])] for xs in xss]
"#}, "[(): [(_0: 0, _1: 0): [1, 2], (_0: 0, _1: 1): [3], (_0: 1, _1: 0): [4]]]")]
#[case::beside_an_independent_generator(indoc! {r#"
    out = test_sink()
    out << [x * 10 + i for xs in [box([1, 2]), box([3])] for x in xs for i in [0, 1] if x > i]
"#}, "[(): [(_0: 0, _1: 0, _2: 0): 10, (_0: 0, _1: 1, _2: 0): 20, (_0: 0, _1: 1, _2: 1): 21, \
       (_0: 1, _1: 0, _2: 0): 30, (_0: 1, _1: 0, _2: 1): 31]]")]
#[case::inside_a_comprehension_over_its_rows(indoc! {r#"
    out = test_sink()
    out << [[x for xs in xss for x in xs] for xss in [box([box([1, 2]), box([3])]), box([box([4])])]]
"#}, "[(): [[(_0: 0, _1: 0): 1, (_0: 0, _1: 1): 2, (_0: 1, _1: 0): 3], [(_0: 0, _1: 0): 4]]]")]
#[case::summed_inside_a_comprehension_over_its_rows(indoc! {r#"
    out = test_sink()
    out << [sum([x for xs in xss for x in xs]) for xss in [box([box([1, 2]), box([3])]), box([box([4])])]]
"#}, "[(): [6, 4]]")]
#[case::in_a_definition_applied_per_row(indoc! {r#"
    def f(xss):
        [x for xs in xss for x in xs]
    out = test_sink()
    out << [f(xss) for xss in [box([box([1, 2]), box([3])]), box([box([4])])]]
"#}, "[(): [[(_0: 0, _1: 0): 1, (_0: 0, _1: 1): 2, (_0: 1, _1: 0): 3], [(_0: 0, _1: 0): 4]]]")]
#[case::inside_a_filtered_comprehension_over_its_rows(indoc! {r#"
    out = test_sink()
    out << [[x for xs in xss for x in xs] for xss in [box([box([1, 2]), box([3])]), box([box([4])])] if sum([1 for xs in xss]) > 1]
"#}, "[(): [[(_0: 0, _1: 0): 1, (_0: 0, _1: 1): 2, (_0: 1, _1: 0): 3]]]")]
fn an_inner_generator_over_the_outer_element_keys_by_a_dependent_tuple(
    #[case] source: &str,
    #[case] expected: &str,
) {
    check_sink(source, expected);
}

/// Comprehensions over boxed rows nested with a generator over a plain list. A one-element list
/// types its element as that element alone (`Int@10`), which the comprehension over it takes as
/// its binder's type rather than as a filter.
#[rstest]
#[case::under_an_independent_generator(indoc! {r#"
    out = test_sink()
    out << sum([sum([sum([x * 10 + i for x in xs]) for xs in [box([1, 2]), box([3])]]) for i in [0, 1]])
"#}, "[(): 123]")]
#[case::around_a_one_element_list(indoc! {r#"
    out = test_sink()
    out << sum([sum([sum([n + x for x in xs]) for n in [10]]) for xs in [box([1, 2]), box([3])]])
"#}, "[(): 36]")]
#[case::around_a_one_element_list_kept(indoc! {r#"
    out = test_sink()
    out << [[[(n, x) for x in xs] for n in [10]] for xs in [box([1, 2]), box([3])]]
"#}, "[(): [[[(_0: 10, _1: 1), (_0: 10, _1: 2)]], [[(_0: 10, _1: 3)]]]]")]
fn comprehensions_over_boxed_rows_beside_a_list_generator(
    #[case] source: &str,
    #[case] expected: &str,
) {
    check_sink(source, expected);
}

/// Dependent comprehensions reading a row of boxed collections at its key, where the value read
/// is itself a collection.
#[rstest]
#[timeout(Duration::from_secs(10))]
// 2 + 3 + 4.
#[case::three_levels_filtered(
    "sum([x for xss in [box([box([1, 2]), box([3])]), box([box([4])])] for xs in xss for x in xs if x > 1])",
    9
)]
// (1 + 2 + 3 + 4) * 2 + 4.
#[case::three_levels_after_an_independent_generator(
    "sum([x + i for i in [0, 1] for xss in [box([box([1, 2]), box([3])]), box([box([4])])] for xs in xss for x in xs])",
    24
)]
// 1 + 2 + 3 + 4 + 5.
#[case::four_levels(
    "sum([x for xsss in [box([box([box([1, 2]), box([3])]), box([box([4])])]), box([box([box([5])])])] for xss in xsss for xs in xss for x in xs])",
    15
)]
fn a_dependent_comprehension_reads_a_row_of_collections(
    #[case] program: &str,
    #[case] expected: i64,
) {
    check_scalar(program, Value::int(expected));
}

/// A comprehension keyed by a dependent tuple and one keyed by a plain tuple are collections
/// over different domains, so a conditional choosing between them is refused, whatever the
/// condition.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::over_a_declared_condition("c: Bool = True")]
#[case::over_an_inferred_condition("c = True")]
fn a_dependent_and_a_product_comprehension_do_not_join(#[case] condition: &str) {
    check_compile_error(
        &indoc::formatdoc! {r#"
            {condition}
            a = [x for xs in [box([1, 2]), box([3])] for x in xs]
            b = [x + y for x in [1, 2] for y in [3]]
            d = a if c else b
            sum(d)
        "#},
        "The values that meet here have no common type",
    );
}

/// A mismatch between dependent tuples names their components as a program writes them: a
/// component a later one reads is written `(k: T)`, its name never a binder the compiler
/// minted, and the differing widths get the tuple-width hint.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_mismatch_between_dependent_tuples_names_no_minted_binder() {
    let message = compile_panic(indoc! {r#"
        c: Bool = True
        a = [x for xs in [box([1, 2]), box([3])] for x in xs]
        b = [x for xss in [box([box([1, 2]), box([3])]), box([box([4])])] for xs in xss for x in xs]
        d = a if c else b
        sum(d)
    "#});
    assert!(!message.contains("__uncurry"), "{message}");
    assert!(
        message.contains(
            "expected {(k: {Int where _ >= 0 and _ < 2}), {Int where _ in keys([box([1, 2]), box([3])][k]!)}}"
        ),
        "{message}"
    );
    assert!(
        message.contains(
            "found {(k: {Int where _ >= 0 and _ < 2}), (k1: {Int where _ in keys([box([box([1, 2]), \
             box([3])]), box([box([4])])][k]!)}), {Int where _ in keys("
        ),
        "{message}"
    );
    assert!(
        message.contains("hint: a tuple's width is part of its type"),
        "{message}"
    );
}

/// The same flattening inside two comprehensions over its rows does not compile yet: each
/// `xsss` holds one row, so its sum is erased to the collection over `0..1`, and `unbox` would
/// narrow the keys a row of collections read at its key tiles as, every list index `0..`, to
/// that bound. It must
/// answer `[[[(_0: 0, _1: 0): 1, (_0: 0, _1: 1): 2, (_0: 1, _1: 0): 3]], [[(_0: 0, _1: 0): 4]]]`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn the_flattening_inside_two_comprehensions_over_its_rows_is_refused() {
    check_compile_error(
        "[[[x for xs in xss for x in xs] for xss in xsss] for xsss in [box([box([box([1, 2]), box([3])])]), box([box([box([4])])])]]",
        "`unbox` narrowing keys tiled as 0.. to its witness's bound 0..1 is not supported yet",
    );
}

/// **Three generators under an outer comprehension** flatten each row's nest beneath the row:
/// `uncurry(3)` composed over the rows pairs and splices at that level
/// (`src/ccl/design/optimization.md`, "`uncurry` of an eliminated nest"). The outer rows' values
/// are the per-row sums.
#[rstest]
#[case::reading_the_row_in_the_element(
    "[sum([x + y + z + r for x in [1, 2] for y in [10, 20] for z in [100, 200]]) for r in [1000, 2000]]",
    "[9332, 17332]"
)]
#[case::over_the_row(
    "[sum([x + y + z for x in r for y in [10, 20] for z in [100, 200]]) for r in [[1, 2], [3, 4]]]",
    "[1332, 1348]"
)]
#[case::over_boxed_rows(
    "[sum([x + y + z for x in xs for y in [10, 20] for z in [100, 200]]) for xs in box([box([1, 2]), box([3])])]",
    "[1332, 672]"
)]
fn three_generators_under_an_outer_comprehension_flatten_per_row(
    #[case] program: &str,
    #[case] expected: &str,
) {
    check_sink(
        &indoc::formatdoc!(
            r#"
            out = test_sink()
            out << {program}
            "#
        ),
        &format!("[(): {expected}]"),
    );
}

/// Rows filtered by the outer binder of a comprehension, with no aggregate over them: each
/// row keeps its own keys.
#[rstest]
#[case::filtered_by_the_outer_binder(indoc! {r#"
    out = test_sink()
    out << [[v for v in [1, 2, 3] if v > r] for r in [1, 2]]
"#}, "[(): [[1: 2, 2: 3], [2: 3]]]")]
#[case::reading_it_in_the_element(indoc! {r#"
    out = test_sink()
    out << [[v * r for v in [1, 2, 3] if v > r] for r in [1, 2]]
"#}, "[(): [[1: 2, 2: 3], [2: 6]]]")]
#[case::filtered_by_a_computation_on_it(indoc! {r#"
    out = test_sink()
    out << [[v for v in [1, 2, 3] if v > r + 1] for r in [1, 2]]
"#}, "[(): [[2: 3], []]]")]
fn correlated_rows_without_an_aggregate(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// The same over a **collection** source, whose keys are the inner domain.
///
/// Read as a set of `(row, key, value)` triples: a map carries its entries in its own order,
/// and what the pairing decides is the grouping rather than the order within a group.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_comprehension_without_an_aggregate_over_a_collection() {
    let tile = run_pipeline(indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        [[v * r for v in c] for r in [1, 2]]
    "#});
    let levels = tile.key_levels();
    let [(_, outer), (_, inner)] = levels.as_slice() else {
        panic!("one level per comprehension, so two here; got {levels:?}")
    };
    let values @ Tile::Scalar(_) = tile.deepest_values() else {
        panic!(
            "the values are one per innermost entry, got {:?}",
            tile.deepest_values()
        )
    };
    let Tile::DataFunction {
        codomain: groups, ..
    } = &tile
    else {
        panic!("a comprehension yielding a collection per row tiles as a collection")
    };
    // A row is named by its key: the rows, like a group's entries, come in no particular order.
    let mut got: Vec<(Value, Value, Value)> = Vec::new();
    for g in 0..outer.len() {
        let (start, end) = groups.row_run(g);
        for j in start..end {
            got.push((outer.index_at(g), inner.index_at(j), values.index_at(j)));
        }
    }
    got.sort_by_key(|(row, k, _)| (format!("{row:?}"), format!("{k:?}")));
    assert_eq!(
        got,
        vec![
            (Value::index(0), Value::String("a".into()), Value::int(1)),
            (Value::index(0), Value::String("b".into()), Value::int(2)),
            (Value::index(1), Value::String("a".into()), Value::int(2)),
            (Value::index(1), Value::String("b".into()), Value::int(4)),
        ]
    );
}

/// An outer comprehension that yields a collection while its inner one aggregates — the
/// aggregate is inside, so the answer is a stream rather than a scalar.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_inner_aggregate_under_a_collection_result() {
    // 1*(1+2) and 2*(1+2).
    check_tile(
        "[sum([v * r for v in [1, 2]]) for r in [1, 2]]",
        make_int_list(&[3, 6]),
    );
}

/// A comprehension whose element never reads the generator's value counts the keys its
/// source has. The source is reachable only through its domain's membership refinement, and
/// planning enumerates that domain as the membership collection's image.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::over_a_map(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        sum([1 for v in c])
    "#},
    2
)]
// Two entries, under rows 1 and 2.
#[case::correlated(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        sum([sum([1 for v in c]) * r for r in [1, 2]])
    "#},
    6
)]
// A membership beside a filter: the keys are enumerated, then restricted by the filter.
#[case::filtered(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        sum([1 for v in c if v > 1])
    "#},
    1
)]
#[case::over_a_filtered_list(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        d = [v for v in c if v > 1]
        sum([1 for w in d])
    "#},
    1
)]
#[case::over_a_mapped_list(
    indoc! {r#"
        c = map([("a", 1), ("b", 2)])
        d = [v + 1 for v in c]
        sum([1 for w in d])
    "#},
    2
)]
fn a_comprehension_ignoring_the_element_counts_the_present_keys(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// A product whose component ranges over a collection's keys enumerates that component's
/// present keys, not its key type. `c` holds 1 and 2 under "a" and "b", and `d` holds 1 and 3
/// under "x" and "y".
#[rstest]
#[timeout(Duration::from_secs(10))]
// 2 keys of `c` × 2 keys of `d`.
#[case::a_map_by_a_map("sum([1 for v in c for w in d])", 4)]
// 2 keys × 3 positions, in either order.
#[case::a_map_by_a_list("sum([1 for v in c for w in [1, 2, 3]])", 6)]
#[case::a_list_by_a_map("sum([1 for w in [1, 2, 3] for v in c])", 6)]
// (1 + 2) once per key of `d`.
#[case::reading_the_map_s_element("sum([v for v in c for w in d])", 6)]
// (1 + 2) × (1 + 2).
#[case::reading_both_elements("sum([v * w for v in c for w in [1, 2]])", 9)]
// The component's own filter keeps "b" alone, under each key of `d`: 2 × 2.
#[case::a_filtered_map_by_a_map("sum([v for v in c if v > 1 for w in d])", 4)]
// The groups of [1, 2, 3, 4] by `x // 2` are 0, 1 and 2: 3 groups × 2 keys of `d`.
#[case::a_group_by_by_a_map(r"sum([1 for g in groupby([1, 2, 3, 4], \x -> x // 2) for w in d])", 6)]
fn a_product_enumerates_a_keyed_component_s_present_keys(
    #[case] comprehension: &str,
    #[case] total: i64,
) {
    check_scalar(
        &format!(
            indoc! {r#"
                c = map([("a", 1), ("b", 2)])
                d = map([("x", 1), ("y", 3)])
                {}
            "#},
            comprehension
        ),
        Value::int(total),
    );
}

/// A filtered comprehension, a loop and a group-by's groups are each over exactly the domain of
/// the collection they walk. The keys of `c` carry both the parameters' `_ > 0` and their
/// membership in `c`, and each walk keeps them: the feed a loop writes is keyed by the loop's
/// positions, and a group-by's key domain is a loop over `c`. The filter keeps the entry 2 alone.
#[rstest]
#[case::filtered_comprehension("    sum([v for v in c if v > 1])", 2)]
#[case::loop_into_a_feed("    out: Feed(_)\n    for v in c:\n        out << v\n    sum(out)", 3)]
#[case::group_by(r"    sum([sum(g) for g in groupby(c, \v -> v > 1)])", 3)]
fn a_walk_over_refined_keys_keeps_their_refinement(#[case] walk: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {"
            def total(a: {{Int where _ > 0}}, b: {{Int where _ > 0}}) => Int:
                c = map([(a, 1), (b, 2)])
            {walk}
            total(1, 2)
        "},
        Value::int(expected),
    );
}

/// A product component over refined keys keeps both their refinement and their membership.
/// The keys of `c` carry the parameters' `_ > 0` and their membership in `c`, and `c`'s 1 and 2
/// are summed once per key of `d`.
#[test]
fn a_product_over_refined_keys_keeps_their_refinement() {
    check_scalar(
        indoc! {r#"
            d = map([("x", 1), ("y", 3)])
            def total(a: {Int where _ > 0}, b: {Int where _ > 0}) => Int:
                c = map([(a, 1), (b, 2)])
                sum([v for v in c for w in d])
            total(1, 2)
        "#},
        Value::int(6),
    );
}

/// A filtered collection standing as one component of a product keeps its filter there.
/// `xs` keeps 2 and 3 of [1, 2, 3], at positions 1 and 2.
#[rstest]
#[timeout(Duration::from_secs(10))]
// 2 kept × 2, in either order.
#[case::counting("sum([1 for w in xs for u in [1, 2]])", 4)]
#[case::counting_with_the_filtered_component_second("sum([1 for u in [1, 2] for w in xs])", 4)]
// (1 + 2) × 2 kept.
#[case::reading_the_other_component("sum([u for w in xs for u in [1, 2]])", 6)]
// (2 + 3) × 2.
#[case::reading_the_filtered_component("sum([w for w in xs for u in [1, 2]])", 10)]
// (2 + 3) × (1 + 2) × (2 + 3), over three components.
#[case::filtered_twice_in_three_components(
    "sum([w * u * z for w in xs for u in [1, 2] for z in xs])",
    75
)]
fn a_product_keeps_a_filtered_component_s_filter(#[case] comprehension: &str, #[case] total: i64) {
    check_scalar(
        &format!(
            indoc! {r#"
                xs = [x for x in [1, 2, 3] if x > 1]
                {}
            "#},
            comprehension
        ),
        Value::int(total),
    );
}

/// A filtered conditional collection standing as one component of a product: the component is
/// the projection of the sum `b`, so its keys are the ones the chosen arm holds, restricted by
/// the component's filter. `q` is `3 > bound`: with bound 2, `b` is [1, 2, 3] and `xs` keeps
/// [2, 3]; with bound 3, `b` is [1, 2] and `xs` keeps [2].
#[rstest]
#[timeout(Duration::from_secs(10))]
// 2 kept × 2.
#[case::counting_the_first_arm(2, "1", 4)]
// (2 + 3) × 2.
#[case::reading_the_first_arm(2, "w", 10)]
// 1 kept × 2.
#[case::counting_the_second_arm(3, "1", 2)]
// 2 × 2.
#[case::reading_the_second_arm(3, "w", 4)]
fn a_product_keeps_a_filtered_projection_s_filter(
    #[case] bound: i64,
    #[case] element: &str,
    #[case] total: i64,
) {
    check_scalar(
        &format!(
            indoc! {r#"
                q = sum([1, 2]) > {}
                b = box([1, 2, 3]) if q else box([1, 2])
                xs = [v for v in b if v > 1]
                sum([{} for w in xs for u in [1, 2]])
            "#},
            bound, element
        ),
        Value::int(total),
    );
}

/// A join whose arm's type holds keys the arm does not, a keyed collection's membership or a
/// filtered component, is refused: a join leaf iterates its arm's whole extent rather than the
/// keys the arm holds, as an iteration site's source does.
#[rstest]
#[case::of_two_maps(indoc! {r#"
    c = map([("a", 1), ("b", 2)])
    d = map([("x", 1), ("y", 3)])
    sum([v * w for v in c for w in d if v == w])
"#})]
#[case::of_a_map_and_a_list(indoc! {r#"
    c = map([("a", 1), ("b", 2)])
    sum([v for v in c for u in [1, 2, 3] if v == u])
"#})]
#[case::of_a_filtered_list_and_a_list(indoc! {"
    xs = [x for x in [1, 2, 3] if x > 1]
    sum([w for w in xs for u in [1, 2, 3] if w == u])
"})]
fn a_join_over_an_arm_its_extent_overstates_is_not_planned_yet(#[case] code: &str) {
    check_compile_error(code, "is not planned yet");
}

/// A correlated inner comprehension **inside a transaction**, where the outer binder is the
/// transaction's own row. Nothing about it is transactional: the same pairing serves it as
/// serves a bare nested comprehension, which is why a list source works here before a
/// collection source does anywhere.
#[rstest]
#[timeout(Duration::from_secs(10))]
// 1*(1+2+3) + 2*(1+2+3).
#[case::list_source("sum([v * r for v in [1, 2, 3]])", 18)]
// Over a collection, whose domain comes from the data: 1*(1+2) + 2*(1+2).
#[case::collection_source("sum([v * r for v in c])", 9)]
fn a_correlated_comprehension_runs_inside_a_transaction(
    #[case] comprehension: &str,
    #[case] total: i64,
) {
    check_scalar(
        &format!(
            indoc! {r#"
                c = map([("a", 1), ("b", 2)])
                n: Cell(Int) := 0
                for r in [1, 2]:
                    with begin():
                        n := n + {}
                await_final(n)
            "#},
            comprehension
        ),
        Value::int(total),
    );
}

/// Correlated nesting at **depth three and four**. Each pairing appends one level and each
/// aggregate removes one, so a comprehension nested 𝑛 deep pairs 𝑛−1 times and folds 𝑛 times
/// (`src/interpreter/design-operators.md`, "A correlated inner comprehension").
#[rstest]
#[timeout(Duration::from_secs(10))]
// 1*(1+2+3) + 2*(1+2+3).
#[case::depth_2("sum([sum([v * r for v in [1, 2, 3]]) for r in [1, 2]])", 18)]
// (1+2)³, each level contributing its own factor.
#[case::depth_3(
    "sum([sum([sum([v * r * q for v in [1, 2]]) for r in [1, 2]]) for q in [1, 2]])",
    27
)]
// (1+2)⁴ — the depth is not bounded, so a fourth level needs no further change.
#[case::depth_4(
    "sum([sum([sum([sum([a * b * c * d for a in [1, 2]]) for b in [1, 2]]) for c in [1, 2]]) for d in [1, 2]])",
    81
)]
// A collection as the innermost source, whose domain comes from the data rather than
// from an extent, nests the same way.
#[case::depth_3_collection(
    indoc! {r#"
        m = map([("a", 1), ("b", 2)])
        sum([sum([sum([v * r * q for v in m]) for r in [1, 2]]) for q in [1, 2]])
    "#},
    27
)]
// An inner comprehension that reads nothing outer still broadcasts, one level down.
#[case::depth_3_partial(
    "sum([sum([sum([v for v in [1, 2]]) * r for r in [1, 2]]) for q in [1, 2]])",
    18
)]
// A correlated filter at depth three. The inner sum's domain is filtered per row, and its
// type says so by naming the binder of the pair the outer site merged `q` and `r` into.
// Each filter reads a different level: `q = 1` keeps 2 + 3 and `q = 2` keeps 3, so
// (1·5 + 2·3)·(1 + 2) = 33, and by symmetry the same over `r`.
#[case::depth_3_filter_on_the_outermost(
    "sum([sum([sum([v * r * q for v in [1, 2, 3] if v > q]) for r in [1, 2]]) for q in [1, 2]])",
    33
)]
#[case::depth_3_filter_on_the_middle(
    "sum([sum([sum([v * r * q for v in [1, 2, 3] if v > r]) for r in [1, 2]]) for q in [1, 2]])",
    33
)]
// Both levels at once, which only `q = r = 1` passes at 3.
#[case::depth_3_filter_on_both(
    "sum([sum([sum([v * r * q for v in [1, 2, 3] if v > r + q]) for r in [1, 2]]) for q in [1, 2]])",
    3
)]
// Two pairings above the filtered one: (1·5 + 2·3)·3·3.
#[case::depth_4_filter(
    "sum([sum([sum([sum([v * s * r * q for v in [1, 2, 3] if v > q]) for s in [1, 2]]) \
     for r in [1, 2]]) for q in [1, 2]])",
    99
)]
// A chain of filters, each reading the level just outside it, with every level's element in
// the sum: over `[1, 2, 3, 4]` each increasing chain contributes its elements.
#[case::depth_4_chained_filters(
    "sum([a + sum([b + sum([c + sum([d for d in [1, 2, 3, 4] if d > c]) for c in [1, 2, 3, 4] if c > b]) \
     for b in [1, 2, 3, 4] if b > a]) for a in [1, 2, 3, 4]])",
    49
)]
// A body that never applies the inner source, so the domain is read off the type, and the
// filter on it rides the pair one level down: `r` counts 2 elements at `q = 1` and 1 at
// `q = 2`, so (1 + 2)·3.
#[case::depth_3_filter_body_ignores_the_inner_element(
    "sum([sum([sum([r for v in [1, 2, 3] if v > q]) for q in [1, 2]]) for r in [1, 2]])",
    9
)]
fn a_correlated_comprehension_nests_to_any_depth(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A correlated comprehension whose **outer row is itself a collection**, a `groupby` group.
/// `Product` pairs at the level op-conversion gives it, so the pairing lands beneath the
/// group rather than beneath the group's own elements. The groups are `[1]`, `[2, 3]` and
/// `[4]`, so it answers `3 × (1 + 5 + 4)` = 30.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_comprehension_over_collection_valued_rows() {
    check_scalar(
        indoc! {r"
            g = groupby([1, 2, 3, 4], \v -> v // 2)
            sum([sum([x * sum(v) for x in [1, 2]]) for v in g])
        "},
        Value::int(30),
    );
}

/// Nesting **with no aggregate at any level**: three comprehensions leave three domain
/// levels, which is the tile shape rather than a fold of it.
///
/// The depth cases above all sum at every level, so each `Product` is consumed by a
/// `MapAggregate` that collapses the level it just added. Here nothing collapses, and the
/// levels stand.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_comprehension_nests_without_an_aggregate() {
    // `q`, `r` and `v` each range over [1, 2], and the innermost entry is their product.
    check_tile(
        "[[[v * r * q for v in [1, 2]] for r in [1, 2]] for q in [1, 2]]",
        Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 2, 4, 6],
                    Tile::from_indices(vec![0, 1, 0, 1, 0, 1, 0, 1]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![
                        1, 2, 2, 4, 2, 4, 4, 8,
                    ]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                // Every `q` key is complete, and a complete key is complete at every depth
                // beneath it, so this level has nothing further to state.
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A correlated filter **inside a transaction**, where the rows arrive one at a time. The
/// predicate and the input are pulled from separate branches of the pairs, so the predicate
/// answers for entries whose rows the input has not delivered yet. `Filter` reads its mask
/// positionally, and an input with nothing in it is already filtered — it hands the rows
/// back and the next pull finds the two in step. A non-empty input at a different count is
/// the misalignment it still refuses, rather than reading the mask across it (which drops
/// the wrong entries silently) or answering empty (which waits for an alignment that is not
/// coming).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_filter_inside_a_transaction() {
    check_scalar(
        indoc! {r"
            n: Cell(Int) := 0
            for r in [1, 2]:
                with begin():
                    n := n + sum([v * r for v in [1, 2, 3] if v > r])
            await_final(n)
        "},
        // 1*(2+3) + 2*3.
        Value::int(11),
    );
}

/// A correlated inner comprehension over a **map** whose body never reads the element. Its body
/// never applies the source, so the inner domain is the type's membership refinement, and its
/// keys are the map's: `r` counted twice at each `r`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_comprehension_over_an_unnamed_map_source_ranges_over_its_keys() {
    check_scalar(
        indoc! {r#"
            c = map([("a", 1), ("b", 2)])
            sum([sum([r for v in c]) for r in [1, 2]])
        "#},
        Value::int(6),
    );
}

/// A correlated filter whose **body** reads nothing outer. The outer binder is free only in
/// the filter, which `lambda_elim` rewrites to the refined lambda it denotes, so the site is
/// the same pair a correlated body makes and the filter rides it.
#[rstest]
#[timeout(Duration::from_secs(10))]
// `r = 1` keeps 2 + 3, `r = 2` keeps 3.
#[case::list_source("sum([sum([v for v in [1, 2, 3] if v > r]) for r in [1, 2]])", 8)]
// The filter reads the outer binder alone: `r = 2` keeps everything, `r = 1` nothing.
#[case::filter_reads_only_the_outer(
    "sum([sum([v for v in [1, 2, 3] if r > 1]) for r in [1, 2]])",
    6
)]
// Over a collection: `r = 1` keeps 20, `r = 2` nothing.
#[case::collection_source(
    indoc! {r"
        c = map([(1, 10), (2, 20)])
        sum([sum([v for v in c if v > r * 10]) for r in [1, 2]])
    "},
    20
)]
// The filter reads the outermost binder from depth three: (2 + 3)·2 + 3·2.
#[case::depth_3(
    "sum([sum([sum([v for v in [1, 2, 3] if v > q]) for r in [1, 2]]) for q in [1, 2]])",
    16
)]
// `max` rather than `sum`, under arithmetic: (3 + 1) + (3 + 1).
#[case::max_under_arithmetic("sum([max([v for v in [1, 2, 3] if v > r]) + 1 for r in [1, 2]])", 8)]
fn a_correlated_filter_over_an_uncorrelated_body(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// The uncorrelated-body filter empties a row, which keeps its place holding the identity.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_uncorrelated_body_keeps_an_emptied_row() {
    check_tile(
        "[sum([v for v in [1, 2] if v > r]) for r in [1, 2]]",
        make_int_list(&[2, 0]),
    );
}

/// The uncorrelated-body filter inside a transaction, where the outer binder is the
/// transaction's own row: 5 + 3.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_uncorrelated_body_filter_runs_inside_a_transaction() {
    check_scalar(
        indoc! {r#"
            n: Cell(Int) := 0
            for r in [1, 2]:
                with begin():
                    n := n + sum([v for v in [1, 2, 3] if v > r])
            await_final(n)
        "#},
        Value::int(8),
    );
}

/// A correlated filter over a **collection** source, where the domain carries a present-key
/// `collection_contains` beside the program's own filter.
///
/// The two are different kinds of refinement and `lambda_elim` separates them: the carried
/// proof stays on the inner binder, where the lookup in the body reads it, and the filter
/// lifts onto the pair to be applied. Compiling both as terms instead fails to compile.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_correlated_filter_over_a_collection() {
    check_scalar(
        indoc! {r"
            c = map([(1, 10), (2, 20)])
            sum([sum([v * r for v in c if v > r]) for r in [1, 2]])
        "},
        // 1*(10+20) + 2*(10+20).
        Value::int(90),
    );
}

/// A collection that is **empty** folds to the aggregate's identity, and the row it belongs
/// to keeps its place.
///
/// Read as a collection, because a scalar sum cannot tell an absent row from a row that folds
/// to `0`. A curried tile's offsets are non-decreasing, so a row whose collection holds nothing
/// keeps its group and holds nothing
/// ([design-operators.md, "A correlated inner comprehension"](src/interpreter/design-operators.md#a-correlated-inner-comprehension)).
#[rstest]
#[timeout(Duration::from_secs(10))]
// `r = 1` keeps `v = 2`; `r = 2` keeps nothing, and its row stays, holding the identity.
#[case::one_row_emptied("[sum([v * r for v in [1, 2] if v > r]) for r in [1, 2]]", &[2, 0])]
// Neither row keeps anything, so both fold to the identity rather than leaving no rows.
#[case::every_row_emptied("[sum([v * r for v in [1, 2] if v > r * 10]) for r in [1, 2]]", &[0, 0])]
fn an_emptied_row_keeps_its_place(#[case] program: &str, #[case] expected: &[i64]) {
    check_tile(program, make_int_list(expected));
}

/// A conjunction of comparisons against literals compiles to one map over the input column:
/// the zip of element-wise arms fuses, so nothing fans the input out, pairs a constant with it,
/// or zips the arms' columns.
#[test]
fn a_conjunction_of_element_wise_arms_compiles_to_one_map() {
    let kinds = operator_kinds_over_source1("sum([x for x in source1() if x > 500 and x < 1500])");
    for fan_out in ["MapResultToConst", "Memo", "FanOutSlot", "Zip"] {
        assert!(
            !kinds.contains(&fan_out),
            "an element-wise chain over one input needs no {fan_out}, got {kinds:?}"
        );
    }
}

/// A tuple or a record of element-wise arms, nested or not, is one map yielding one column of
/// records: nothing fans the input out, maps each arm, or zips the arms' columns.
#[rstest]
#[case::tuple("[(x + 1, x * 2) for x in source1()]")]
#[case::record("[(n=x, doubled=x * 2) for x in source1()]")]
#[case::nested_record("[(a=x + 1, b=(c=x - 1, d=1)) for x in source1()]")]
#[case::nested_tuple("[(x + 1, (x, x * 2)) for x in source1()]")]
#[case::read_and_constant("[(x, 1) for x in source1()]")]
#[case::variant("[`some(x + 1) for x in source1()]")]
#[case::variant_field("[(a=x * 2, b=`some(x + 1)) for x in source1()]")]
#[case::variant_constant_field("[(a=x * 2, b=`none) for x in source1()]")]
fn a_product_of_element_wise_arms_compiles_to_one_map(#[case] code: &str) {
    assert_eq!(
        operator_kinds_over_source1(code),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
}

/// A record of element-wise arms that `map` lifts over each group's elements is one map, as it is
/// over a collection's: nothing fans the group out, maps each arm, or zips the arms' columns.
#[rstest]
#[case::per_group_record(
    r"[[(a=x + 1, b=x * 2) for x in g] for g in groupby(source1(), \x -> x // 2)]"
)]
#[case::per_group_tuple(r"[[(x, x > 1) for x in g] for g in groupby(source1(), \x -> x // 2)]")]
fn a_product_of_element_wise_arms_under_map_compiles_to_one_map(#[case] code: &str) {
    assert_eq!(
        operator_kinds_over_source1(code),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult",
            "Converse",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
}

/// A record under `map` fused into one map answers what its arms answer one by one. A lone
/// operation under `map` is below the two operations `fuse_prefix` fuses at least, and answers
/// the same values.
#[rstest]
#[case::per_group_record(
    r"[[(a=x + 1, b=x > 2) for x in g] for g in groupby([1, 2, 3, 4], \x -> x // 2)]",
    "[(): [[(a: 2, b: false)], [1: (a: 3, b: false), 2: (a: 4, b: true)], [3: (a: 5, b: true)]]]"
)]
#[case::lone_negation(
    r"[[-x for x in g] for g in groupby([1, 2, 3, 4], \x -> x // 2)]",
    "[(): [[-1], [1: -2, 2: -3], [3: -4]]]"
)]
fn a_function_under_map_keeps_its_values(#[case] code: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\nout << {code}\n"), expected);
}

/// A comparison of records leaves out a field holding `()`, which is equal at every row, so it is
/// one map and agrees with comparing the other fields.
#[test]
fn a_comparison_of_records_holding_unit_compiles_to_one_map() {
    assert_eq!(
        operator_kinds_over_source1("[(a=(), b=x) == (a=(), b=2) for x in source1()]"),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
    check_scalar(
        "sum([x for x in [1, 2, 3] if (a=(), b=x) != (a=(), b=2)])",
        Value::int(4),
    );
}

/// Two variants of one tag compare their payloads, so a comparison of records holding them is one
/// map that builds no union.
#[test]
fn a_comparison_of_variants_of_one_tag_compiles_to_one_map() {
    assert_eq!(
        operator_kinds_over_source1(
            "[(a=Option::some(x + 1), b=x) == (a=Option::some(3), b=2) for x in source1()]"
        ),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
}

/// A comparison of variants reads the tags and then the payloads: variants of one tag compare
/// their payloads, and variants of different tags differ. These cases check values;
/// `a_comparison_of_variants_of_one_tag_compiles_to_one_map` checks the operators.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::equal("(a=Option::some(x + 1), b=x) == (a=Option::some(3), b=2)", 2)]
#[case::not_equal("(a=Option::some(x + 1), b=x) != (a=Option::some(3), b=2)", 4)]
#[case::different_tags_equal("(a=Option::some(x), b=x) == (a=Option::none, b=2)", 0)]
#[case::different_tags_not_equal("(a=Option::some(x), b=x) != (a=Option::none, b=2)", 6)]
fn a_comparison_of_variants_selects_its_rows(#[case] condition: &str, #[case] expected: i64) {
    check_scalar(
        &format!("sum([x for x in [1, 2, 3] if {condition}])"),
        Value::int(expected),
    );
}

/// Two `Option::none` fields are equal at every row, so the comparison reads the other field.
#[test]
fn a_comparison_of_none_fields_reads_the_other_field() {
    check_scalar(
        indoc! {"
            absent: Option(Int) = Option::none
            sum([x for x in [1, 2, 3] if (a=absent, b=x + 1) == (a=absent, b=3)])"},
        Value::int(2),
    );
}

/// A value conditional whose arms split the rows is one map: its gates are proved to split the
/// rows, and each arm runs only on its own rows.
#[rstest]
#[case::if_else("[x // 2 if x > 0 else 0 - x for x in source1()]")]
#[case::variants("[`some(x + 1) if x > 1 else `none for x in source1()]")]
#[case::elif_20(ELIF_20)]
#[case::in_an_expression("[(x // 2 if x > 0 else 0 - x) + 1 for x in source1()]")]
#[case::in_a_record("[(a=x, b=x // 2 if x > 0 else 0 - x) for x in source1()]")]
fn a_conditional_whose_arms_split_the_rows_compiles_to_one_map(#[case] code: &str) {
    assert_eq!(
        operator_kinds_over_source1(code),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
}

/// A `match` over a union read from the input is one map: its arms name every tag of the union.
#[test]
fn a_match_over_a_union_of_the_input_compiles_to_one_map() {
    let code = indoc! {"
        vs = [`a(x) if x > 1 else `b(x) for x in source1()]
        def payload(v):
            match v:
                case `a(p):
                    p * 3
                case `b(q):
                    q - 10
        [payload(v) for v in vs]"};
    let kinds = operator_kinds_over_source1(code);
    for unfused in ["VariantProject", "UnionOperator", "Filter", "Zip"] {
        assert!(
            !kinds.contains(&unfused),
            "both conditionals fuse, got {unfused} in {kinds:?}"
        );
    }
}

/// A fused conditional answers each row from its own arm, and an arm's operations run only on
/// the rows it holds: `10 // x` never runs where `x` is `0`. These cases check values;
/// `a_conditional_whose_arms_split_the_rows_compiles_to_one_map` checks that the same shapes fuse.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::if_else("sum([x // 2 if x > 0 else 0 - x for x in [3, -1, 4, 0]])", 4)]
#[case::partial_operation("sum([10 // x if x != 0 else 0 for x in [2, 0, 5]])", 7)]
#[case::in_an_expression("sum([(x // 2 if x > 0 else 0 - x) + 1 for x in [3, -1, 4, 0]])", 8)]
#[case::in_a_record(
    "sum([r.a + r.b for r in [(a=x, b=x // 2 if x > 0 else 0 - x) for x in [3, -1, 4, 0]]])",
    10
)]
#[case::elif_20(ELIF_20_SUM, 437)]
#[case::match_on_built_variants(
    indoc! {"
        vs = [`a(x) if x > 1 else `b(x) for x in [1, 2, 3]]
        def payload(v):
            match v:
                case `a(p):
                    p * 3
                case `b(q):
                    q - 10
        sum([payload(v) for v in vs])"},
    6
)]
#[case::variant_results(
    indoc! {"
        def payload(o):
            match o:
                case `some(v):
                    v
                case `none:
                    100
        sum([payload(`some(x + 1) if x > 1 else `none) for x in [1, 2, 3]])"},
    107
)]
fn a_fused_conditional_answers_each_row_from_its_arm(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// Twenty arms, each a comparison of `x` with one constant, ending in an `else`, summed over a few
/// rows on both sides of the last arm.
const ELIF_20_SUM: &str = "sum([0 * x if x == 0 else 1 * x if x == 1 else 2 * x if x == 2 else 3 * x if x == 3 else 4 * x if x == 4 else 5 * x if x == 5 else 6 * x if x == 6 else 7 * x if x == 7 else 8 * x if x == 8 else 9 * x if x == 9 else 10 * x if x == 10 else 11 * x if x == 11 else 12 * x if x == 12 else 13 * x if x == 13 else 14 * x if x == 14 else 15 * x if x == 15 else 16 * x if x == 16 else 17 * x if x == 17 else 18 * x if x == 18 else 19 * x if x == 19 else x for x in [0, 1, 5, 19, 20, 30]])";

/// Twenty arms, each a comparison of `x` with one constant, ending in an `else`.
const ELIF_20: &str = "[0 * x if x == 0 else 1 * x if x == 1 else 2 * x if x == 2 else 3 * x if x == 3 else 4 * x if x == 4 else 5 * x if x == 5 else 6 * x if x == 6 else 7 * x if x == 7 else 8 * x if x == 8 else 9 * x if x == 9 else 10 * x if x == 10 else 11 * x if x == 11 else 12 * x if x == 12 else 13 * x if x == 13 else 14 * x if x == 14 else 15 * x if x == 15 else 16 * x if x == 16 else 17 * x if x == 17 else 18 * x if x == 18 else 19 * x if x == 19 else x for x in source1()]";

/// A collection of records holding a variant is a column, so a chain reading it fuses as well:
/// the producer and the consumer are one map each, with no `Zip` between the fields.
#[test]
fn a_chain_over_records_holding_a_variant_compiles_to_one_map() {
    let code = indoc! {"
        rs = [(a=x * 2, b=`some(x)) for x in source1()]
        [(c=r.b, d=r.a + 1) for r in rs]"};
    let kinds = operator_kinds_over_source1(code);
    assert_eq!(
        kinds.iter().filter(|kind| **kind == "MapResult").count(),
        2,
        "one map builds the records and one reads them, got {kinds:?}"
    );
    for unfused in ["Zip", "VariantWrap"] {
        assert!(
            !kinds.contains(&unfused),
            "both chains are element-wise, got {unfused} in {kinds:?}"
        );
    }
}

/// A variant field reads back through `match` whatever the union around it holds: one with an
/// arm that holds a collection, which `VariantWrap` builds
/// (`a_wrap_into_a_union_of_tiles_keeps_its_operator`), or a union of columns, nested or inside a
/// record, which the fused map builds (`a_product_of_element_wise_arms_compiles_to_one_map`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_arm_holding_a_collection(
    indoc! {"
        type Held:
            count(Int)
            items(List(Int))

        rs = [(a=x * 2, b=Held::count(x + 1)) for x in [1, 2, 3]]
        def payload(o):
            match o:
                case Held::count(v):
                    v
                case Held::items(xs):
                    sum(xs)
        sum([r.a + payload(r.b) for r in rs])"},
    21
)]
#[case::a_constant_beside_an_arm_holding_a_collection(
    indoc! {"
        type Held:
            none
            items(List(Int))

        rs = [(a=x * 2, b=Held::none) for x in [1, 2, 3]]
        def payload(o):
            match o:
                case Held::none:
                    100
                case Held::items(xs):
                    sum(xs)
        sum([r.a + payload(r.b) for r in rs])"},
    312
)]
#[case::a_conditional_over_an_arm_holding_a_collection(
    indoc! {"
        type Held:
            count(Int)
            items(List(Int))

        ys = box([5, 6])
        rs = [(a=x * 2, b=Held::count(x + 1) if x > 1 else Held::items(ys)) for x in [1, 2, 3]]
        def payload(o):
            match o:
                case Held::count(v):
                    v
                case Held::items(xs):
                    sum(xs)
        sum([r.a + payload(r.b) for r in rs])"},
    30
)]
#[case::nested_variants_and_records(
    indoc! {"
        rs = [(a=x * 2, b=`some(`inner(x + 1)), c=(d=`none, e=x - 1)) for x in [1, 2, 3]]
        def payload(o):
            match o:
                case `some(i):
                    match i:
                        case `inner(v):
                            v
                case `none:
                    100
        def fallback(o):
            match o:
                case `some(v):
                    v
                case `none:
                    1000
        sum([r.a + payload(r.b) + fallback(r.c.d) + r.c.e for r in rs])"},
    3024
)]
fn a_variant_field_reads_back_through_match(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A union with an arm that holds a collection is not a column, so its constructor keeps the
/// `VariantWrap` operator.
#[test]
fn a_wrap_into_a_union_of_tiles_keeps_its_operator() {
    let code = indoc! {"
        type Held:
            count(Int)
            items(List(Int))

        [(a=x * 2, b=Held::count(x + 1)) for x in source1()]"};
    let kinds = operator_kinds_over_source1(code);
    assert!(
        kinds.contains(&"VariantWrap"),
        "a union of tiles is built by `VariantWrap`, got {kinds:?}"
    );
}

#[test]
fn wrapped_records_compare_at_the_declared_payload_type() {
    let program = indoc! {"
        def eq(l: {a: Int}, r: {a: Int}):
            Option::some(l) == Option::some(r)
        sum([x for x in [1, 2, 3] if eq((a=x, w=x), (a=2, w=x+1))])"};
    check_scalar(program, Value::int(2));
}

#[rstest]
#[case::nominal(indoc! {"
        type R:
            r({a: Int})
        [R::r((a=x, w=x+1)) if x > 0 else R::r((a=x)) for x in [1, 0, 3]]"})]
#[case::structural("[`r((a=x, w=x+1)) if x > 0 else `r((a=x)) for x in [1, 0, 3]]")]
fn a_conditional_joins_variant_payloads_at_the_declared_width(#[case] program: &str) {
    let Tile::DataFunction { codomain, .. } = sort_function_by_domain(run_pipeline(program)) else {
        panic!("expected a list");
    };
    let Tile::Union(arms) = *codomain else {
        panic!("expected a column of variants");
    };
    let arm = arms.values().next().unwrap();
    assert_eq!(arm.rows(), &[0, 1, 2]);
    assert_eq!(
        arm.values(),
        &Tile::record(HashMap::from([(
            "a".into(),
            Tile::Scalar(ColumnValue::ints(vec![1, 0, 3]))
        ),]))
    );
}

/// A fused map's union column holds one arm, and `++` merges it with a column of the other arm:
/// the merged collection reads back through `match` with each row's own tag.
#[test]
fn a_fused_variant_column_merges_with_another_arm() {
    check_scalar(
        indoc! {"
            somes = [`some(x + 1) for x in [1, 2]]
            nones = [`none for x in [3]]
            def payload(o):
                match o:
                    case `some(v):
                        v
                    case `none:
                        100
            sum([payload(o) for o in somes ++ nones])"},
        Value::int(105),
    );
}

/// The variant fields a fused map builds read back through `match`: `b` carries `` `some `` and
/// `c` carries `` `none `` at every row, and a copied field keeps its tag.
#[test]
fn a_fused_variant_field_reads_back_through_match() {
    check_scalar(
        indoc! {"
            rs = [(a=x * 2, b=`some(x + 1), c=`none) for x in [1, 2, 3]]
            copied = [(b=r.b, c=r.c, a=r.a) for r in rs]
            def payload(o):
                match o:
                    case `some(v):
                        v
                    case `none:
                        100
            sum([r.a + payload(r.b) + payload(r.c) for r in copied])"},
        Value::int(321),
    );
}

/// A comparison of two products built per element is taken apart into its fields' comparisons,
/// so the chain is one map: no `MapResult` builds the products and another compares them.
#[rstest]
#[case::records_in_a_record("[(a=(z=x * 2) == (z=x + 1)) for x in source1()]")]
#[case::tuples("[(x * 2, x) != (x + x, x + 1) for x in source1()]")]
fn a_comparison_of_products_built_per_element_compiles_to_one_map(#[case] code: &str) {
    assert_eq!(
        operator_kinds_over_source1(code),
        [
            "IterateExtent",
            "MapResultWithSource",
            "Constant",
            "MapResult"
        ],
    );
}

/// An arm outside the element-wise set keeps the product on the `Zip` path.
#[test]
fn a_product_with_a_collection_arm_keeps_its_zip() {
    let kinds =
        operator_kinds_over_source1("[(a=x + 1, b=[y + 1 for y in [1, 2]]) for x in source1()]");
    assert!(
        kinds.contains(&"Zip"),
        "an arm that is not element-wise keeps the zip, got {kinds:?}"
    );
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::tuple(
    "[(x + 1, x * 2) for x in [1, 2, 3]]",
    vec![("_0", vec![2, 3, 4]), ("_1", vec![2, 4, 6])]
)]
#[case::a_field_reading_the_input_and_a_constant(
    "[(x, x * 2 + 1, 5) for x in [1, 2, 3]]",
    vec![("_0", vec![1, 2, 3]), ("_1", vec![3, 5, 7]), ("_2", vec![5, 5, 5])]
)]
#[case::filtered(
    "[(x * 2, x + 1) for x in [1, 2, 3, 4] if x > 2]",
    vec![("_0", vec![6, 8]), ("_1", vec![4, 5])]
)]
#[case::record_of_record_fields(
    "[(a=p.b, b=p.a + p.b) for p in [(a=1, b=2), (a=3, b=4)]]",
    vec![("a", vec![2, 4]), ("b", vec![3, 7])]
)]
fn a_fused_product_holds_each_arms_column(
    #[case] code: &str,
    #[case] fields: Vec<(&str, Vec<i64>)>,
) {
    let tile = sort_function_by_domain(run_pipeline(code));
    for (field, column) in fields {
        assert_eq!(
            extract_record_field(tile.clone(), field),
            Tile::Scalar(ColumnValue::ints(column)),
            "field {field} of {code}"
        );
    }
}

/// A record field that is itself a record of element-wise arms is a column of records inside
/// the result's column.
#[test]
fn a_fused_nested_record_holds_a_record_column() {
    let tile = sort_function_by_domain(run_pipeline(
        "[(a=x + 1, b=(c=x - 1, d=1)) for x in [1, 2, 3, 4]]",
    ));
    assert_eq!(
        extract_record_field(tile.clone(), "a"),
        Tile::Scalar(ColumnValue::ints(vec![2, 3, 4, 5]))
    );
    let Tile::Record { fields: b, .. } = extract_record_field(tile, "b") else {
        panic!("field b is a column of records");
    };
    assert_eq!(b["c"], Tile::Scalar(ColumnValue::ints(vec![0, 1, 2, 3])));
    assert_eq!(b["d"], Tile::Scalar(ColumnValue::ints(vec![1, 1, 1, 1])));
}

/// A fused column of records bound once and read twice is projected field by field downstream.
#[test]
fn a_bound_fused_product_is_read_by_field() {
    check_tile(
        indoc! {"
            ts = [(x + 1, x * 2) for x in [1, 2, 3]]
            sum([t.0 for t in ts]) + sum([t.1 for t in ts])
        "},
        Tile::Scalar(ColumnValue::ints(vec![21])),
    );
}

/// A correlated inner comprehension whose body reads fields of the outer row pairs its values
/// with those fields alone: the strength takes the path its body reads, or the `zip` of the paths
/// (`src/ccl/design/optimization.md`, "A strength pairs only what its body reads").
#[rstest]
#[case::one_path(
    "sum([sum([x + r.a.b for x in [10, 20]]) for r in ROWS])",
    66,
    ", .a ≫ .b) ▷ strength_over"
)]
#[case::two_paths(
    "sum([sum([x * r.a.b * r.d for x in [10, 20]]) for r in ROWS])",
    240,
    ", (.a ≫ .b, .d) ▷ zip) ▷ strength_over"
)]
fn a_strength_pairs_the_fields_its_body_reads(
    #[case] code: &str,
    #[case] total: i64,
    #[case] paired: &str,
) {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::load::LoadedProgram;
    let code = code.replace("ROWS", "[(a=(b=1, c=5), d=2), (a=(b=2, c=6), d=3)]");
    check_scalar(&code, Value::int(total));
    let program = LoadedProgram::test(&code);
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    let planned = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(planned.contains(paired), "{code}: {planned}");
}

/// A `filter_values` whose predicate is element-wise over a column, or reads a `Bool` from each
/// element, is one `Filter` over its input: nothing fans the input out to a separate predicate
/// stream or maps the predicate on its own.
#[rstest]
#[case::per_group(
    r"[[x for x in g if x > 2] for g in groupby(source1(), \x -> x // 2)]",
    9
)]
#[case::per_group_bool_field(
    r"[[r.n for r in g if r.ok] for g in groupby([(n=x, ok=x > 2) for x in source1()], \r -> r.n // 2)]",
    16
)]
#[case::per_group_nested_bool_field(
    r"[[r.n for r in g if r.f.ok] for g in groupby([(n=x, f=(ok=x > 2)) for x in source1()], \r -> r.n // 2)]",
    16
)]
fn an_element_wise_filter_predicate_runs_inside_the_filter(
    #[case] code: &str,
    #[case] operators: usize,
) {
    let kinds = operator_kinds_over_source1(code);
    assert_eq!(kinds.len(), operators, "{kinds:?}");
    assert_eq!(
        kinds.iter().filter(|k| **k == "Filter").count(),
        1,
        "{kinds:?}"
    );
}

#[test]
fn an_element_wise_filter_inside_a_group_aggregate_keeps_one_input() {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::load::LoadedProgram;
    use cambra::interpreter::operator_graph::{EdgeRole, GraphNode};

    let program = LoadedProgram::test(
        r"[[sum([x + y for x in g if x > 2]) for g in groupby([1,2,3,4,5,6], \x -> x // 2)] for y in [10, 20]]",
    );
    let compiled =
        compile_program(&mut GlobalContext::default(), &program).unwrap_or_render(&program);
    let inputs: Vec<_> = compiled
        .operator_graph
        .nodes()
        .iter()
        .filter_map(|node| match node {
            GraphNode::Operator {
                kind: "Filter",
                inputs,
                ..
            } => Some(inputs.as_slice()),
            _ => None,
        })
        .collect();
    let [[input]] = inputs.as_slice() else {
        panic!("one Filter with one input, got {inputs:?}");
    };
    assert_eq!(input.role, EdgeRole::Named("input"));
}

/// The values a filter keeps, per group and per group beneath an outer loop, with a fused
/// predicate, and with one reading the outer loop's variable, which stays a second stream.
#[rstest]
#[case::per_group(
    indoc! {r"
        out = test_sink()
        out << [[x for x in g if x > 2] for g in groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)]
    "},
    "[(): [[], [2: 3], [3: 4, 4: 5], [5: 6]]]"
)]
#[case::per_group_sum(
    indoc! {r"
        out = test_sink()
        out << [[sum([x + y for x in g if x > 2]) for g in groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)] for y in [10, 20]]
    "},
    "[(): [[0, 13, 29, 16], [0, 23, 49, 26]]]"
)]
#[case::bool_field(
    indoc! {r"
        out = test_sink()
        rows = [(n=1, ok=True), (n=2, ok=False), (n=3, ok=True), (n=4, ok=True)]
        out << [[r.n for r in g if r.ok] for g in groupby(rows, \r -> r.n // 2)]
    "},
    "[(): [[1], [2: 3], [3: 4]]]"
)]
#[case::nested_bool_field(
    indoc! {r"
        out = test_sink()
        rows = [(n=1, f=(ok=True)), (n=2, f=(ok=False)), (n=3, f=(ok=True)), (n=4, f=(ok=True))]
        out << [[r.n for r in g if r.f.ok] for g in groupby(rows, \r -> r.n // 2)]
    "},
    "[(): [[1], [2: 3], [3: 4]]]"
)]
#[case::negated_bool_field(
    indoc! {r"
        out = test_sink()
        rows = [(n=1, ok=True), (n=2, ok=False), (n=3, ok=True), (n=4, ok=True)]
        out << [[r.n for r in g if not r.ok] for g in groupby(rows, \r -> r.n // 2)]
    "},
    "[(): [[], [1: 2], []]]"
)]
#[case::reads_outer_variable(
    indoc! {r"
        out = test_sink()
        out << [[sum([x for x in g if x > y]) for g in groupby([1, 2, 3, 4, 5, 6], \x -> x // 2)] for y in [2, 4]]
    "},
    "[(): [[0, 3, 9, 6], [0, 0, 5, 6]]]"
)]
fn a_fused_filter_predicate_keeps_the_passing_values(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}
