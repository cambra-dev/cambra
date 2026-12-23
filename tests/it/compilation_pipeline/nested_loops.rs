//! Nested `for` loops with mutable variables — a recurrence per position of the loop
//! around it.
//!
//! The cases are grouped by the feature each one crosses nesting with, because what a
//! nested recurrence has to get right is composition: the same rule applies at every
//! level (seed from the enclosing accumulator's previous value, write back the inner
//! final), and a case that needs its own rule says the representation is wrong.
//!
//! Every case states the value it must answer, including those that do not compile yet,
//! because computing a value afterwards would let the implementation choose its own. Those
//! **pin the error they reach** rather than being ignored: a pinned failure catches a change
//! in how a case fails, which an ignored one cannot. A case whose failure is not about nesting
//! gives the program without a nested loop that fails the same way.

use std::time::Duration;

use cambra::interpreter::{ColumnValue, Tile, Value};
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;

// ---------------------------------------------------------------------------
// The base cases: what nesting means
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// (1+2+3) × (1+2). The inner source names nothing outer.
#[case::independent(
    indoc! {r"
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                total += x * y
        total
    "},
    18
)]
// The inner source **is** the outer element — the case a product domain cannot express,
// because each outer row carries its own inner domain.
#[case::inner_source_is_the_outer_element(
    indoc! {r"
        total := 0
        for xs in [[1, 2], [3, 4]]:
            for x in xs:
                total += x
        total
    "},
    10
)]
// 1×(1+2+3) + 2×(1+2+3): the body reads the outer binder.
#[case::correlated_body(
    indoc! {r"
        total := 0
        for r in [1, 2]:
            for v in [1, 2, 3]:
                total += v * r
        total
    "},
    18
)]
fn a_nested_loop_accumulates(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

// ---------------------------------------------------------------------------
// Depth: the rule applies per level, not per depth
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(20))]
// (1+2)³.
#[case::depth_three(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                for z in [1, 2]:
                    total += x * y * z
        total
    "},
    27
)]
// (1+2)⁴ — a fourth level needs no fourth rule.
#[case::depth_four(
    indoc! {r"
        total := 0
        for w in [1, 2]:
            for x in [1, 2]:
                for y in [1, 2]:
                    for z in [1, 2]:
                        total += w * x * y * z
        total
    "},
    81
)]
// Dependent at every level. Rectangular on purpose: a jagged nested literal needs
// `box`, which is a collection-domain question and not a nesting one.
#[case::depth_three_dependent(
    indoc! {r"
        total := 0
        for xss in [[[1, 2], [3, 4]], [[5, 6], [7, 8]]]:
            for xs in xss:
                for x in xs:
                    total += x
        total
    "},
    36
)]
fn nesting_is_unbounded(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

#[test]
fn three_nested_loops_accumulate_a_conditional_sum() {
    check_sink(
        indoc! {r"
            acc := 0
            for i in [1, 2]:
                for j in [1, 2]:
                    for q in [1, 2, 3]:
                        acc := acc + sum(box([1, 2]) if i > 1 else box([3, 4, 5]))
            out = test_sink()
            out << acc
        "},
        "[(): 90]",
    );
}

// ---------------------------------------------------------------------------
// Accumulators at different depths in one nest
// ---------------------------------------------------------------------------

/// Two accumulators whose histories have **different domains** in one loop nest: `a`
/// over the enclosing positions, `b` over the inner ones. They cannot share a `Transact`, so
/// this is what says a nest is several `Transact`s rather than one with a wider
/// key set. `a` counts 3 outer rows, `b` sums 10+20 three times.
#[test]
fn accumulators_at_two_depths_keep_their_own_domains() {
    check_scalar(
        indoc! {r"
            a := 0
            b := 0
            for x in [1, 2, 3]:
                a += 1
                for y in [10, 20]:
                    b += y
            a * 1000 + b
        "},
        Value::int(3090),
    );
}

/// Jagged inner sources, so a flattened iteration of fixed width would answer
/// differently. Rows of differing length are of differing type, so each row is a sum, and
/// the inner loop ranges over the keys the row it reads holds: its positions are the row's
/// witness projected through the row (`src/ccl/design/collections.md`, "A `for` loop over a
/// sum").
#[test]
fn jagged_inner_sources_range_over_each_rows_keys() {
    check_scalar(
        indoc! {r"
            total := 0
            for xs in box([box([1]), box([2, 3]), box([4, 5, 6])]):
                for x in xs:
                    total += x
            total
        "},
        Value::int(21),
    );
}

/// A mutable variable introduced **between** the loops. Its history is over the inner
/// positions at each outer one, and it is read once per outer row after the inner loop —
/// which is the inner `Transact`'s own final read. It needs no rule of its own: the
/// introduction seeds the read-your-writes environment and the inner fold replaces that
/// entry with its final read.
#[test]
fn a_mutable_variable_may_be_introduced_between_the_loops() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                inner := 0
                for y in [10, 20]:
                    inner += y
                total += inner
            total
        "},
        Value::int(60),
    );
}

/// A conditional after an inner loop, in the same body. Each arm of the conditional reads the
/// inner loop's final value, and an arm answers only at the positions its condition admits;
/// read whole, the two arms of `if i == 2` would both answer for every `i`.
#[rstest]
#[timeout(Duration::from_secs(10))]
// 3 × (10 + 20), then 1000 at `i == 2`.
#[case::writes_the_inner_variable(
    indoc! {r"
        t := 0
        for i in [1, 2, 3]:
            for j in [10, 20]:
                t := t + j
            if i == 2:
                t := t + 1000
        t
    "},
    1090
)]
#[case::writes_another_variable(
    indoc! {r"
        t := 0
        s := 0
        for i in [1, 2, 3]:
            for j in [10, 20]:
                t := t + j
            if i == 2:
                s := 1
        t * 10 + s
    "},
    901
)]
// The inner loop and the write sit under a guard that reads the variable written, so the
// inner loop runs for `i` 1 and 2 only.
#[case::under_a_guard_on_the_variable_written(
    indoc! {r"
        t := 0
        s := 0
        for i in [1, 2, 3]:
            if s == 0:
                for j in [10, 20]:
                    t := t + j
                if i == 2:
                    s := 1
        t
    "},
    60
)]
#[case::under_a_match_on_the_variable_written(
    indoc! {r"
        t := 0
        st := `ok(0)
        for i in [1, 2, 3]:
            match st:
                case `ok(_):
                    for j in [10, 20]:
                        t := t + j
                    if i == 2:
                        st := `err(i)
                case `err(_):
                    ()
        t
    "},
    60
)]
fn a_conditional_after_an_inner_loop(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A conditional on a loop's result in a comprehension's element, whose arms read the
/// collection the loop ran over or the loop's result. An arm that reads only part of the
/// element releases the rest at every position, the ones whose loop has not finished included;
/// each arm still answers at its own positions and only there.
#[rstest]
#[timeout(Duration::from_secs(10))]
// `x = 0` keeps `c` at 1 and answers `sum([0, 1])`; `x = 2` ends at 3 and answers 300.
#[case::an_if_on_the_result(
    indoc! {r"
        def g(x):
            es = [x + j for j in [0, 1]]
            c := 0
            for e in es:
                c := e
            sum(es) if c < 2 else 100 * c
        sum([g(x) for x in [0, 2]])
    "},
    301
)]
#[case::an_arm_reading_only_the_result(
    indoc! {r"
        def g(x):
            es = [x + j for j in [0, 1]]
            c := 0
            for e in es:
                c := e
            1 if x < 1 else 1000 + c
        sum([g(x) for x in [0, 2]])
    "},
    1004
)]
#[case::a_match_on_the_result(
    indoc! {r"
        def g(x):
            es = [x + j for j in [0, 1]]
            c := `ok(0)
            for e in es:
                if e > 2:
                    c := `bad(e)
            match c:
                case `ok(z):
                    sum(es)
                case `bad(z):
                    100 * z
        sum([g(x) for x in [0, 2]])
    "},
    301
)]
fn a_conditional_on_a_loop_in_a_comprehension_element(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A `match` in an inner loop's body. The scrutinee stands under both loops' positions, so
/// each arm's tag test answers one value per inner position, beneath the outer ones.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::on_the_inner_element(
    indoc! {r"
        t := 0
        for i in [1, 2]:
            for m in [`a(1), `b(2)]:
                match m:
                    case `a(n):
                        t := t + n
                    case `b(k):
                        t := t + k * 10
        t
    "},
    42
)]
// The inner variable turns `err` at `j == 20` of `i == 2`, after that position's write.
#[case::on_a_variable_the_outer_body_declares(
    indoc! {r"
        t := 0
        for i in [1, 2, 3]:
            st := `ok(0)
            for j in [10, 20]:
                match st:
                    case `ok(_):
                        t := t + j
                        if i == 2:
                            st := `err(j)
                    case `err(_):
                        ()
        t
    "},
    70
)]
// The variable turns `err` at `i == 2, j == 10`, and nothing is added after it.
#[case::on_a_variable_declared_before_both(
    indoc! {r"
        t := 0
        st := `ok(0)
        for i in [1, 2, 3]:
            for j in [10, 20]:
                match st:
                    case `ok(_):
                        t := t + j
                        if i == 2:
                            st := `err(j)
                    case `err(_):
                        ()
        t
    "},
    40
)]
fn a_match_in_an_inner_loop(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

// ---------------------------------------------------------------------------
// Crossed with the write forms
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// A conditional write inside the inner loop: y = 2 only, so (1+2+3) × 2.
#[case::conditional_inner_write(
    indoc! {r"
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                if y > 1:
                    total += x * y
        total
    "},
    12
)]
// A conditional on the **outer** binder, gating a whole inner loop.
#[case::conditional_around_the_inner_loop(
    indoc! {r"
        total := 0
        for x in [1, 2, 3]:
            if x > 1:
                for y in [10, 20]:
                    total += y
        total
    "},
    60
)]
// `-=` folds by the same recurrence: 100 - (1+2+3) - (1+2+3).
#[case::subtracting(
    indoc! {r"
        total := 100
        for x in [1, 2]:
            for y in [1, 2, 3]:
                total -= y
        total
    "},
    88
)]
// `*=` is a recurrence like any other — it is only unexpressible as a *fold*.
#[case::multiplying(
    indoc! {r"
        total := 1
        for x in [1, 2]:
            for y in [2, 3]:
                total *= y
        total
    "},
    36
)]
// Last-write-wins across the whole nest.
#[case::overwriting(
    indoc! {r"
        s := 0
        for x in [1, 2]:
            for y in [10, 20]:
                s := y
        s
    "},
    20
)]
// The body reads the accumulator it writes — a scan, which a recurrence expresses and
// an aggregate does not. Positions in order: 1, 4, 9, 20.
#[case::reads_what_it_writes(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                total += total + y
        total
    "},
    20
)]
fn a_nested_loop_carries_any_write_law(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

// ---------------------------------------------------------------------------
// Crossed with the collection features
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// A map as the inner source: (1+2) × (1+2).
#[case::map_inner_source(
    indoc! {r#"
        m = map([("a", 1), ("b", 2)])
        total := 0
        for x in [1, 2]:
            for v in m:
                total += v * x
        total
    "#},
    9
)]
// A comprehension as the inner source, filtered: (2+3) × 2.
#[case::filtered_comprehension_inner_source(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [z for z in [1, 2, 3] if z > 1]:
                total += y
        total
    "},
    10
)]
// A comprehension inside the inner loop's body, reading both binders.
#[case::comprehension_in_the_inner_body(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                total += sum([x * y * k for k in [1, 2]])
        total
    "},
    27
)]
// The outer source is itself a comprehension over a map, so the outer loop's positions
// are the map's keys, which a store records as the domain it was driven at.
#[case::comprehension_outer_source(
    indoc! {r#"
        m = map([("a", 1), ("b", 2)])
        total := 0
        for x in [v * 10 for v in m]:
            for y in [1, 2]:
                total += x * y
        total
    "#},
    90
)]
// A product as the inner source, whose positions are records.
#[case::product_inner_source(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [a + b for a in [1] for b in [9, 19]]:
                total := total * 100 + x * y
        total
    "},
    10202040
)]
fn a_nested_loop_composes_with_collections(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A concatenation as the inner source. Answers 90 once it compiles.
///
/// The inner source is read once per outer row, so the `++` is read at a projected index
/// beside the outer generator: a fed copairing, which op-conversion rejects by name. The
/// program without a nest is `an_inline_union_generator_beside_a_second_generator` in
/// `scalars_collections.rs`. The nest only feeds: one that accumulates needs an order on the
/// concatenation's positions, which they do not have (`ordered_loops.rs`).
#[test]
fn a_concatenation_as_the_inner_source_needs_a_fed_copairing() {
    check_compile_error(
        indoc! {r"
            out: Feed(_)
            for x in [1, 2]:
                for y in [10] ++ [20]:
                    out << x * y
            sum(out)
        "},
        "a fed copairing",
    );
}

/// A record field as the inner source, where the rows' fields hold collections of
/// **differing length**. Answers 9 once it compiles.
///
/// Refused before the nest is reached, and by the literal alone: the element join of
/// `[(n=1, xs=[1, 2]), (n=2, xs=[3])]` narrows a collection domain, which a collection's
/// domain being its data forbids. Give the two rows the same length and the same nest
/// runs, so what this pins is jaggedness rather than a collection-valued field — the
/// same gap `jagged_inner_sources_need_a_witness_domained_source` reaches from the
/// iteration side.
#[test]
fn a_collection_valued_field_of_differing_lengths_is_refused() {
    check_compile_error(
        indoc! {r"
            rows = [(n=1, xs=[1, 2]), (n=2, xs=[3])]
            total := 0
            for r in rows:
                for x in r.xs:
                    total += x * r.n
            total
        "},
        "Collection domains have no common answer",
    );
}

/// A join of two collections whose domains differ in one component of their tuple keys, `(0..1,
/// 0..1)` and `(0..1, 0..2)`, has no common domain, directly and through a generic function. It
/// is refused with a diagnostic where the domain comparison read the keys as one shape and
/// post-inference panicked.
#[rstest]
#[case::a_conditional(indoc! {r"
    c = 1 > 0
    xs = [i for i in [1] for j in [1]] if c else [i for i in [1] for j in [1, 2]]
    7
"})]
#[case::a_generic_function(indoc! {r"
    def pick(a, b, c):
        a if c else b

    c = 1 > 0
    xs = pick([i for i in [1] for j in [1]], [i for i in [1] for j in [1, 2]], c)
    7
"})]
fn collections_whose_tuple_keys_differ_in_a_component_are_refused(#[case] code: &str) {
    check_compile_error(code, "no common answer");
}

// ---------------------------------------------------------------------------
// Crossed with the commit store
// ---------------------------------------------------------------------------

/// A transaction in a nested loop commits once per pair of an outer and an inner position: its
/// site is keyed on the tuple of the loops' positions. An engine keying it on one loop would
/// commit one row's writes and answer 30.
#[test]
fn a_transaction_in_a_nested_loop_commits_at_every_pair() {
    check_scalar(
        indoc! {r"
            t: Cell(Int) := 0
            for x in [1, 2]:
                for y in [10, 20]:
                    with begin():
                        t := t + y
            await_final(t)
        "},
        Value::int(60),
    );
}

/// The value of a block in a nested loop is read at the tuple of the loops' positions, so each
/// pair feeds its own: 10·1 + 20·1 + 10·2 + 20·2. The block's value reads no cell, as the loop
/// orders no two of its commits.
#[test]
fn a_block_value_in_a_nested_loop_is_read_at_its_pair() {
    check_sink(
        indoc! {r"
            pool: Cell(Int) := 100
            kept: Feed(Int)
            for i in [1, 2]:
                for r in [10, 20]:
                    left = with begin():
                        pool := pool - r
                        r * i
                    kept << left
            out = test_sink()
            out << sum(kept)
        "},
        "[(): 90]",
    );
}

/// An inner loop whose positions depend on the outer loop's item, as a boxed row's do: the site's
/// positions are the pairs of a row's position and a position in that row, 1 + 2 + 3.
#[test]
fn a_transaction_in_a_loop_over_each_boxed_row() {
    check_scalar(
        indoc! {r"
            pool: Cell(Int) := 100
            for row in [box([1, 2]), box([3])]:
                for v in row:
                    with begin():
                        pool := pool - v
            await_final(pool)
        "},
        Value::int(94),
    );
}

/// Three loops key a site on the triple of their positions: each of the four pairs adds
/// `x·y` twice and 1 once.
#[test]
fn a_transaction_in_three_nested_loops_commits_at_every_triple() {
    check_scalar(
        indoc! {r"
            t: Cell(Int) := 0
            for x in [1, 2]:
                for y in [10, 20]:
                    for z in [0, 1]:
                        with begin():
                            t := t + x * y + z
            await_final(t)
        "},
        Value::int(184),
    );
}

/// A site in an inner loop reads a binding of the outer loop's body, computed from the outer
/// item: (10 + 20) + (20 + 40).
#[test]
fn a_transaction_in_a_nested_loop_reads_a_binding_of_the_outer_body() {
    check_scalar(
        indoc! {r"
            pool: Cell(Int) := 100
            for x in [1, 2]:
                m = x * 10
                for y in [1, 2]:
                    with begin():
                        pool := pool - m * y
            await_final(pool)
        "},
        Value::int(10),
    );
}

/// A site in an inner loop reads the value of a block in the outer loop's body at the outer
/// position of its pair, once that block has committed there: (1 + 10 + 20) + (2 + 20 + 40).
#[test]
fn a_transaction_in_a_nested_loop_reads_an_outer_blocks_value() {
    check_scalar(
        indoc! {r"
            pool: Cell(Int) := 100
            for x in [1, 2]:
                v = with begin():
                    pool := pool - x
                    x
                for y in [10, 20]:
                    with begin():
                        pool := pool - v * y
            await_final(pool)
        "},
        Value::int(7),
    );
}

/// A site in a nested loop reads the final value of an accumulator a completed loop wrote, the
/// same value at every pair: 4 · 6.
#[test]
fn a_transaction_in_a_nested_loop_reads_a_completed_loops_accumulator() {
    check_scalar(
        indoc! {r"
            pool: Cell(Int) := 100
            t := 0
            for z in [1, 2, 3]:
                t += z
            for x in [1, 2]:
                for y in [10, 20]:
                    with begin():
                        pool := pool - t
            await_final(pool)
        "},
        Value::int(76),
    );
}

/// The same transaction one level out: a single loop around a commit site sequences it, and the
/// answer is the sum of its writes.
#[test]
fn a_flat_loop_around_a_transaction_still_commits() {
    check_scalar(
        indoc! {r"
            t: Cell(Int) := 0
            for y in [10, 20]:
                with begin():
                    t := t + y
            await_final(t)
        "},
        Value::int(30),
    );
}

/// A nested loop inside a generator: the yields collect over the outer domain while the
/// inner recurrence runs per outer row, so 30 after the first row and 60 after the
/// second.
///
/// A generator's yield rides the enclosing decision as a tap, beside a write set that reads
/// the inner loop's final value, so the decision record sits under the `letrec` the inner
/// `Transact` binds.
#[test]
fn a_nested_loop_inside_a_generator_yields_per_outer_row() {
    check_scalar(
        indoc! {r"
            def g(k):
                total := 0
                for x in [1, 2]:
                    for y in [10, 20]:
                        total += y
                    yield total
            sum([v for v in g(0)])
        "},
        Value::int(90),
    );
}

// ---------------------------------------------------------------------------
// Crossed with feeds and the commit store
// ---------------------------------------------------------------------------
//
// A loop body may carry induction accumulators, a commit site and feeds together, so a
// nest has to keep all three working at once rather than one at a time. These are the
// mixtures, and they are what says the three compose rather than merely coexisting.

/// A feed from inside the nest. Its tap is site-domained — one value per iteration of
/// the writer's own source — so in a nest the site is the nest, and `out` carries one
/// value per innermost position: 10, 30, 40, 60.
///
/// The feed rides the enclosing decision as a tap holding the inner history's own tap,
/// which is one collection per enclosing position, and the channel flattens that to the
/// pair of positions it was fed at. Everything between carries a collection as a value:
/// the tap's arm materializes one and its projection opens one.
#[test]
fn a_feed_inside_a_nest_taps_every_innermost_position() {
    check_scalar(
        indoc! {r"
            out: Feed(_)
            total := 0
            for x in [1, 2]:
                for y in [10, 20]:
                    total += y
                    out << total
            sum([v for v in out])
        "},
        Value::int(140),
    );
}

/// A statement after the inner loop. Nothing requires an inner `for` to be its body's
/// last statement, which is what lets the between-the-loops shape be written at all —
/// the value the inner loop leaves is read by the statements that follow it.
#[test]
fn a_statement_may_follow_the_inner_loop() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                for y in [10, 20]:
                    total += y
                total += 1
            total
        "},
        Value::int(62),
    );
}

/// A transaction in nested loops reads an accumulator of the loops around it at its tuple of
/// positions: the value the accumulator has where the read stands, whichever loop writes it and
/// whatever the loops write after the read. Each case states what it answers: the pool, and where
/// the loops' code reads the accumulator too, the pool · 1000 plus the accumulator.
#[rstest]
#[case::written_by_the_outer_loop(
    indoc! {r"
        for x in [1, 2]:
            n += x
            for y in [10, 20]:
                with begin():
                    pool := pool - n * y
        await_final(pool)
    "},
    100 - 30 - 3 * 30
)]
#[case::written_by_the_inner_loop(
    indoc! {r"
        for x in [1, 2]:
            for y in [10, 20]:
                n += 1
                with begin():
                    pool := pool - n
        await_final(pool)
    "},
    100 - 1 - 2 - 3 - 4
)]
#[case::written_after_the_inner_loop(
    indoc! {r"
        for x in [1, 2]:
            n += 1
            for y in [10, 20]:
                with begin():
                    pool := pool - n
            n += 5
        await_final(pool)
    "},
    100 - 1 - 1 - 7 - 7
)]
#[case::written_after_the_read_in_the_inner_loop(
    indoc! {r"
        for x in [1, 2]:
            for y in [10, 20]:
                with begin():
                    pool := pool - n
                n += y
        p = await_final(pool)
        p * 1000 + n
    "},
    (100 - 10 - 30 - 40) * 1000 + 60
)]
#[case::written_by_the_block(
    indoc! {r"
        for x in [1, 2]:
            for y in [10, 20]:
                with begin():
                    pool := pool - n
                    n += 1
        p = await_final(pool)
        p * 1000 + n
    "},
    (100 - 1 - 2 - 3) * 1000 + 4
)]
#[case::by_the_middle_of_three_loops(
    indoc! {r"
        for a in [1, 2]:
            for b in [1, 2]:
                n += b
                for c in [1, 2]:
                    with begin():
                        pool := pool - n * c
        await_final(pool)
    "},
    100 - 3 * (1 + 3 + 4 + 6)
)]
#[case::in_a_condition_around_the_inner_loop(
    indoc! {r"
        for x in [1, 2]:
            n += x
            if n > 1:
                for y in [10, 20]:
                    with begin():
                        pool := pool - y
        await_final(pool)
    "},
    100 - 30
)]
#[case::in_a_condition_in_the_inner_loop(
    indoc! {r"
        for x in [1, 2]:
            n += x
            for y in [10, 20]:
                if n > 1:
                    with begin():
                        pool := pool - y
        await_final(pool)
    "},
    100 - 30
)]
#[case::in_a_condition_the_loop_reads_too(
    indoc! {r"
        m := 0
        for x in [1, 2]:
            n += x
            if n > 1:
                m += 1
                for y in [10, 20]:
                    with begin():
                        pool := pool - y
        p = await_final(pool)
        p * 1000 + m
    "},
    (100 - 30) * 1000 + 1
)]
#[case::in_a_binding_the_loop_reads_too(
    indoc! {r"
        m := 0
        for x in [1, 2]:
            n += x
            b = n * 2
            m += b
            for y in [10, 20]:
                with begin():
                    pool := pool - b
        p = await_final(pool)
        p * 1000 + m
    "},
    (100 - 2 * 2 - 2 * 6) * 1000 + 8
)]
#[case::in_the_inner_loop_source(
    indoc! {r"
        for x in [1, 2]:
            n += 1
            for y in [v * n for v in [10, 20]]:
                with begin():
                    pool := pool - y
            n += 5
        await_final(pool)
    "},
    100 - 30 - 7 * 30
)]
#[case::in_a_binding_the_inner_loop_source_reads(
    indoc! {r"
        for x in [1, 2]:
            n += 1
            k = n * 10
            for y in [v + k for v in [1, 2]]:
                with begin():
                    pool := pool - y
            n += 5
        await_final(pool)
    "},
    100 - 23 - 143
)]
fn a_transaction_in_a_nested_loop_reads_the_loops_accumulator(
    #[case] loops: &str,
    #[case] answer: i64,
) {
    check_scalar(
        &format!("pool: Cell(Int) := 100\nn := 0\n{loops}"),
        Value::int(answer),
    );
}

// ---------------------------------------------------------------------------
// Where the inner run starts: seed against carry
// ---------------------------------------------------------------------------
//
// A nested accumulator restarts at each enclosing position from **where the enclosing one had
// got to**, and carries within the row. In the base cases those two are the same number:
// the enclosing writer writes back exactly the inner final, so a row's seed equals the
// previous row's last value and an engine that carried instead of reseeding would answer
// correctly. Every case here writes the shared accumulator **between** the loops, which
// is what makes the seed differ from the carry, and each states the wrong answer its
// own confusion would give.

/// The plain case: `+= 10` between the loops, so each inner run starts 10 above where the
/// last one ended. 0 →10→11→13, then 13 →23→24→26.
///
/// Seeding from the carry instead would skip the enclosing write and answer 16.
#[test]
fn a_write_between_the_loops_seeds_each_inner_run() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                total += 10
                for y in [1, 2]:
                    total += y
            total
        "},
        Value::int(26),
    );
}

/// The same, with a conditional inner write whose **first position of each row aborts**.
/// A carry records no change there, so the row's opening value exists only as its seed:
/// 10 (abort) →12→15, then 25 (abort) →27→30.
///
/// Folding the aborted boundary back to the previous row's last *change* answers 20.
#[test]
fn a_write_between_the_loops_survives_a_conditional_inner() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                total += 10
                for y in [1, 2, 3]:
                    if y > 1:
                        total += y
            total
        "},
        Value::int(30),
    );
}

/// A row whose inner loop **writes nothing at all**: its guard fires for no position, so
/// the row contributes only the enclosing write. 10 →12 (y=2 passes), then 22 → 22.
///
/// The second row's final is its seed, which appears in no changelog — the decisive case
/// for what an inner run with no writes leaves behind. Carrying answers 12.
#[test]
fn a_row_whose_inner_writes_nothing_keeps_its_seed() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                total += 10
                for y in [1, 2]:
                    if y > x:
                        total += y
            total
        "},
        Value::int(22),
    );
}

/// An inner source with **no positions at all**, so no row of the nest runs one. Every
/// enclosing position still answers, at the value the accumulator carried into it.
///
/// Distinct from [`a_row_whose_inner_writes_nothing_keeps_its_seed`], where the row runs
/// positions and writes at none of them: the induction store opens a row there. Here it opens
/// none, so the inner history holds no row at all and the trailing read answers from its
/// default — which is why that read takes its rows from the default rather than from the
/// history it reduces.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Nothing else in the body, so the answer is the accumulator's own init.
#[case::the_nest_alone(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [z for z in [1, 2] if z > 5]:
                total += y
        total
    "},
    0
)]
// A write between the loops, so each row contributes it and nothing else.
#[case::a_write_between_the_loops(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [z for z in [1, 2] if z > 5]:
                total += y
            total += 1
        total
    "},
    2
)]
fn an_inner_source_with_no_positions_answers_from_the_seed(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// The same at **depth three**, where the innermost source runs nothing. The rule is the
/// same at every level, so an induction store that opened no row still says which of its rows will
/// gain no position — and every walk that rebuilds a level carries that statement,
/// including the ones whose base case is a level with no rows at all.
#[rstest]
#[timeout(Duration::from_secs(20))]
// Nothing between the loops: every level contributes its seed, so the answer is the init.
#[case::the_nest_alone(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                for z in [k for k in [1, 2] if k > 5]:
                    total += z
        total
    "},
    0
)]
// A write between the innermost two loops, once per middle row: 2 × 2 × 1.
#[case::a_write_between_the_inner_loops(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                for z in [k for k in [1, 2] if k > 5]:
                    total += z
                total += 1
        total
    "},
    4
)]
fn an_empty_innermost_source_answers_from_the_seed_at_depth_three(
    #[case] program: &str,
    #[case] total: i64,
) {
    check_scalar(program, Value::int(total));
}

/// Two nests in sequence, the first of which runs no inner position. The second is an
/// ordinary nest, so what this adds is that an induction store that opened no row leaves the one
/// after it unaffected.
#[test]
fn a_nest_that_runs_nothing_is_followed_by_one_that_runs() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                for y in [z for z in [1, 2] if z > 5]:
                    total += y
            for a in [1, 2]:
                for b in [10, 20]:
                    total += b
            total
        "},
        Value::int(60),
    );
}

/// A conditional **around** the inner loop, so one enclosing position runs no inner positions
/// whatever its guard would have said. 10, then 20 →21→23, then 33 →34→36.
#[test]
fn a_skipped_inner_loop_keeps_the_write_between_the_loops() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                total += 10
                if x > 1:
                    for y in [1, 2]:
                        total += y
            total
        "},
        Value::int(36),
    );
}

/// A **refinement** on the inner source beside a between-the-loops write: the filter
/// decides which positions exist, the write decides where the run starts, and the two are
/// independent. 100 →102→105, then 205 →207→210.
#[test]
fn a_filtered_inner_source_beside_a_write_between_the_loops() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                total += 100
                for y in [z for z in [1, 2, 3] if z > 1]:
                    total += y
            total
        "},
        Value::int(210),
    );
}

/// A refinement on the **outer** source crossed with a conditional inner write, so the
/// enclosing positions are sparse *and* the inner ones are. x is 2 then 3, y is 2 then 3:
/// 2×2 + 2×3 + 3×2 + 3×3.
#[test]
fn a_filtered_outer_source_with_a_conditional_inner_write() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [z for z in [1, 2, 3] if z > 1]:
                for y in [1, 2, 3]:
                    if y > 1:
                        total += x * y
            total
        "},
        Value::int(25),
    );
}

// ---------------------------------------------------------------------------
// Crossed with conditionals, refined sources, and compound element types
// ---------------------------------------------------------------------------
//
// Three shapes that have tripped similar work: a conditional interleaved between the
// loops, a refinement on an iteration source, and an element that is a record or tuple
// rather than a scalar.

/// Inner loops in **both legs** of a conditional, so the value leaving each branch carries
/// a recurrence: it takes the branch's inner-loop history with it, kept whole as a `letrec`
/// (`close_over`). 100 for the first row, 10+20 for each of the others.
#[test]
fn inner_loops_in_both_legs_of_a_conditional() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                if x > 1:
                    for y in [10, 20]:
                        total += y
                else:
                    for y in [100]:
                        total += y
            total
        "},
        Value::int(160),
    );
}

/// A mutable variable introduced inside a conditional branch and accumulated by an inner
/// loop in that branch — the introduction, the branch and the nest at once. `y` restarts
/// at 0 on each row the guard admits, the inner loop folds it, and the statement after it
/// reads that row's final.
#[test]
fn a_branch_introduced_variable_is_accumulated_by_an_inner_loop() {
    check_scalar(
        indoc! {r"
            t := 0
            for i in [1, 2]:
                if i > 1:
                    y := 0
                    for k in [10, 20]:
                        y += k
                    t += y
            t
        "},
        Value::int(30),
    );
}

/// A refinement on the **outer** source: the nest iterates what survives the filter,
/// (2+3) × (10+20).
#[test]
fn a_filtered_outer_source() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [z for z in [1, 2, 3] if z > 1]:
                for y in [10, 20]:
                    total += x * y
            total
        "},
        Value::int(150),
    );
}

/// A **per-iteration binding** made in the outer body and read by the inner loop: `a` is 2
/// then 4, over inner elements 10 and 20.
///
/// A `Let` is where sharing is decided — op-conversion compiles one into a fan-out so
/// several uses draw on one operator — so the binding cannot be inlined into the inner
/// `Transact`'s components: a collection-valued one would become several tiles over
/// unrelated domains, and a non-recomputable one would be built twice. It has to stay a
/// binding, which means the machinery has to know *which* iteration it is aligned to.
///
/// `a` is aligned to the outer iteration and read where the input is the inner collection,
/// so op-conversion lifts it over the inner keys beneath each outer row before reading it
/// (`LetBinding::depth`, `lift_into_iteration`).
#[test]
fn a_per_iteration_binding_read_by_the_inner_loop() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                a = x * 2
                for y in [10, 20]:
                    total += a + y
            total
        "},
        Value::int(72),
    );
}

/// A nested loop over rows whose domains read the position of the comprehension that built
/// them: each row of `[[z for z in [1, 2, 3] if z > w] for w in [1, 2]]` keeps the elements
/// above its own `w`, 2+3 and then 3. The inner history is generic in the row's domain, which
/// its writer's parameter and source state by parameters of their own types
/// (`src/ccl/design/type-parameters.md`, "Generalized types").
#[test]
fn a_loop_over_rows_whose_domains_read_their_position() {
    check_scalar(
        indoc! {r"
            total := 0
            for xs in [[z for z in [1, 2, 3] if z > w] for w in [1, 2]]:
                for x in xs:
                    total += x
            total
        "},
        Value::int(8),
    );
}

/// A refinement on the **inner** source that reads the outer binder — a correlated
/// filter, so the inner domain differs per outer row and is narrower than the collection
/// it filters: 2+3, then 3, then nothing. The inner history's type depends on the enclosing
/// parameter, so it is a dependent function of it, and the nested writer's parameter is a
/// dependent pair.
#[test]
fn a_correlated_filter_on_the_inner_source() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                for y in [z for z in [1, 2, 3] if z > x]:
                    total += y
            total
        "},
        Value::int(8),
    );
}

/// A tuple element in the inner source, read by field rather than whole.
#[test]
fn a_tuple_element_in_the_inner_source() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                for p in [(10, 1), (20, 2)]:
                    total += p.0 * x
            total
        "},
        Value::int(90),
    );
}

/// A **tuple-valued accumulator** carried across the nest, so the recurrence's value
/// type is compound rather than scalar: the sum of the inner elements beside a count of
/// the positions.
#[test]
fn a_tuple_accumulator_across_a_nest() {
    check_scalar(
        indoc! {r"
            acc := (0, 0)
            for x in [1, 2]:
                for y in [10, 20]:
                    acc := (acc.0 + y, acc.1 + 1)
            acc.0 * 100 + acc.1
        "},
        Value::int(6004),
    );
}

/// An empty source at **any** level of a nest of **any** depth. Every statement the empty
/// case depends on is made per level: the drive's completion at each row level,
/// `empty_engines_tile` at each level of its `complete`, and a per-row `ExtractFinal`'s meet at
/// each level down to its rows. A fourth level therefore needs no fourth rule.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Depth four, innermost empty: each of 2×2×2 middle rows contributes its `+= 1`.
#[case::d4_innermost_empty(
    indoc! {r"
        total := 0
        for w in [1, 2]:
            for x in [1, 2]:
                for y in [1, 2]:
                    for z in [k for k in [1, 2] if k > 5]:
                        total += z
                    total += 1
        total
    "},
    8
)]
// Depth four, innermost empty, nothing else in any body.
#[case::d4_innermost_empty_bare(
    indoc! {r"
        total := 0
        for w in [1, 2]:
            for x in [1, 2]:
                for y in [1, 2]:
                    for z in [k for k in [1, 2] if k > 5]:
                        total += z
        total
    "},
    0
)]
// Depth three, the **middle** source empty, so the innermost never runs.
#[case::d3_middle_empty(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [k for k in [1, 2] if k > 5]:
                for z in [1, 2]:
                    total += z
            total += 1
        total
    "},
    2
)]
// Depth three, the **outermost** source empty.
#[case::d3_outer_empty(
    indoc! {r"
        total := 0
        for x in [k for k in [1, 2] if k > 5]:
            for y in [1, 2]:
                for z in [1, 2]:
                    total += z
        total
    "},
    0
)]
// Depth four, non-empty, with a write between every pair of loops.
#[case::d4_writes_between_every_level(
    indoc! {r"
        total := 0
        for w in [1, 2]:
            total += 100
            for x in [1, 2]:
                total += 10
                for y in [1, 2]:
                    total += 1
                    for z in [1, 2]:
                        total += z
        total
    "},
    272
)]
fn an_empty_source_at_any_level_answers_from_the_seed(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A per-iteration binding read **further in than it was made**, at every arrangement of
/// depths. Its tile is keyed by the iteration it was compiled over, so a reference running
/// over a deeper one reads it spread across the keys beneath each of its rows — once per
/// iteration between the two, which is why a fourth level needs no fourth rule.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Bound at the outermost body, read two levels in.
#[case::outer_binding_read_at_depth_three(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            a = x * 2
            for y in [1, 2]:
                for z in [10, 20]:
                    total += a + z
        total
    "},
    144
)]
// Bound in the middle body, read one level in.
#[case::middle_binding_read_at_depth_three(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            for y in [1, 2]:
                b = y * 10
                for z in [1, 2]:
                    total += b + z
        total
    "},
    132
)]
// One at each level, each read at the innermost.
#[case::a_binding_at_every_level(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            a = x * 100
            for y in [1, 2]:
                b = y * 10
                for z in [1, 2]:
                    total += a + b + z
        total
    "},
    1332
)]
// Bound at the outermost, read at depth four.
#[case::outer_binding_read_at_depth_four(
    indoc! {r"
        total := 0
        for w in [1, 2]:
            a = w * 2
            for x in [1, 2]:
                for y in [1, 2]:
                    for z in [1, 2]:
                        total += a + z
        total
    "},
    72
)]
fn a_binding_is_lifted_into_the_iteration_that_reads_it(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A binding made in a loop body and read inside a comprehension nested in it. The binding
/// holds one value per row of the loop, and the comprehension runs a level further in, so the
/// read lifts it over the keys beneath each row.
#[rstest]
#[case::as_a_filter_bound(indoc! {r#"
    out = test_sink()
    for r in [1, 2]:
        m = r + 1
        out << sum([v for v in [1, 2, 3] if v > m])
"#}, "[3, 0]")]
#[case::in_the_element(indoc! {r#"
    out = test_sink()
    for r in [1, 2]:
        m = r + 1
        out << [v + m for v in [1, 2, 3]]
"#}, "[[3, 4, 5], [4, 5, 6]]")]
fn a_loop_binding_read_by_a_nested_comprehension(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// A write between the loops with the inner loop always run — three rows of `total += 10`
/// and three inner runs of `1 + 2`.
///
/// The arithmetic `a_skipped_inner_loop_keeps_the_write_between_the_loops` is measured
/// against: skipping one row's inner run takes 3 off this.
#[test]
fn a_write_between_the_loops_runs_once_per_enclosing_row() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                total += 10
                for y in [1, 2]:
                    total += y
            total
        "},
        Value::int(39),
    );
}

/// The same with a guard around the inner loop that every row passes, so the guard decides
/// which rows run and nothing else.
#[test]
fn a_guard_every_row_passes_leaves_the_nest_unchanged() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                total += 10
                if x > 0:
                    for y in [1, 2]:
                        total += y
            total
        "},
        Value::int(39),
    );
}

// ---------------------------------------------------------------------------
// Order, branches, and the enclosing body's bindings
// ---------------------------------------------------------------------------

/// A nest runs its positions in order, row by row: a non-commutative write shows the order,
/// which a symmetric `+=` over symmetric sources cannot.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::depth_two(
    indoc! {r#"
        s := ""
        for x in ["a", "b"]:
            for y in ["1", "2"]:
                s := s + x + y
        s
    "#},
    "a1a2b1b2"
)]
#[case::depth_three(
    indoc! {r#"
        s := ""
        for x in ["a", "b"]:
            for y in ["1", "2"]:
                for z in ["p", "q"]:
                    s := s + x + y + z
        s
    "#},
    "a1pa1qa2pa2qb1pb1qb2pb2q"
)]
fn a_nest_runs_its_positions_in_order(#[case] program: &str, #[case] expected: &str) {
    check_scalar(program, Value::String(expected.into()));
}

/// An inner loop may write a variable the enclosing body introduced without reading it:
/// each enclosing position's `y` ends at the inner loop's last write, 20.
#[test]
fn an_inner_loop_may_write_a_variable_it_never_reads() {
    check_scalar(
        indoc! {r"
            t := 0
            for i in [1, 2]:
                y := 0
                for j in [10, 20]:
                    y := j
                t += y
            t
        "},
        Value::int(40),
    );
}

/// An inner loop inside a branch reads what the branch bound, and a feed after it in the
/// branch reads what it left: only `x = 2` runs the branch.
#[rstest]
#[timeout(Duration::from_secs(10))]
// (10 + 4) + (20 + 4).
#[case::a_binding_of_the_branch(
    indoc! {r"
        s := 0
        for x in [1, 2]:
            if x > 1:
                z = x * 2
                for y in [10, 20]:
                    s += y + z
        s
    "},
    38
)]
// `s` is 30 after the inner loop, and the branch feeds it once.
#[case::a_feed_after_the_inner_loop(
    indoc! {r"
        s := 0
        o: Feed(_)
        for x in [1, 2]:
            if x > 1:
                for y in [10, 20]:
                    s += y
                o << s
        s + sum(o)
    "},
    60
)]
fn an_inner_loop_inside_a_branch_sees_the_branch(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A seed of the inner loop reads a binding of the enclosing body: the seed runs over the
/// `(enclosing, position)` pairs, and the binding is lifted onto them.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Row 1 seeds 10 and ends at 13; row 2 seeds 20 and ends at 23.
#[case::an_overwritten_accumulator(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            a = x * 10
            total := a
            for y in [1, 2]:
                total += y
        total
    "},
    23
)]
// 13 + 23.
#[case::a_variable_introduced_between_the_loops(
    indoc! {r"
        total := 0
        for x in [1, 2]:
            a = x * 10
            inner := a
            for y in [1, 2]:
                inner += y
            total += inner
        total
    "},
    36
)]
fn an_inner_seed_reads_a_binding_of_the_enclosing_body(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A collection bound in the enclosing body and read inside the inner loop: the binding is
/// paired with each enclosing position's inner keys at the level the inner loop adds, beneath
/// which it keeps its own. (2 + 1) + (2 + 2) + (4 + 1) + (4 + 2), with `sum(a)` 3 then 6.
#[test]
fn a_collection_bound_in_the_enclosing_body_is_read_inside_the_nest() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                a = [x * k for k in [1, 2]]
                for y in [1, 2]:
                    total += sum(a) + y
            total
        "},
        Value::int(24),
    );
}

/// A write between the loops that reads the enclosing binder, rather than a constant.
#[test]
fn a_write_between_the_loops_may_read_the_enclosing_binder() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                total += x
                for y in [10, 20]:
                    total += y
            total
        "},
        Value::int(63),
    );
}

/// A write between the loops that only some enclosing positions make.
#[test]
fn a_conditional_write_between_the_loops_seeds_each_inner_run() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                if x > 1:
                    total += 10
                for y in [1, 2]:
                    total += y
            total
        "},
        Value::int(29),
    );
}

/// A write between the loops whose value is a conditional: the inner loop's seed is a value
/// `Case` over the enclosing position.
#[test]
fn a_conditional_value_written_between_the_loops_seeds_each_inner_run() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                total := (total + 10 if x > 1 else total)
                for y in [1, 2]:
                    total += y
            total
        "},
        Value::int(29),
    );
}

/// A write between the loops of a value reading the enclosing body's bindings, each read
/// twice: the inner loop's seed reads the written value's binding at the enclosing position.
#[test]
fn a_seed_reading_a_chain_of_the_enclosing_body() {
    check_scalar(
        indoc! {r"
            x := 0
            for i in [1, 2, 3]:
                t = i + 1
                u = t + t
                x := u + u
                for j in [1, 2]:
                    x += j
            x
        "},
        Value::int(19),
    );
}

/// The same, writing a comprehension's sum: the aggregate stays a binding of the enclosing
/// body, read by the seed where it stands, and reads the body's bindings under its map.
#[test]
fn a_seed_reading_a_comprehension_over_the_enclosing_body() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            x := 0
            for i in [1, 2, 3]:
                t = i + 1
                u = t + t
                x := sum([z + u + u for z in [1, 2]])
                for j in [1, 2]:
                    x += j
                out << x
        "#},
        "[22, 30, 38]",
    );
}

/// A comprehension after the inner loop reads its final value, a binding of the enclosing
/// body, under the comprehension's map.
#[test]
fn a_comprehension_reads_what_the_inner_loop_left() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            x := 0
            for i in [1, 2, 3]:
                for j in [1, 2]:
                    x += j
                x += sum([z + x for z in [1, 2, 3]])
                out << x
        "#},
        "[18, 90, 378]",
    );
}

/// An inner loop in a branch writing two variables, which leave the branch in one merged
/// value, and a branch binding the inner loop reads.
#[test]
fn an_inner_loop_in_a_branch_writes_each_variable_it_writes() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            x := 0
            y := 0
            for i in [1, 2, 3]:
                if i > 1:
                    t = i * 10
                    for j in [1, 2]:
                        x += j + t
                        y += t
                out << x * 1000 + y
        "#},
        "[0, 43040, 106100]",
    );
}

/// The same, writing the binder where the condition holds.
#[test]
fn a_conditional_write_between_the_loops_may_read_the_enclosing_binder() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2, 3]:
                if x > 1:
                    total += x
                for y in [10, 20]:
                    total += y
            total
        "},
        Value::int(95),
    );
}

/// A seed zipping two computed legs, the carried value and a binding of the enclosing
/// body: converted at the `Transact`'s level, since the pairs it reads are flattened.
#[test]
fn an_inner_seed_combines_the_carried_value_with_an_enclosing_binding() {
    check_scalar(
        indoc! {r"
            total := 0
            for x in [1, 2]:
                a = x * 10
                total := total * 2 + a
                for y in [1, 2]:
                    total += y * x
            total
        "},
        Value::int(52),
    );
}

/// The nested shapes lowering admits, run: a `yield` in the inner loop feeds the
/// enclosing generator once per inner iteration (10, 30, 50, 90); each branch's own `y`;
/// a borrowing writer on a body-introduced variable (3 then 4); two sibling inner
/// loops; and writes on both sides of an inner loop.
#[rstest]
#[case::a_yield_in_the_inner_loop(indoc! {r"
    def g(xs):
        acc := 0
        for x in xs:
            for y in [10, 20]:
                acc += y * x
                yield acc
    sum(g([1, 2]))
"}, 180)]
#[case::the_same_name_introduced_in_both_branches(indoc! {r"
    t := 0
    for i in [1, 2]:
        if i > 1:
            y := 0
            for k in [10, 20]:
                y += k
            t += y
        else:
            y := 100
            for k in [1]:
                y += k
            t += y
    t
"}, 131)]
#[case::a_writer_call_on_a_body_introduced_variable(indoc! {r"
    def bump(c: Mut(Int)):
        c += 1
    t := 0
    for i in [1, 2]:
        y := i
        for k in [10, 20]:
            bump(&y)
        t += y
    t
"}, 7)]
#[case::two_sibling_inner_loops(indoc! {r"
    s := 0
    for x in [1, 2]:
        for y in [10, 20]:
            s += y
        for z in [100]:
            s += z
    s
"}, 260)]
#[case::writes_before_and_after_an_inner_loop(indoc! {r"
    s := 0
    for x in [1, 2]:
        s += x
        for y in [10, 20]:
            s += y
        s += 1000
    s
"}, 2063)]
fn the_shapes_lowering_admits_run(#[case] program: &str, #[case] total: i64) {
    check_scalar(program, Value::int(total));
}

/// A loop with no accumulator nested in a mutation loop may filter by a match arm's binder around
/// it, as by a loop's variable: the arm binds it once per position of the mutation loop.
#[test]
fn a_loop_with_no_accumulator_filters_by_a_match_arm_binder_around_it() {
    check_sink(
        indoc! {r"
            out = test_sink()
            n := 0
            for x in [1, 2]:
                match `some(x):
                    case `some(y):
                        for v in [1, 2, 3]:
                            if v > y:
                                out << v
                    case `none(_):
                        n += 0
                n += 1
        "},
        "[(_0: 0, _1: 1): 2, (_0: 0, _1: 2): 3, (_0: 1, _1: 2): 3]",
    );
}

/// A loop over a comprehension whose element reads a `groupby` group runs once per group. The
/// group's type reads its key, so the nest's uncurried form reads the key from its first
/// component.
#[rstest]
#[case::the_element_reads_the_group(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        for x in [sum(g) for y in [5]]:
            out << x
"#})]
#[case::a_filtered_comprehension_reads_a_bound_aggregate(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [5] if y == 5]:
            out << s
"#})]
fn a_loop_over_a_comprehension_reading_a_group(#[case] code: &str) {
    check_sink(
        &format!("out = test_sink()\n{code}"),
        "[(_0: 0, _1: 0): 1, (_0: 1, _1: 0): 3, (_0: 3, _1: 0): 6]",
    );
}

/// A loop over a comprehension of a value the step binds, under a condition: the condition
/// narrows the inner loop's positions, so their type reads the binding. A group's aggregate is
/// a value whose type reads the group's key.
#[rstest]
#[case::a_condition_on_the_element(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [5]]:
            if x > 3:
                out << s
"#}, "[(_0: 3, _1: 0): 6]")]
#[case::a_condition_on_the_binding(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [5]]:
            if s > 3:
                out << x
"#}, "[(_0: 3, _1: 0): 6]")]
#[case::over_rows(indoc! {"
    for g in [[1, 2], [3, 4]]:
        s = sum(g)
        for x in [s for y in [5]]:
            if x > 3:
                out << s
"}, "[(_0: 1, _1: 0): 7]")]
#[case::a_condition_that_never_holds(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [5] if y == 5]:
            if False:
                out << s
"#}, "[]")]
fn a_loop_over_a_comprehension_of_a_binding_under_a_condition(
    #[case] code: &str,
    #[case] expected: &str,
) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A loop nested in a mutation loop whose source reads a mutable variable the loops write feeds at
/// the positions its source holds at each position of the mutation loop, whether the nested loop
/// feeds and writes or only feeds, and whether it feeds the sink itself or through a call. A
/// call writes the place its `&` lends.
#[rstest]
#[case::a_feeding_loop_whose_source_reads_what_it_writes(indoc! {"
    acc := 0
    for x in [1, 2]:
        for y in [5 for z in [1] if acc < 3]:
            out << 0
            acc += 1
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<((_0: 1, _1: 0)): 0, `out<<#1(()): 2]")]
#[case::a_feeding_loop_whose_writes_fail_its_source(indoc! {"
    acc := 0
    for x in [1, 2]:
        for y in [5 for z in [1] if acc < 1]:
            out << 0
            acc += 1
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<#1(()): 1]")]
#[case::a_feeding_loop_whose_source_reads_what_a_call_in_it_writes(indoc! {"
    def bump(c: Mut(Int), n: Int):
        c += n
    acc := 0
    for x in [1]:
        for y in [5 for z in [1] if acc < 3]:
            out << 0
            bump(&acc, 8)
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<#1(()): 8]")]
#[case::a_loop_with_no_accumulator_whose_source_reads_what_a_call_before_it_writes(indoc! {"
    def bump(c: Mut(Int), n: Int):
        c += n
    acc := 0
    for x in [1, 2]:
        bump(&acc, 1)
        for y in [5 for z in [1] if acc < 3]:
            out << 0
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<((_0: 1, _1: 0)): 0, `out<<#1(()): 2]")]
#[case::a_loop_with_no_accumulator_whose_source_reads_what_a_call_after_it_writes(indoc! {"
    def bump(c: Mut(Int), n: Int):
        c += n
    acc := 0
    for x in [1, 2]:
        for y in [5 for z in [1] if acc < 3]:
            out << 0
        bump(&acc, 1)
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<((_0: 1, _1: 0)): 0, `out<<#1(()): 2]")]
#[case::a_loop_feeding_through_a_call(indoc! {"
    def emit(o: Feed(Int), n: Int):
        o << n
    t := 0
    for j in [1, 2, 3]:
        t += 1
        for k in [z for z in [1, 2] if z > t]:
            emit(&out, k + j)
"}, "[(_0: 0, _1: 1): 3]")]
fn a_nested_loop_reading_what_the_loops_write(#[case] code: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A loop nested in a mutation loop compiles where its source reads a value bound outside the
/// mutation loop or a binding of its body that reads no mutable variable, and where a filter of a
/// loop with no accumulator that a called function holds reads the mutation loop's element, a
/// constant argument or a value the body computes.
#[rstest]
#[case::a_source_reading_a_value_bound_outside(indoc! {"
    def bump(c: Mut(Int), n: Int):
        c += n
    acc := 0
    v = 2
    for x in [1, 2]:
        for y in [5 for z in [1] if v < 3]:
            out << 0
            bump(&acc, 1)
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<((_0: 1, _1: 0)): 0, `out<<#1(()): 2]")]
#[case::a_called_function_matching_on_the_element(indoc! {"
    def emit(o: Feed(Int), n: Int):
        for y in [1]:
            m = `a(n) if 5 > 4 else `b(6)
            match m:
                case `a(p):
                    o << 0
                case `b(q):
                    v = 0
    acc := 0
    for x in [1, 2]:
        emit(&out, x)
        acc += 1
"}, "[(_0: 0, _1: 0): 0, (_0: 1, _1: 0): 0]")]
#[case::a_called_function_matching_on_a_constant(indoc! {"
    def emit(o: Feed(Int), n: Int):
        for y in [1]:
            m = `a(n) if 5 > 4 else `b(6)
            match m:
                case `a(p):
                    o << 0
                case `b(q):
                    v = 0
    acc := 0
    for g in groupby([1, 2], \\k -> k // 2):
        emit(&out, 1)
        acc += 1
"}, "[(_0: 0, _1: 0): 0, (_0: 1, _1: 0): 0]")]
#[case::a_feeding_loop_whose_source_reads_a_binding_of_the_body(indoc! {"
    acc := 0
    for x in [1, 2]:
        m = x + 1
        for y in [5 for z in [1] if m < 3]:
            out << 0
            acc += 1
    out << acc
"}, "[`out<<((_0: 0, _1: 0)): 0, `out<<#1(()): 1]")]
#[case::a_called_function_filtering_by_a_computed_argument(indoc! {"
    def emit(o: Feed(Int), n: Int):
        for y in [1]:
            if n > 4:
                o << n
    acc := 0
    for g in groupby([1, 2, 3, 5], \\k -> k // 2):
        s = sum(g)
        emit(&out, s)
        acc += 1
"}, "[(_0: 1, _1: 0): 5, (_0: 2, _1: 0): 5]")]
#[case::a_called_function_matching_on_a_computed_argument(indoc! {"
    def emit(o: Feed(Int), n: Int):
        for y in [1]:
            m = `a(n) if n > 2 else `b(6)
            match m:
                case `a(p):
                    o << p
                case `b(q):
                    v = 0
    acc := 0
    for g in groupby([1, 2, 3, 5], \\k -> k // 2):
        s = sum(g)
        emit(&out, s)
        acc += 1
"}, "[(_0: 1, _1: 0): 5, (_0: 2, _1: 0): 5]")]
fn a_nested_loop_reading_what_stands_outside_the_mutation_loop_compiles(
    #[case] code: &str,
    #[case] expected: &str,
) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A loop with no accumulator nested in a mutation loop feeds at each position its filters pass,
/// where a filter, a `match` or the source reads a binding of the mutation loop's body or a
/// mutable variable the mutation loop writes, and a generator yields from one.
#[rstest]
#[case::a_filter_reading_a_binding_of_the_mutation_loop(indoc! {"
    if j > m:
        out << j
"}, "[(_0: 0, _1: 1): 20]")]
#[case::a_filter_reading_a_mutable_variable_the_mutation_loop_writes(indoc! {"
    if j > t:
        out << j
"}, "[(_0: 0, _1: 0): 10, (_0: 0, _1: 1): 20, (_0: 1, _1: 0): 10, (_0: 1, _1: 1): 20]")]
#[case::a_filter_reading_a_binding_of_a_mutable_variable(indoc! {"
    n = t * 10
    if j > n:
        out << j
"}, "[(_0: 0, _1: 1): 20]")]
#[case::a_source_reading_a_binding_of_the_mutation_loop(indoc! {"
    for k in [z for z in [5, 15] if z > m]:
        out << k + j
"}, "[(_0: 0, _1: 0, _2: 1): 25, (_0: 0, _1: 1, _2: 1): 35]")]
#[case::a_match(indoc! {"
    match `some(j):
        case `some(v):
            out << v
        case `none:
            out << 0
"}, "[`out<<((_0: 0, _1: 0)): 10, `out<<((_0: 0, _1: 1)): 20, `out<<((_0: 1, _1: 0)): 10, \
     `out<<((_0: 1, _1: 1)): 20]")]
fn a_loop_with_no_accumulator_in_a_mutation_loop_reads_what_the_mutation_loop_computes(
    #[case] inner: &str,
    #[case] expected: &str,
) {
    let inner: String = inner.lines().map(|l| format!("        {l}\n")).collect();
    let code = formatdoc! {"
        out = test_sink()
        t := 0
        for i in [1, 2]:
            t += i
            m = i * 10
            for j in [10, 20]:
        {inner}"};
    check_sink(&code, expected);
}

/// A generator yields from a loop with no accumulator nested in its mutation loop, each value
/// reading the variable as the mutation loop's iteration left it.
#[test]
fn a_yield_from_a_loop_with_no_accumulator_in_a_mutation_loop() {
    check_sink(
        indoc! {"
            def g(xs):
                t := 0
                for i in xs:
                    t += i
                    for j in [10, 20]:
                        yield j + t
            out = test_sink()
            for y in g([1, 2]):
                out << y
        "},
        "[(_0: 0, _1: 0): 11, (_0: 0, _1: 1): 21, (_0: 1, _1: 0): 13, (_0: 1, _1: 1): 23]",
    );
}

/// A `match` arm that reads the loop's variable and not its payload keeps the positions its tag
/// holds: at `i = 1` the scrutinee is `none`, so only the `none` arm answers. The arm zips the
/// element beside the projected payload, and simplification keeps the projection although the
/// arm reads nothing of it, since the zip inner-joins on it.
#[test]
fn a_match_arm_that_reads_only_the_loop_variable_keeps_its_tag() {
    check_sink(
        indoc! {r"
            out = test_sink()
            for i in [1, 2]:
                scrut = (`some(7) if i > 1 else `none)
                picked = match scrut:
                    case `some(v):
                        i * 2
                    case `none:
                        0
                out << picked
        "},
        "[0, 4]",
    );
}

/// A long nest's stores hold the same state however many enclosing positions it runs: each
/// row's store is reclaimed once its readers release it, and each store's history once it is
/// folded past (`src/interpreter/design-operators.md`, "Reclaiming the changelog"). Over
/// `for y in [1, 2]` inside 5, 10 and 20 enclosing positions, the stores never hold more than
/// 10 values at once. A store that kept its history would hold two more per enclosing position,
/// 17 at the shortest.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_long_nest_holds_the_same_store_state_at_any_length() {
    let held = |n: usize| {
        let code = indoc! {"
                total := 0
                for x in source1():
                    for y in [1, 2]:
                        total += x * y
                total
            "};
        peak_held_values(code, n)
            .get("InductionStore")
            .copied()
            .expect("the nest has stores")
    };
    let short = held(5);
    assert!(
        short <= 10,
        "the stores held {short} values over 5 positions"
    );
    assert_eq!(
        held(10),
        short,
        "10 enclosing positions hold more than 5 do"
    );
    assert_eq!(
        held(20),
        short,
        "20 enclosing positions hold more than 5 do"
    );
}

/// A nest's inner stores hold the same state however many positions its inner loop runs. Each
/// publication of an inner store widens the release of the slot its per-row final read reads
/// through to the positions strictly below every row's frontier
/// (`src/interpreter/design-operators.md`, "Reclaiming the changelog"). Over
/// `for y in [1, …, 𝑛]` inside 5 enclosing positions, with 𝑛 of 5, 10 and 20, the stores and the
/// fan-outs over them hold the same number of values at every length, and the total is right at
/// each. Without that release the fan-outs hold four more values per inner position.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_long_inner_loop_holds_the_same_store_state_at_any_length() {
    let held = |n: usize| {
        let ys = (1..=n)
            .map(|y| y.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let code = formatdoc! {"
                total := 0
                for x in source1():
                    for y in [{ys}]:
                        total += x * y
                total
            "};
        let (peak, result) = peak_held_values_and_result(&code, 5);
        // `source1()` delivers 1 through 5, so the total is (1 + … + 5) · (1 + … + n).
        let expected = 15 * (n * (n + 1) / 2) as i64;
        assert_eq!(
            result,
            Tile::Scalar(ColumnValue::ints(vec![expected])),
            "the total over {n} inner positions"
        );
        let of = |kind: &str| peak.get(kind).copied().unwrap_or_default();
        (of("InductionStore"), of("FanOut"))
    };
    let short = held(5);
    assert_eq!(held(10), short, "10 inner positions hold more than 5 do");
    assert_eq!(held(20), short, "20 inner positions hold more than 5 do");
}

/// A flat loop's stores hold the same state however many positions it runs. Each publication of
/// the store widens the release of the current slot the trailing read reads through to the
/// frontier (`src/interpreter/design-operators.md`, "Reclaiming the changelog"). Over 10, 45 and
/// 90 positions the stores never hold more than 2 values at once.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_flat_loop_holds_the_same_store_state_at_any_length() {
    let held = |n: usize| {
        let code = indoc! {"
                total := 0
                for x in source1():
                    total += x
                total
            "};
        peak_held_values(code, n)
            .get("InductionStore")
            .copied()
            .expect("the loop has a store")
    };
    let short = held(10);
    assert!(
        short <= 2,
        "the stores held {short} values over 10 positions"
    );
    assert_eq!(held(45), short, "45 positions hold more than 10 do");
    assert_eq!(held(90), short, "90 positions hold more than 10 do");
}

/// The planned tree of a nest. The inner loop is a `transact under` the `(enclosing,
/// position)` pair, seeded per enclosing position and read back per enclosing position with
/// `final_read`. A constant inner source is paired with each enclosing position through
/// `strength_over`; a source the outer row holds is the row itself (`over .1`).
///
/// A writer decision fires each write on its gate, and a gate built from literals folds: the
/// nests above write unconditionally and plan to a `` `fired `` write alone, with no filter.
/// The flat loop at the end writes under a gate that varies with the item, so its write keeps
/// a `` `fired `` and an `` `idle `` arm and their filters.
#[rstest]
#[case::a_constant_inner_source(
    indoc! {r#"
        s := 0
        for x in [1, 2]:
            for y in [10, 20]:
                s += y * x
        s
    "#},
    indoc! {r#"
        let s : Int = 0
        in let __hist : {s: (0..2 ⤇ Int)} = transact (s = 0) { [s]⇒[s] over iterate ≫ [1, 2] do let __hist : ((Int, Int) ⇒ {s: (0..2 ⤇ Int)}) = transact under ((Int, Int), 0..2) (s = .0) { [s]⇒[s] over iterate ▷ const ▷ strength_over ≫ (.1 ≫ [10, 20]) ▷ map do (writes: (s: (.1 ≫ .0, (.1 ≫ .1, .0 ≫ .0 ≫ .1) ▷ zip ≫ mul) ▷ zip ≫ add ≫ variant_wrap(`fired)) ▷ zip) ▷ zip }
        in let s : ((Int, Int) ⇒ Int) = __hist ≫ .s ≫ final_read
        in (writes: (s: s ≫ variant_wrap(`fired)) ▷ zip) ▷ zip }
        in let s : Int = __hist.s ▷ final_read
        in s
    "#}
)]
#[case::an_inner_source_the_outer_row_holds(
    indoc! {r#"
        s := 0
        for xs in [[1, 2], [3, 4]]:
            for x in xs:
                s += x
        s
    "#},
    indoc! {r#"
        let s : Int = 0
        in let __hist : {s: (0..2 ⤇ Int)} = transact (s = 0) { [s]⇒[s] over iterate ≫ [[1, 2], [3, 4]] do let __hist : ((Int, (0..2 ⤇ Int)) ⇒ {s: (0..2 ⤇ Int)}) = transact under ((Int, (0..2 ⤇ Int)), 0..2) (s = .0) { [s]⇒[s] over .1 do .1 ≫ (writes: (s: add ≫ variant_wrap(`fired)) ▷ zip) ▷ zip }
        in let s : ((Int, (0..2 ⤇ Int)) ⇒ Int) = __hist ≫ .s ≫ final_read
        in (writes: (s: s ≫ variant_wrap(`fired)) ▷ zip) ▷ zip }
        in let s : Int = __hist.s ▷ final_read
        in s
    "#}
)]
#[case::a_conditional_write(
    indoc! {"
        total := 0
        for n in [1, 2, 3]:
            if n > 1:
                total += n
        total
    "},
    indoc! {"
        let total : Int = 0
        in let __hist : {total: (0..3 ⤇ Int)} = transact (total = 0) { [total]⇒[total] over iterate ≫ [1, 2, 3] do (writes: (total: ((.1, 1 ▷ const) ▷ zip ≫ gt) ▷ filter_values ≫ (((.1, 1 ▷ const) ▷ zip ≫ gt) ▷ filter_values ≫ add ⊔ ((.1, 1 ▷ const) ▷ zip ≫ gt ≫ not_fn) ▷ filter_values ≫ .0) ≫ variant_wrap(`fired) ⊔ ((.1, 1 ▷ const) ▷ zip ≫ gt ≫ not_fn) ▷ filter_values ≫ unit ▷ variant_wrap(`idle) ▷ const) ▷ zip) ▷ zip }
        in let total : Int = __hist.total ▷ final_read
        in total
    "}
)]
fn a_nest_plans_to_a_transact_under_the_enclosing_pair(#[case] code: &str, #[case] expected: &str) {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::symbolic::symbolic;
    let planned = compile_to(
        &cambra::ccl::load::LoadedProgram::test(code),
        Phase::Planning,
    )
    .expect("the nest plans");
    assert_eq!(symbolic(&planned), expected.trim_end());
}

/// A constant operand of a write's guard folds the gate away (`const_fold.rs`, `gate_operand`)
/// and the nest still computes the guarded sum.
#[rstest]
#[case::a_true_operand_of_and("True and n > 1", 5)]
#[case::a_false_operand_of_or("False or n > 1", 5)]
#[case::a_false_operand_of_and("False and n > 1", 0)]
#[case::a_true_operand_of_or("True or n > 1", 6)]
#[case::a_literal_on_the_right_of_and("n > 1 and True", 5)]
#[case::an_absorbing_literal_on_the_right_of_and("n > 1 and False", 0)]
#[case::an_absorbing_literal_on_the_right_of_or("n > 1 or True", 6)]
#[case::a_literal_on_the_right_of_or("n > 1 or False", 5)]
#[case::two_literals("True and False", 0)]
fn a_constant_guard_operand_leaves_the_sum_unchanged(#[case] guard: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {"
            total := 0
            for n in [1, 2, 3]:
                if {guard}:
                    total += n
            total
        "},
        Value::int(expected),
    );
}

// ---------------------------------------------------------------------------
// A transaction beneath a branch of an inner loop's body
// ---------------------------------------------------------------------------
//
// A site in a nested loop runs at the pairs of positions where the branches around it hold, in a
// statement or in an `if` or `match` on an assignment's right-hand side.

/// A transaction under a branch or an arm of an inner loop's body commits at the pairs where its
/// condition holds, whether the `if` or `match` is a statement or a value: `y = 20` alone passes
/// the `if`, at both outer positions, and every pair passes the arm.
#[rstest]
#[case::under_an_if(indoc! {r"
    t: Cell(Int) := 0
    for x in [1, 2]:
        for y in [10, 20]:
            if y > 10:
                with begin():
                    t := t + y
    await_final(t)
"}, 40)]
#[case::under_a_match_arm(indoc! {r"
    t: Cell(Int) := 0
    for x in [1, 2]:
        for y in [10, 20]:
            match `some(y):
                case `some(v):
                    with begin():
                        t := t + v
                case `none:
                    ()
    await_final(t)
"}, 60)]
#[case::under_a_value_position_if(indoc! {r"
    t: Cell(Int) := 0
    cnt := 0
    for x in [1, 2]:
        for y in [10, 20]:
            cnt += 1
            z = if y > 10:
                    with begin():
                        t := t + y
                    1
                else:
                    0
    await_final(t)
"}, 40)]
#[case::under_a_value_position_match_arm(indoc! {r"
    t: Cell(Int) := 0
    cnt := 0
    for x in [1, 2]:
        for y in [10, 20]:
            cnt += 1
            z = match `some(y):
                case `some(v):
                    with begin():
                        t := t + v
                    1
                case `none:
                    0
    await_final(t)
"}, 60)]
fn a_transaction_beneath_a_branch_of_a_nested_loop_commits_where_it_holds(
    #[case] program: &str,
    #[case] expected: i64,
) {
    check_scalar(program, Value::int(expected));
}

/// A single loop whose body holds a transaction under a value-position `if`. Only `y = 20` passes
/// the guard, so `t` ends at 20.
#[test]
fn a_transaction_under_a_value_position_if_of_a_single_loop_runs() {
    check_scalar(
        indoc! {r"
            t: Cell(Int) := 0
            cnt := 0
            for y in [10, 20]:
                cnt += 1
                z = if y > 10:
                        with begin():
                            t := t + y
                        1
                    else:
                        0
            await_final(t)
        "},
        Value::int(20),
    );
}

/// A nested loop in the body of a loop with no accumulator is a statement, so it may stand before
/// the body's other statements, and its feeds are keyed by its own positions under the outer loop's.
#[rstest]
#[case::before_a_feed(
    indoc! {"
        out = test_sink()
        for i in [1, 2]:
            for x in [7, 8]:
                out << x * i
            out << i"},
    "[`out<<((_0: 0, _1: 0)): 7, `out<<((_0: 0, _1: 1)): 8, `out<<((_0: 1, _1: 0)): 14, \
     `out<<((_0: 1, _1: 1)): 16, `out<<#1(0): 1, `out<<#1(1): 2]"
)]
#[case::before_another_loop(
    indoc! {"
        out = test_sink()
        for i in [1, 2]:
            for x in [7, 8]:
                out << x * i
            for y in [1]:
                out << y"},
    "[`out<<((_0: 0, _1: 0)): 7, `out<<((_0: 0, _1: 1)): 8, `out<<((_0: 1, _1: 0)): 14, \
     `out<<((_0: 1, _1: 1)): 16, `out<<#1((_0: 0, _1: 0)): 1, `out<<#1((_0: 1, _1: 0)): 1]"
)]
fn a_nested_loop_before_the_bodys_other_statements(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A loop a function value holds in a loop body, here a call inlined into a comprehension's
/// element, folds where it stands. The writer walk keeps the comprehension whole.
#[rstest]
#[case::a_mutation_loop(
    indoc! {"
        def total(k):
            t := 0
            for hx in [1, 2]:
                t := t + hx * k
            t
        out = test_sink()
        for i in [1, 2]:
            out << sum([total(q + i) for q in [1, 2, 3]])"},
    "[27, 36]"
)]
#[case::a_generator(
    indoc! {"
        def triples(hxs):
            for hx in hxs:
                yield hx * 3
        out = test_sink()
        for i in [1, 2]:
            out << sum([max(triples([1, 2])) + i for q in [1, 2, 3]])"},
    "[21, 24]"
)]
fn a_loop_in_a_comprehension_in_a_loop_body(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A generator called in a `match` arm in a loop body. Its loop is bound ahead of the arm's
/// value, on the arm's statement spine.
#[test]
fn a_generator_called_in_a_match_arm_in_a_loop_body() {
    check_sink(
        indoc! {"
            def triples(hxs):
                for hx in hxs:
                    yield hx * 3
            out = test_sink()
            for i in [1, 2]:
                scrut = `some(7)
                picked = match scrut:
                    case `some(v):
                        max(triples([1, 2])) + v * i
                    case `none:
                        0
                out << picked"},
        "[13, 20]",
    );
}

/// A mutation loop run once per element of a group under a loop: in the group's own element, in a
/// key that reads the loop's variable, and in the collection grouped.
#[rstest]
#[case::in_the_element(indoc! {"
    def total(k):
        t := 0
        for hx in [1, 2]:
            t := t + hx * k
        t
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum([total(e * i) for e in g]) for g in groupby([1, 1, 2], \\e -> e)])"}, "[12, 24]")]
#[case::in_a_key_reading_the_loop_variable(indoc! {"
    def total(k):
        t := 0
        for hx in [1, 2]:
            t := t + hx * k
        t
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum(g) for g in groupby([1, 1, 2], \\e -> total(e) * i)])"}, "[4, 4]")]
#[case::in_the_collection_grouped(indoc! {"
    def total(k):
        t := 0
        for hx in [1, 2]:
            t := t + hx * k
        t
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum(g) for g in groupby([total(i) * e for e in [1, 1, 2]], \\x -> x)])"}, "[12, 24]")]
fn a_store_per_element_of_a_group_under_a_loop(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A mutation loop run once per element three collections deep, reading the outermost element.
/// Its fan-out's consumers release every element beneath an outer element in pieces qualified by
/// different rows, which name that outer element whole only together.
#[rstest]
#[case::in_a_comprehension(indoc! {"
    def total(k):
        t := 0
        for hx in [1, 2]:
            t := t + hx * k
        t
    out = test_sink()
    out << sum([sum([sum([total(e * i) for e in [1, 2]]) for k in [1, 2]]) for i in [1, 2]])"},
    "[(): 54]")]
#[case::under_a_loop(indoc! {"
    def total(k):
        t := 0
        for hx in [1, 2]:
            t := t + hx * k
        t
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum([total(e * i) for e in [1, 2]]) for k in [1, 2]])"}, "[18, 36]")]
fn a_store_three_collections_deep_reading_the_outermost_element(
    #[case] code: &str,
    #[case] expected: &str,
) {
    check_sink(code, expected);
}

/// A mutation loop a loop's body calls inside a comprehension, once per element: the call's loop
/// stands in the comprehension's function value, which folds where it stands, apart from the
/// writer walk over the outer loop's body.
#[test]
fn a_mutation_loop_called_in_a_comprehension_under_a_loop() {
    check_sink(
        indoc! {"
            def total(k):
                t := 0
                for hx in [1, 2]:
                    t := t + hx * k
                t
            out = test_sink()
            for i in [1, 2]:
                out << sum([total(e) * i for e in [1, 1, 2]])"},
        "[12, 24]",
    );
}
