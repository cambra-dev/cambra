//! Conditionals: value-selecting `Case` compilation via the literal
//! union-of-restricts forms (the C-form and the data-typed gate fan-out).
//!
//! See `src/ccl/design/mutability.md`, "Value-selecting `Case` and conditional induction writes".

use std::time::Duration;

use cambra::interpreter::{ColumnValue, Tile, Value};
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;

// BUG: the right operand need not be defined once the left fixes the result.
// These programs must return the given Bool without evaluating division by zero.
// The current pipeline instead panics in the runtime arithmetic kernel. Remove
// `should_panic` when selection is preserved through Boolean lowering and evaluation.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::and_literal("False and (1 // 0 > 0)", false)]
#[case::or_literal("True or (1 // 0 > 0)", true)]
#[case::and_computed(indoc! {"
    n: Int = 0
    n != 0 and (1 // n > 0)"}, false)]
#[case::or_computed(indoc! {"
    n: Int = 0
    n == 0 or (1 // n > 0)"}, true)]
#[case::and_chain("True and False and (1 // 0 > 0)", false)]
#[case::or_chain("False or True or (1 // 0 > 0)", true)]
#[should_panic(expected = "attempt to divide by zero")]
fn bug_boolean_unselected_operand_definedness(#[case] code: &str, #[case] expected: bool) {
    check_scalar(code, Value::Bool(expected));
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::and_literal("(1 // 0 > 0) if False else False", false)]
#[case::or_literal("True if True else (1 // 0 > 0)", true)]
#[case::and_computed(indoc! {"
    n: Int = 0
    (1 // n > 0) if n != 0 else False"}, false)]
#[case::or_computed(indoc! {"
    n: Int = 0
    True if n == 0 else (1 // n > 0)"}, true)]
fn boolean_definedness_ternary_control(#[case] code: &str, #[case] expected: bool) {
    check_scalar(code, Value::Bool(expected));
}

/// Extract the codomain integers of a (possibly `Union`-domain) collection
/// result tile, sorted. A conditional-collection result is a tagged union whose
/// single non-empty variant carries the selected arm's elements.
fn codomain_ints(tile: &Tile) -> Vec<i64> {
    let Tile::DataFunction { codomain, .. } = tile else {
        panic!("expected a DataFunction tile, got {tile:?}");
    };
    let Tile::Scalar(ColumnValue::Ints(v)) = codomain.as_ref() else {
        panic!("expected an Ints scalar codomain, got {codomain:?}");
    };
    let mut v = v.as_small().unwrap().to_vec();
    v.sort_unstable();
    v
}

// ---------------------------------------------------------------------------
// Scalar / compute value selection — the C-form
//
// `x = e₁ if p else e₂` compiles to a union of gated one-shot lifts over the
// `UIntRange(1)` driver, extracted by `final_or_default`. The gates partition
// the driver by first-match (`πᵢ = gᵢ ∧ ¬⋁ⱼ<ᵢ gⱼ`), so exactly one arm's
// element survives.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Basic ternary, both branches.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        1 if c else 2"#},
    Value::int(1)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        1 if c else 2"#},
    Value::int(2)
)]
// Guard is a computed comparison, not a bare variable.
#[case(
    indoc::indoc! {r#"

        a: Int = 1
        b: Int = 2
        10 if a < b else 20"#},
    Value::int(10)
)]
#[case(
    indoc::indoc! {r#"

        a: Int = 5
        b: Int = 2
        10 if a < b else 20"#},
    Value::int(20)
)]
// The selected value is itself a computed expression over outer bindings.
#[case(
    indoc::indoc! {r#"

        a: Int = 5
        c: Bool = True
        a * 2 if c else a - 1"#},
    Value::int(10)
)]
#[case(
    indoc::indoc! {r#"

        a: Int = 5
        c: Bool = False
        a * 2 if c else a - 1"#},
    Value::int(4)
)]
// `elif` chain — first matching guard wins.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        100 if n == 1 else 200 if n == 2 else 300"#},
    Value::int(100)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        100 if n == 1 else 200 if n == 2 else 300"#},
    Value::int(200)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 9
        100 if n == 1 else 200 if n == 2 else 300"#},
    Value::int(300)
)]
// Ternary in an arithmetic context — the whole `Case` is a scalar `V`.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        (1 if c else 2) + 10"#},
    Value::int(11)
)]
// Nested ternary in an arm.
#[case(
    indoc::indoc! {r#"

        a: Int = 1
        b: Int = 1
        (100 if b == 1 else 101) if a == 1 else 200"#},
    Value::int(100)
)]
#[case(
    indoc::indoc! {r#"

        a: Int = 1
        b: Int = 9
        (100 if b == 1 else 101) if a == 1 else 200"#},
    Value::int(101)
)]
#[case(
    indoc::indoc! {r#"

        a: Int = 9
        b: Int = 1
        (100 if b == 1 else 101) if a == 1 else 200"#},
    Value::int(200)
)]
// Degenerate constant guard folds to the first arm.
#[case("7 if True else 8", Value::int(7))]
// String and bool arms — the C-form is value-agnostic.
#[case(indoc::indoc! {r#"

    c: Bool = False
    "yes" if c else "no""#}, Value::String("no".into()))]
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        False if c else True"#},
    Value::Bool(false)
)]
fn test_value_ternary_scalar(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A block `if` on the right of an assignment binds the block's value, and that
// value is the same `Case` the ternary in the same position builds
// (`docs/chl-spec.md`, "4.3 Assignment forms"). What is worth pinning end to
// end is that a *branch* is a full block: its own bindings, then its value.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc! {"
        a: Int = 1
        x = if a == 1:
                100
            else:
                200
        x"},
    Value::int(100)
)]
// The `elif` chain is one choice, and the last guard wins nothing the earlier
// ones already took.
#[case(
    indoc! {"
        a: Int = 5
        x = if a > 10:
                1
            elif a > 3:
                2
            else:
                3
        x"},
    Value::int(2)
)]
// A branch binds before it yields.
#[case(
    indoc! {"
        a: Int = 4
        x = if a > 3:
                d = a * 2
                d + 1
            else:
                0
        x"},
    Value::int(9)
)]
// The value feeds an ordinary expression after the block: the `BlockValueDedent` ends the
// statement, and `x` is in scope from there.
#[case(
    indoc! {"
        a: Int = 2
        x = if a == 2:
                10
            else:
                20
        x + 5"},
    Value::int(15)
)]
fn test_block_if_as_an_assigned_value(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// The block belongs to the statement, so `elif` and `else` return to the
// statement's column. The `if` keyword sits further right, after the target and
// the `=`, and that column is not an indentation level — aligning the chain to
// it is a lex error. `docs/chl-spec.md`, "4.3 Assignment forms" spells the
// accepted form, and this pins it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_block_if_chain_aligns_with_the_statement() {
    check_scalar(
        indoc! {r#"
            score = 95
            label = if score > 90:
                    "high"
                elif score > 50:
                    "mid"
                else:
                    "low"
            label"#},
        Value::String("high".into()),
    );
}

// An `if` is an expression wherever it stands, and a missing `else` is a branch whose value is
// `()` (`docs/chl-spec.md`, "4.5 `if` / `elif` / `else`"). The branches join even when nothing
// reads the `if`'s value, so a branch ending in `2` meets the missing `else`'s `()`: at a module's
// top level, in a loop body, and in a `with begin():` block.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::at_top_level(indoc! {"
    out: Feed(_)
    if 1 > 0:
        out << 1
        2
    out << 1
    sum(out)
"})]
#[case::in_a_loop_body(indoc! {"
    out: Feed(_)
    for x in [1, 2]:
        if x > 1:
            out << x
            2
    sum(out)
"})]
#[case::in_a_transaction(indoc! {"
    b: Cell(Int) := 0
    for i in [1, 2]:
        with begin():
            if i > 1:
                b := b + i
                2
    await_final(b)
"})]
fn a_discarded_ifs_branches_still_join(#[case] code: &str) {
    check_compile_error(code, "The values that meet here have no common type");
}

// The off-path arm is **not evaluated**: a guard-protected partial expression
// (`//` by a value the guard proves non-zero) must not fault on the path its
// guard excludes. The scalar C-form lifts each arm over a gated `Units(1)`
// driver, and `MapResultToConst` skips a false-gate arm's value entirely — so
// `10 // b` is never computed when `b == 0`. (Before the laziness fix this
// panicked with "attempt to divide by zero".)
#[rstest]
#[timeout(Duration::from_secs(10))]
// Off-path partial arm: guard false → the `10 // b` arm is skipped, not faulted.
#[case(
    indoc::indoc! {r#"

        b: Int = 0
        0 if b == 0 else 10 // b"#},
    Value::int(0)
)]
// On-path partial arm still evaluates normally.
#[case(
    indoc::indoc! {r#"

        b: Int = 2
        10 // b if b != 0 else 0"#},
    Value::int(5)
)]
// Guard true selects the safe arm; the partial `else` is skipped.
#[case(
    indoc::indoc! {r#"

        b: Int = 0
        99 if b == 0 else 10 // b"#},
    Value::int(99)
)]
// The partial arm is the (excluded) `else` of an explicit guard.
#[case(
    indoc::indoc! {r#"

        b: Int = 0
        10 // b if b != 0 else 42"#},
    Value::int(42)
)]
fn test_value_ternary_skips_partial_off_path_arm(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Data-collection value selection — the gate fan-out
//
// `zs = xs if c else ys` compiles to `⧺ᵢ (xsᵢ | π̂ᵢ)`: each arm's whole
// collection restricted by its constant gate, unioned. The result is the Σ the
// type system gave the `Case`; exactly one gated arm is non-empty, so consuming
// the union (here via `sum`) sees just that arm's elements.
//
// The union's tagged-`Variant` domain reconciles against the Σ by
// Σ-width (distinct domains → the compiled partition realizes the whole
// Σ; same-domain collapse → it subtypes the collapsed plain data fun).
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Distinct-domain arms — the `Case` types as a Σ; `sum`'s kind variable pins to it.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(6)
)]
// Same-domain boxed arms are realized; their one-candidate Σ remains on the assertion.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([1, 2]) if c else box([3, 4]))"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum(box([1, 2]) if c else box([3, 4]))"#},
    Value::int(7)
)]
// Guard is a computed comparison.
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        sum(box([10, 20]) if n == 1 else box([1, 2, 3, 4]))"#},
    Value::int(10)
)]
// `elif` over collections — first matching arm's collection wins.
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        sum(box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3]))"#},
    Value::int(4)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 3
        sum(box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3]))"#},
    Value::int(9)
)]
// **Repeated domain across branches.** `[1]` and `[2]` share domain `0..1`, so
// the Σ has *two* candidates (`[0..1, 0..2]`) but the fan-out has *three*
// legs. This is why leg↔candidate is a **surjection**: two legs realize the
// shared `0..1` candidate, their gates partitioning "branch a or b was taken".
// A rule demanding one leg per candidate would reject it.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        sum(box([1]) if n == 1 else box([2]) if n == 2 else box([3, 3]))"#},
    Value::int(1)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        sum(box([1]) if n == 1 else box([2]) if n == 2 else box([3, 3]))"#},
    Value::int(2)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 9
        sum(box([1]) if n == 1 else box([2]) if n == 2 else box([3, 3]))"#},
    Value::int(6)
)]
fn test_value_case_collection_sum(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Arms whose domains share a **base** but differ by a refinement: a filtered
/// comprehension beside an unfiltered collection over the same range. The Σ is
/// `Σ (𝐷 : [{[0,2]|p}, [0,2]]). 𝐷` — two candidates, one base, distinguished by nothing
/// but their refinements.
///
/// That is what makes these the cases where a *deep* refinement strip is
/// indistinguishable from the right answer at the type level and catastrophic at the
/// value level: both candidates strip to `[0,2]`, so realization still builds two legs
/// over two apparently-fine domains — and the filtered leg silently iterates all three
/// elements, because the filter it lost was the only thing that was going to become a
/// `Restrict`. The wrong answer is the *unfiltered* sum, which is why the expected values
/// here differ by exactly the elements a missing filter would readmit.
///
/// Both branch orders are pinned: with a shared base, an asymmetry between the two is the
/// signature of a rule that reads the candidates positionally.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Filtered arm first (`c` true → the filtered arm, `[2, 3]`).
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([x for x in [1, 2, 3] if x > 1]) if c else box([1, 2, 3]))"#},
    Value::int(5)
)]
// The same program with the arms swapped (`c` true → the unfiltered arm).
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([1, 2, 3]) if c else box([x for x in [1, 2, 3] if x > 1]))"#},
    Value::int(6)
)]
// Off-path selection through the shared base: `c` false takes the second arm.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum(box([x for x in [1, 2, 3] if x > 1]) if c else box([1, 2, 3]))"#},
    Value::int(6)
)]
// Both arms filtered, by *different* predicates — two distinct refined
// candidates over one base, so neither leg subtypes the other's candidate.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([x for x in [1,2,3] if x > 1]) if c else box([y for y in [1,2,3] if y > 2]))"#},
    Value::int(5)
)]
fn test_value_case_arms_sharing_a_domain_base(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Arms holding boxed collections as values. Realization erases only the `box`es that introduce
/// an arm's keys, and a value keeps its `box` and its sum, which the site's value type states
/// (`src/ccl/design/type-inference.md`, "Which `Case` a site realizes, and what a leg
/// instantiates").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::values_of_different_lengths(
    indoc! {r#"
        def pick(c: Bool):
            if c:
                box([box([1])])
            else:
                box([box([1, 2]), box([3])])
        sum([sum(v) for v in pick(1 == 2)])"#},
    6
)]
#[case::values_of_one_length(
    indoc! {r#"
        def pick(c: Bool):
            if c:
                box([box([1])])
            else:
                box([box([2]), box([3])])
        sum([sum(v) for v in pick(1 == 2)])"#},
    5
)]
#[case::values_from_const(
    indoc! {r#"
        c: Bool = True
        sum([sum(v) for v in (box([box([1]) for x in [1, 2]]) if c else box([box([1, 2]) for x in [1]]))])"#},
    2
)]
#[case::arms_looked_up_in_maps(
    "sum(map([1: box([1])])[1]! if 1 == 1 else map([1: box([1, 2])])[1]!)",
    1
)]
fn arms_holding_boxed_collections(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

// A conditional collection used directly as the program result: the tagged
// union tile carries exactly the selected arm (the other variant is empty).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_value_case_collection_result() {
    // `True` arm: the surviving variant holds `[1, 2]`.
    let result = run_pipeline(indoc::indoc! {r#"

            c: Bool = True
            box([1, 2]) if c else box([1, 2, 3])"#});
    assert_eq!(codomain_ints(&result), vec![1, 2]);
    // `False` arm: the surviving variant holds `[1, 2, 3]`.
    let result = run_pipeline(indoc::indoc! {r#"

            c: Bool = False
            box([1, 2]) if c else box([1, 2, 3])"#});
    assert_eq!(codomain_ints(&result), vec![1, 2, 3]);
}

// Same-domain arms as a program result: the Σ collapses to a plain data
// function, not a Σ, but the runtime still selects the right arm. This pins the
// tile shape of the collapse, which the `sum` cases above only exercise through
// an aggregate.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_value_case_same_domain_collection_result() {
    let result = run_pipeline(indoc::indoc! {r#"

            c: Bool = True
            [1, 2] if c else [3, 4]"#});
    assert_eq!(codomain_ints(&result), vec![1, 2]);
    let result = run_pipeline(indoc::indoc! {r#"

            c: Bool = False
            [1, 2] if c else [3, 4]"#});
    assert_eq!(codomain_ints(&result), vec![3, 4]);
}

/// A `match` arm that reads nothing of its scrutinee is broadcast whole, and a filtered
/// collection it binds is iterated there as at the program's top level.
#[rstest]
#[case::the_arm_taken(indoc! {"
    t := 0
    for i in [1, 2]:
        t := t + i
    o = `some(t) if t > 2 else `none
    y = match o:
        case `some(v):
            xs = [x for x in [1, 2, 4] if x > 1]
            sum(xs)
        case `none:
            0
    y
"}, 6)]
#[case::the_other_arm(indoc! {"
    t := 0
    for i in [1, 2]:
        t := t + i
    o = `some(t) if t > 5 else `none
    y = match o:
        case `some(v):
            xs = [x for x in [1, 2, 4] if x > 1]
            sum(xs)
        case `none:
            0
    y
"}, 0)]
fn a_filtered_collection_bound_in_a_closed_arm(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A conditional collection whose condition reads the row: each row takes its own arm. Lambda
/// elimination fans the rows out by the arms' gates, and each leg broadcasts its arm; boxed
/// arms keep their `box`, since the union's codomain binds a witness per row
/// (`src/ccl/design/collections.md`, "A conditional chosen per row").
#[rstest]
#[case::same_domain_arms_in_a_loop(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum([1, 2] if i > 1 else [3, 4])
"#}, "[7, 3]")]
#[case::boxed_arms_in_a_loop(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum(box([1, 2]) if i > 1 else box([3, 4, 5]))
"#}, "[12, 3]")]
#[case::boxed_arms_as_a_comprehension_element(indoc! {r#"
    out = test_sink()
    out << [(box([1, 2]) if x > 1 else box([3])) for x in [1, 2]]
"#}, "[(): [[3], [1, 2]]]")]
#[case::same_domain_arms_in_a_comprehension(indoc! {r#"
    out = test_sink()
    out << [sum([1, 2] if x > 1 else [3, 4]) for x in [1, 2]]
"#}, "[(): [7, 3]]")]
#[case::an_elif_chain(indoc! {r#"
    out = test_sink()
    for i in [1, 2, 3]:
        out << sum(box([1]) if i == 1 else box([2, 2]) if i == 2 else box([3, 3, 3]))
"#}, "[1, 4, 9]")]
#[case::into_an_accumulator(indoc! {r#"
    acc := 0
    for i in [1, 2]:
        acc := acc + sum(box([1, 2]) if i > 1 else box([3, 4, 5]))
    out = test_sink()
    out << acc
"#}, "[(): 15]")]
#[case::iterated_by_a_comprehension(indoc! {r#"
    out = test_sink()
    out << [sum([y * 10 for y in (box([1, 2]) if x > 1 else box([3]))]) for x in [1, 2]]
"#}, "[(): [30, 30]]")]
// A filter's predicate is planned as a lifted term, so a conditional in it reads the row the
// same way.
#[case::in_a_filter_reading_the_loop(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum([x for x in [1, 2, 3, 4, 5, 6, 7, 8] if x > sum(box([1, 2]) if i > 1 else box([3, 4, 5]))])
"#}, "[0, 30]")]
// A boxed arm built by a comprehension reading the row: the leg ends in the comprehension's
// chain, `… ≫ map ≫ box`.
#[case::a_boxed_arm_reading_the_row_through_a_comprehension(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum(box([z * i for z in [1, 2]]) if i > 1 else box([7]))
"#}, "[7, 6]")]
#[case::in_a_filter_reading_the_element(indoc! {r#"
    out = test_sink()
    out << sum([x for x in [1, 2, 3, 4, 5, 6, 7, 8] if x > sum([1, 2] if x > 4 else [3, 4])])
"#}, "[(): 26]")]
fn a_conditional_chosen_per_row(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

// Consuming a conditional collection through a comprehension
// (`[f(x) for x in (xs if c else ys)]`) is exercised below by
// `test_comprehension_over_conditional`.

// ---------------------------------------------------------------------------
// Source-less conditional feeds
//
// `if c: d << v1 else: d << v2` (outside any loop) has no iteration source, so
// each feeding arm becomes a gated one-shot lift `λ __unused : {Unit | π̂ᵢ} → vᵢ`
// over the `Unit` driver. The channel union publishes exactly the selected arm's
// value (empty when no arm fires — a naturally-partial feed). A read of the feed
// surfaces the channel.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// if/else — the selected arm's value is fed.
#[case(indoc::indoc! {r#"

    c: Bool = True
    x: Feed(_)
    if c:
        x << 1
    else:
        x << 2
    x"#}, vec![1])]
#[case(indoc::indoc! {r#"

    c: Bool = False
    x: Feed(_)
    if c:
        x << 1
    else:
        x << 2
    x"#}, vec![2])]
// elif — first matching arm's value.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        x: Feed(_)
        if n == 1:
            x << 10
        elif n == 2:
            x << 20
        else:
            x << 30
        x"#},
    vec![10]
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        x: Feed(_)
        if n == 1:
            x << 10
        elif n == 2:
            x << 20
        else:
            x << 30
        x"#},
    vec![20]
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 9
        x: Feed(_)
        if n == 1:
            x << 10
        elif n == 2:
            x << 20
        else:
            x << 30
        x"#},
    vec![30]
)]
fn test_conditional_feed(#[case] code: &str, #[case] expected: Vec<i64>) {
    assert_eq!(codomain_ints(&run_pipeline(code)), expected);
}

// Off-path laziness for the source-less feed: each arm is a gated one-shot lift
// over the `Unit` driver, so only the fired arm's value is pulled — a
// guard-protected partial op in the *unfired* arm is never evaluated. `100 // n`
// must not fault at n = 0. (A non-lazy fan-out would divide by zero here.)
//
// Note: this laziness holds for the source-less feed (and the scalar C-form)
// because each arm is a distinct gated one-shot lift. It does NOT extend to a
// partial op inside a *filtered comprehension* body (`[100 // x for x in xs if
// x != 0]`), where the filter is a logical delete and the map still evaluates
// the deleted positions — a pre-existing limitation independent of conditionals.
#[rstest]
#[timeout(Duration::from_secs(10))]
// n=0 → else fires (42); the `100 // n` arm is not pulled.
#[case(indoc::indoc! {r#"

    n: Int = 0
    x: Feed(_)
    if n != 0:
        x << 100 // n
    else:
        x << 42
    x"#}, vec![42])]
// n=5 → the partial arm fires and evaluates normally (100 // 5 = 20).
#[case(indoc::indoc! {r#"

    n: Int = 5
    x: Feed(_)
    if n != 0:
        x << 100 // n
    else:
        x << 42
    x"#}, vec![20])]
fn test_conditional_feed_skips_partial_off_path_arm(
    #[case] code: &str,
    #[case] expected: Vec<i64>,
) {
    assert_eq!(codomain_ints(&run_pipeline(code)), expected);
}

// NOTE: a *source-less no-else* conditional feed (`if c: d << v`, a naturally
// partial feed) is blocked earlier, at lowering — a bare `if` with no `else` is
// rejected as a value-returning expression before channelize sees it. The source-less-feed path handles
// the feed extraction once lowering admits the shape; the if/else and elif forms
// above exercise it. Inside a loop a feeding `match` is admitted by the per-arm
// refined-source channels the fan-out builds, and one such `Case` feeding two deferred
// collections is two of those channels (`two_defers_fed_from_complementary_match_arms` in
// `feeds_cases`).

// A feeding `match` arm outside any loop contributes `(λ _ : Unit → s) ≫
// variant_project(𝑡) ≫ (λ x → v)`: the scrutinee as a one-row collection, restricted to
// the rows carrying the arm's tag, so the arm's value is fed exactly when the scrutinee
// carries its tag. A `case _` arm is the gated one-shot lift, on the complement of the tags
// before it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::first_arm(indoc! {"
    o: Feed(_)
    m = `a(2)
    match m:
        case `a(n):
            o << n
        case `b(k):
            o << k * 10
    sum(o)
"}, Value::int(2))]
#[case::second_arm(indoc! {"
    o: Feed(_)
    m = `b(3)
    match m:
        case `a(n):
            o << n
        case `b(k):
            o << k * 10
    sum(o)
"}, Value::int(30))]
// The arm that does not feed this collection feeds another one.
#[case::other_collection_in_the_taken_arm(indoc! {"
    o: Feed(_)
    q: Feed(_)
    o << 1
    m = `b(3)
    match m:
        case `a(n):
            o << n
        case `b(k):
            q << k
    sum(o) + 10 * sum(q)
"}, Value::int(31))]
#[case::scrutinee_computed(indoc! {"
    o: Feed(_)
    def g(x):
        `a(x) if x > 5 else `b(x)
    match g(3):
        case `a(n):
            o << n
        case `b(k):
            o << k * 10
    sum(o)
"}, Value::int(30))]
// A `let` inside the arm is copied into the contribution that reads it.
#[case::arm_local_binding_and_two_feeds(indoc! {"
    o: Feed(_)
    m = `a(2)
    match m:
        case `a(n):
            y = n + 1
            o << y
            o << y * 100
        case _:
            o << 0
    sum(o)
"}, Value::int(303))]
#[case::in_a_def_called_twice(indoc! {"
    o: Feed(_)
    def f(m, o: Feed(_)):
        match m:
            case `a(n):
                o << n
            case `b(k):
                o << k * 10
    f(`a(4), &o)
    f(`b(5), &o)
    sum(o)
"}, Value::int(54))]
#[case::default_arm_taken(indoc! {"
    o: Feed(_)
    m = `c(7)
    match m:
        case `a(n):
            o << n
        case _:
            o << 100
    sum(o)
"}, Value::int(100))]
#[case::default_arm_skipped(indoc! {"
    o: Feed(_)
    m = `a(7)
    match m:
        case `a(n):
            o << n
        case _:
            o << 100
    sum(o)
"}, Value::int(7))]
#[case::match_value_used(indoc! {"
    o: Feed(_)
    m = `b(3)
    r = match m:
        case `a(n):
            o << n
            n
        case `b(k):
            o << k * 10
            k + 1
    r + sum(o)
"}, Value::int(34))]
#[case::loop_in_an_arm(indoc! {"
    o: Feed(_)
    m = `a(3)
    match m:
        case `a(n):
            for i in [1, 2]:
                o << i * n
            o << 0
        case `b(k):
            o << k
    sum(o)
"}, Value::int(9))]
#[case::two_collections(indoc! {"
    good: Feed(_)
    bad: Feed(_)
    m = `b(3)
    match m:
        case `a(n):
            good << n
        case `b(k):
            bad << k
    sum(good) * 10 + sum(bad)
"}, Value::int(3))]
#[case::tag_without_payload(indoc! {"
    o: Feed(_)
    def f(m, o: Feed(_)):
        match m:
            case `none:
                o << 1
            case `some(k):
                o << k
    f(`none, &o)
    f(`some(5), &o)
    sum(o)
"}, Value::int(6))]
#[case::default_arm_of_a_nested_match(indoc! {"
    o: Feed(_)
    m = `a(`c(4))
    match m:
        case `a(inner):
            match inner:
                case `b(y):
                    o << y * 10
                case _:
                    o << 7
        case `z(k):
            o << 1000
    sum(o)
"}, Value::int(7))]
#[case::named_arm_of_a_nested_match(indoc! {"
    o: Feed(_)
    m = `a(`b(4))
    match m:
        case `a(inner):
            match inner:
                case `b(y):
                    o << y * 10
                case _:
                    o << 7
        case `z(k):
            o << 1000
    sum(o)
"}, Value::int(40))]
fn feed_from_a_match_arm(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A branch keeps the positions of its scope where its guard holds and adds no key level
// (`src/ccl/design/lowering.md`, "The `channelize` step (feed channelization)"). A feed in a loop
// in an arm is keyed by its loops alone: at the top level, which has the one position `()`, under
// a nested `match`, and in a loop body.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::loop_in_an_if(indoc! {"
    out = test_sink()
    if 1 > 0:
        for x in [7, 8]:
            out << x
    out << 0"}, "[`out<<(0): 7, `out<<(1): 8, `out<<#1(()): 0]")]
#[case::loop_in_a_match_arm(indoc! {"
    out = test_sink()
    m = `a(1) if 1 > 0 else `b(2)
    match m:
        case `a(p):
            for x in [7, 8]:
                out << x
        case `b(q):
            out << q
    out << 0"}, "[`out<<(0): 7, `out<<(1): 8, `out<<#2(()): 0]")]
#[case::loop_in_a_nested_match_arm(indoc! {"
    out = test_sink()
    w = `c(3) if 1 > 0 else `d(4)
    m = `a(w) if 1 > 0 else `b(0)
    match m:
        case `a(inner):
            match inner:
                case `c(n):
                    for x in [7, 8]:
                        out << x + n
                case `d(_):
                    out << 1
        case `b(k):
            out << k
    out << 0"}, "[`out<<(0): 10, `out<<(1): 11, `out<<#3(()): 0]")]
#[case::nested_match_in_a_loop(indoc! {"
    out = test_sink()
    for i in [0, 1, 2]:
        w = `c(i) if i > 0 else `d(i)
        m = `a(w) if i < 2 else `b(i)
        match m:
            case `a(inner):
                match inner:
                    case `c(n):
                        for x in [7, 8]:
                            out << x * n
                    case `d(_):
                        out << 1
            case `b(k):
                out << k"},
    "[`out<<((_0: 1, _1: 0)): 7, `out<<((_0: 1, _1: 1)): 8, `out<<#1(0): 1, `out<<#2(2): 2]"
)]
#[case::loop_in_an_if_in_a_loop(indoc! {"
    out = test_sink()
    for i in [1, 2]:
        if i > 1:
            for x in [7, 8]:
                out << x * i"}, "[(_0: 1, _1: 0): 14, (_0: 1, _1: 1): 16]")]
#[case::loop_in_a_match_arm_in_a_loop(indoc! {"
    out = test_sink()
    for i in [1, 2, 3]:
        v = `a(i * 10) if i != 2 else `b(i)
        match v:
            case `a(n):
                out << n
            case `b(k):
                for x in [1, 2]:
                    out << k + x"},
    "[`out<<(0): 10, `out<<(2): 30, `out<<#1((_0: 1, _1: 0)): 3, `out<<#1((_0: 1, _1: 1)): 4]"
)]
// The condition reads a value an expression-position branch chose.
#[case::if_on_a_chosen_value(indoc! {"
    out = test_sink()
    n = 5 if 1 > 0 else 6
    if n > 2:
        out << n
    out << 0"}, "[`out<<(()): 5, `out<<#1(()): 0]")]
fn a_branch_adds_no_key_level(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

// A branch whose arms feed, under a condition that reads a map lookup. The map is a group-by
// planning rewrites, and the channel's type reads the lookup, so the program's type holds the
// map's definition: the check after planning reads the rewritten group-by back as the one the
// type holds.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_match_on_the_lookup(
    indoc! {r#"
        out = test_sink()
        m = map(["a": 1])
        match m["a"]:
            case Option::some(v):
                out << v
            case Option::none:
                out << 0"#},
    "[`out<<(()): 1]"
)]
#[case::an_if_reading_the_lookup(
    indoc! {r#"
        out = test_sink()
        m = map(["a": 1])
        if m["a"] == Option::some(1):
            out << 1
        else:
            out << 0"#},
    "[`out<<(()): 1]"
)]
#[case::a_match_in_a_loop(
    indoc! {r#"
        out = test_sink()
        m = map(["a": 1])
        for i in [1, 2]:
            match m["a"]:
                case Option::some(v):
                    out << v + i
                case Option::none:
                    out << 0"#},
    "[`out<<(0): 2, `out<<(1): 3]"
)]
#[case::an_if_in_a_loop(
    indoc! {r#"
        out = test_sink()
        m = map(["a": 1])
        for i in [1, 2]:
            if m["a"] == Option::some(1):
                out << i"#},
    "[1, 2]"
)]
fn a_feeding_branch_on_a_map_lookup(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

// An arm binds the result of a call that feeds, then feeds it: the `let`'s bound value feeds
// the defer, and the arm's later feed reads the binding.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::in_a_loop_body(
    indoc! {"
        def emit(o: Feed(Int), n: Int):
            o << n
            n
        out: Feed(Int)
        for i in [1, 2]:
            if i > 1:
                r = emit(&out, i)
                out << r
            else:
                out << 0
        sum(out)"},
    4
)]
#[case::at_the_top_level(
    indoc! {"
        def emit(o: Feed(Int), n: Int):
            o << n
            n
        out: Feed(Int)
        i = 3
        if i > 1:
            r = emit(&out, i)
            out << r
        else:
            out << 0
        out << 1
        sum(out)"},
    7
)]
fn an_arm_binding_a_call_that_feeds(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

// A statement `match` arm's statements run where its guard holds, and they read its payload only
// there. Each arm holds an `if` with no `else`, a nested `match`, a loop that writes, a loop over
// a comprehension filtered on the payload, or a call to a function whose loop is a `groupby`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::if_with_no_else_in_an_arm(indoc! {"
    out = test_sink()
    m = `a(8) if 0 > 7 else `b(7)
    match m:
        case `a(p):
            if p > 3:
                out << p
        case `b(q):
            out << q
    out << 0"}, "[`out<<#1(()): 7, `out<<#2(()): 0]")]
#[case::untaken_arm_s_loop_writes(indoc! {"
    out = test_sink()
    acc := 0
    m = `a(8 // 1) if acc > 2 else `b(acc - 9)
    match m:
        case `a(p):
            ()
        case `b(q):
            for x in []:
                acc += 0
    out << 0"}, "[(): 0]")]
#[case::nested_match_in_a_pass_arm_s_sibling(indoc! {"
    out = test_sink()
    m = `a(3 + 1) if 9 == 3 else `b(3 - 0)
    match m:
        case `a(p):
            ()
        case `b(_):
            inner = `a(0 - 1) if 2 > 5 else `b(5 // 2)
            match inner:
                case `a(r):
                    out << 0
                case `b(_):
                    v = 0
    out << 0"}, "[`out<<#1(()): 0]")]
#[case::nested_match_reads_the_outer_payload(indoc! {"
    out = test_sink()
    m = `a(1 + 1) if 0 == 9 else `b(5 + 1)
    match m:
        case `a(p):
            v = 0
        case `b(q):
            w = q
            inner = `a(w + 7) if 7 > 5 else `b(7)
            match inner:
                case `a(r):
                    if r > r:
                        out << 0
                case `b(s):
                    t = `yes if w == s else `no
    out << 0"}, "[`out<<#1(()): 0]")]
#[case::loop_over_a_comprehension_filtered_on_the_payload(indoc! {"
    out = test_sink()
    m = `a(5 + 1) if 3 > 8 and 6 > 1 else `b(8 + 7)
    match m:
        case `a(p):
            for x in [p for y in [] if p > y]:
                out << 0
        case `b(q):
            out << 0"}, "[`out<<#1(()): 0]")]
#[case::nested_match_in_an_else(indoc! {"
    out = test_sink()
    if True:
        out << 0
    else:
        m = `a(9 + 0) if 5 > 7 else `b(6 + 6)
        match m:
            case `a(p):
                t = `yes if p > 3 else `no
            case `b(q):
                inner = `a(q) if 9 == q else `b(q * 2)
                match inner:
                    case `a(r):
                        out << r * 2
                    case `b(s):
                        v = 0
    m2 = `a(1) if 0 < 1 else `b(0 // 1)
    match m2:
        case `a(p):
            out << 0
        case `b(_):
            out << 0"}, "[`out<<(()): 0, `out<<#2(()): 0]")]
#[case::nested_match_in_an_untaken_else(indoc! {"
    out = test_sink()
    if True:
        ()
    else:
        m = `a(7) if 9 > 8 else `b(8 + 1)
        match m:
            case `a(p):
                inner = `a(1) if p > 3 else `b(p)
                match inner:
                    case `a(r):
                        out << 0
                    case `b(s):
                        out << 0
            case `b(q):
                ()
    out << 0"}, "[`out<<#2(()): 0]")]
#[case::nested_match_in_an_if(indoc! {"
    out = test_sink()
    if True:
        m = `a(6 + 1) if 3 < 5 else `b(4)
        match m:
            case `a(p):
                ()
            case `b(q):
                inner = `a(q) if 7 > q else `b(q // 2)
                match inner:
                    case `a(r):
                        out << r
                    case `b(s):
                        v = 0
    out << 0"}, "[`out<<#1(()): 0]")]
#[case::if_reads_both_payloads(indoc! {"
    out = test_sink()
    m = `a(2) if 6 > 9 and 4 > 1 else `b(1 + 7)
    match m:
        case `a(p):
            inner = `a(8 - 0) if p == p and 0 > 1 else `b(6 + 6)
            match inner:
                case `a(r):
                    out << 0
                case `b(s):
                    if s > p:
                        out << 0
        case `b(q):
            out << 0
    out << 0"}, "[`out<<#2(()): 0, `out<<#3(()): 0]")]
fn a_match_arm_s_statements_run_where_its_guard_holds(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A called loop over a group-by's groups, in a `match` arm of a top-level branch, whose body reads
/// a value the arm computes. Pinned on a known failure: `lambda_elim` composes the loop's writer
/// history with the group-by (`compose_dependent_generator`), and pairing the composite's element
/// with the branch's row leaves the group's key unbound in the pair's type. The scope check after
/// lambda elimination is debug-only, and without it inference stops on the same key.
#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "`__gb_k` is read by a type that nothing around it binds")
)]
#[cfg_attr(not(debug_assertions), should_panic(expected = "base: \"__gb_k\""))]
fn a_match_arm_s_call_whose_loop_is_a_groupby() {
    check_sink(
        indoc! {r#"
            def emit(o: Feed(Int), n: Int):
                for g in groupby([], \k -> k // 2):
                    s = sum(g)
                    if s == n:
                        o << n
            out = test_sink()
            if True:
                m = `a(0) if 7 > 3 else `b(1 + 6)
                match m:
                    case `a(p):
                        inner = `a(p // 3) if p > p else `b(p * 3)
                        match inner:
                            case `a(r):
                                emit(&out, r // 3)
                            case `b(_):
                                out << 0
                    case `b(_):
                        try:
                            raise 0
                        except Int as e:
                            emit(&out, 5 - 4)
                try:
                    raise 0
                except Int as e2:
                    out << 0
            out << 0
        "#},
        "[`out<<(()): 0, `out<<#1(()): 0, `out<<#2(()): 0]",
    );
}

// A `try` body, an `except` clause, or a function called from one, holding a statement branch,
// a loop or a feed beside a `raise`. A feed site that never runs, such as one after a `raise`,
// still counts among the feed's sites, so a row's tag names the site that ran.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::feed_after_a_raise(indoc! {"
    out = test_sink()
    try:
        raise 0
        out << 0
    except Int as e:
        ()
    out << 0"}, "[`out<<#1(()): 0]")]
#[case::if_on_the_exception(indoc! {"
    out = test_sink()
    try:
        if True:
            raise 0
        out << 0
        raise 0
    except Int as e:
        if 3 > e:
            out << 0
    out << 0"}, "[`out<<#1(()): 0, `out<<#2(()): 0]")]
#[case::nested_try_then_a_loop_in_the_clause(indoc! {"
    out = test_sink()
    try:
        try:
            raise 0
        except Int as inner:
            out << 0
        if True:
            raise 0
        out << 0
    except Int as e:
        for x in []:
            out << e"}, "[`out<<(()): 0]")]
#[case::loop_over_a_comprehension_filtered_on_the_exception(indoc! {"
    out = test_sink()
    try:
        if True:
            raise 5 + 1
    except Int as e:
        for x in [e for y in [] if e < y and e > 1]:
            out << 0
    out << 0"}, "[`out<<#1(()): 0]")]
#[case::loop_over_a_mutable_read_before_a_try(indoc! {"
    out = test_sink()
    acc := 0
    for x in [acc for y in [] if 5 == y]:
        if False:
            out << x
    try:
        out << 0
        raise 0
    except Int as e:
        ()
    acc := 0"}, "[`out<<#1(()): 0]")]
#[case::elif_declares_in_a_clause(indoc! {"
    def emit(o: Feed(Int), n: Int):
        o << 0
    out = test_sink()
    acc := 0
    try:
        raise 0
    except Int as e:
        if True:
            v = 0
        elif True:
            acc := 0
    for x in []:
        for y in []:
            emit(&out, y + 1)
        if True:
            w = 0
        else:
            acc := 0"}, "[]")]
#[case::calls_whose_try_holds_a_loop(indoc! {"
    def bump(c: Mut(Int), n: Int):
        for x in []:
            try:
                raise 0
            except Int as e:
                c += 0
        try:
            if True:
                raise 0
        except Int as e2:
            for y in []:
                c += 0
        c += 0
    out = test_sink()
    acc := 0
    for z in []:
        if True:
            v = 0
        else:
            bump(&acc, 5 // 2)
            bump(&acc, 8)
    out << 0"}, "[(): 0]")]
#[case::call_in_a_nested_clause(indoc! {"
    def emit(o: Feed(Int), n: Int):
        o << 0
    out = test_sink()
    try:
        if True:
            raise 0
        for x in []:
            raise 0
    except Int as e:
        v = 0
        try:
            if e > v:
                raise 0
        except Int as e2:
            emit(&out, e + 0)
    out << 0"}, "[`out<<(()): 0]")]
fn statements_beside_a_raise(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

// ---------------------------------------------------------------------------
// Comprehension over a conditional collection
//
// `[f(x) for x in (xs if c else ys)]` iterates the source `Case` where it stands:
// `crate::ccl::comprehension` encodes it like any other generator source, and
// A-normalization names it. Its type is a Σ over the arms' domains, and the
// comprehension's result is that sum bound back over the witness it named
// (`src/ccl/design/mutability.md`, "Value-selecting `Case` and conditional induction
// writes").
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Identity comprehension over a conditional collection.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum([x for x in (box([1, 2]) if c else box([1, 2, 3]))])"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x for x in (box([1, 2]) if c else box([1, 2, 3]))])"#},
    Value::int(6)
)]
// Mapping comprehension over a conditional collection.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum([x * 10 for x in (box([1, 2]) if c else box([1, 2, 3]))])"#},
    Value::int(30)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x * 10 for x in (box([1, 2]) if c else box([1, 2, 3]))])"#},
    Value::int(60)
)]
// Nested conditional source: an `elif` in the iterable is one N-choice sum.
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        sum([x for x in (box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3]))])"#},
    Value::int(4)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 3
        sum([x for x in (box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3]))])"#},
    Value::int(9)
)]
fn test_comprehension_over_conditional(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// **A conditional between comprehensions over boxes is refused.** Each arm reads its box
/// through `unbox`, so its type is a collection over that box's projection: `σ₁(box([1, 2]))`
/// in one arm, `σ₁(box([1, 2, 3]))` in the other. Two projections of different sums are
/// different domains, and a join of collections over different domains is the conflict a
/// plain conditional reports, with the same remedy: box each arm.
///
/// Equal lengths do not help: the domains agree at run time, but the types name two different
/// sums.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Bound and returned, with no consumer.
#[case(indoc! {r"
    c: Bool = True
    xs = [y * 10 for y in box([1, 2])] if c else [z * 100 for z in box([1, 2, 3])]
    xs"})]
// Consumed.
#[case(indoc! {r"
    c: Bool = True
    xs = [y * 10 for y in box([1, 2])] if c else [z * 100 for z in box([1, 2, 3])]
    sum([w for w in xs])"})]
// Equal lengths.
#[case(indoc! {r"
    c: Bool = True
    xs = [y * 10 for y in box([1, 2])] if c else [z * 100 for z in box([3, 4])]
    sum([w for w in xs])"})]
// Three arms.
#[case(indoc! {r"
    n: Int = 2
    xs = [y * 10 for y in box([1])] if n == 1 else [z * 100 for z in box([2, 2])] if n == 2 else [w for w in box([3, 3, 3])]
    sum([v for v in xs])"})]
// Consumed through a filter.
#[case(indoc! {r"
    c: Bool = True
    xs = [y * 10 for y in box([1, 2])] if c else [z * 100 for z in box([1, 2, 3])]
    sum([w for w in xs if w > 10])"})]
fn a_conditional_between_comprehensions_over_boxes_is_refused(#[case] code: &str) {
    check_compile_error(code, "Wrap each arm in `box`");
}

/// **The source need not be a literal `Case`.** Consuming a conditional collection goes
/// through one rule, so what matters is the *type* at the generator, not the syntax that
/// put it there — a binding, a parameter, or a filter in between are all the same rule.
///
/// Each case here is a shape the retired source-`Case` float could not reach: it pattern
/// -matched a `Case` sitting literally in the generator, so a let-bound or parameter-passed
/// conditional fell through to a path that could not name the witness consistently. They
/// type-checked and failed to compile. Cases 1-2 of `test_comprehension_over_conditional`
/// stay as the literal-source form, which the float *did* handle — keeping both is what
/// shows the general path subsumes it rather than replacing one gap with another.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Let-bound: the conditional is named, then iterated.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y for y in x])"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y * 10 for y in x])"#},
    Value::int(60)
)]
// Through a UDF parameter: the sum arrives at the call, not the definition.
#[case(
    indoc::indoc! {r#"

        def f(xs):
            sum([y for y in xs])
        c: Bool = True
        f(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(3)
)]
// **One collection, two consumers.** Both comprehensions range over whichever domain the
// same conditional took, so they share a witness — the half of witness identity that
// `two_conditional_sources_keep_their_witnesses_apart` does not cover, since it is about
// keeping *different* witnesses apart.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y for y in x]) + sum([z for z in x])"#},
    Value::int(6)
)]
fn a_conditional_source_compiles_however_it_reaches_the_generator(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

/// **A comprehension filter over a conditional source, discharged per leg.**
///
/// The witness here is *not* determined, so nothing erases it: the sum has two or more
/// candidates (or one candidate over two realized legs — the same-domain pair below), and the
/// site's domain stays `{𝜎 | 𝑝}` with 𝜎 a real witness. The comprehension types as
/// `Σ (𝜎 : [0..2, 0..3]). ({𝜎 | 𝑝} ⤇ Int)`, the restriction riding the witness exactly as
/// `src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's kind" says — a fact
/// about whichever domain the witness turns out to name, which the site can do nothing with.
///
/// Realization can. Inside leg `i` the conditional *is* `armᵢ`, so the leg is gated twice —
/// by its first-match path condition and by `𝑝` rewritten to read that arm
/// (`src/ccl/design/collections.md`, "Compiling a conditional collection"). The determined case is the
/// conditional-free one, where `unbox` erases the witness instead and the ordinary
/// iterate-then-restricts chain compiles the filter (`sums.rs`,
/// `a_filter_over_a_boxed_source_is_applied`).
///
/// Two of the cases below have filters that are **no-ops on the arm they select**, so they
/// discriminate a discharge that reads the wrong leg's arm from one that reads the right one:
/// a filter applied to the other candidate would leave them passing on the answer and wrong
/// on the reason.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Both arms of the two-candidate sum. Only the `else` arm was pinned before, which cannot
// distinguish a rule that reads the candidates positionally.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum([y for y in (box([1, 2]) if c else box([1, 2, 3])) if y > 1])"#},
    Value::int(2)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y for y in (box([1, 2]) if c else box([1, 2, 3])) if y > 1])"#},
    Value::int(5)
)]
// How the conditional reaches the generator — the same three routes
// `a_conditional_source_compiles_however_it_reaches_the_generator` pins unfiltered.
#[case(
    indoc::indoc! {r#"

        def f(xs):
            sum([y for y in xs if y > 1])
        c: Bool = False
        f(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(5)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y for y in (box([x for x in [1, 2]]) if c else box([x for x in [1, 2, 3]])) if y > 1])"#},
    Value::int(5)
)]
// A **mapping** body. The identity comprehension above simplifies to a bare `cast`, so the
// `Case` still carries the sum when realization reaches it; composing a map onto the site
// opens the sum, leaving the `Case` typed by the body `σ ⤇ Int`. Both spellings name
// the same witness and owe the same restriction.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y * 10 for y in (box([1, 2]) if c else box([1, 2, 3])) if y > 1])"#},
    Value::int(50)
)]
// Three arms: more legs than the two the union shape is usually reasoned about with.
#[case(
    indoc::indoc! {r#"

        n: Int = 2
        sum([y for y in (box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3])) if y > 1])"#},
    Value::int(4)
)]
#[case(
    indoc::indoc! {r#"

        n: Int = 3
        sum([y for y in (box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3])) if y > 1])"#},
    Value::int(9)
)]
// ...including one whose selected arm the filter empties.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        sum([y for y in (box([1]) if n == 1 else box([2, 2]) if n == 2 else box([3, 3, 3])) if y > 1])"#},
    Value::int(0)
)]
// **Same-domain arms**: two legs, but the sum collapses to *one* candidate, so this sits
// between the single-`box` shape and the two-candidate one — a filter that must reach two
// legs through a sum that no longer distinguishes them. Both predicates discriminate; an
// unfiltered answer would be 6 and 7.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum([y for y in (box([1, 5]) if c else box([3, 4])) if y > 2])"#},
    Value::int(5)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y for y in (box([1, 5]) if c else box([3, 4])) if y > 3])"#},
    Value::int(4)
)]
// **Two consumers, each with its own conditional.** Spelled inline, each consumer has its own
// `Case`. These and the `c: Bool = False` case of the pair that opens this test are the controls
// for the let-bound cases below, which are the same three programs with one binding.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y for y in (box([1, 2]) if c else box([1, 2, 3])) if y > 1]) + sum([z for z in (box([1, 2]) if c else box([1, 2, 3])) if z > 2])"#},
    Value::int(8)
)]
// ...including one consumer that restricts nothing.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([y for y in (box([1, 2]) if c else box([1, 2, 3]))]) + sum([z for z in (box([1, 2]) if c else box([1, 2, 3])) if z > 1])"#},
    Value::int(11)
)]
// **Let-bound**, the same three programs with the conditional shared through a binding.
// The conditional is realized once, in its binding, and its consumers share it
// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y for y in x if y > 1])"#},
    Value::int(5)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y for y in x if y > 1]) + sum([z for z in x if z > 2])"#},
    Value::int(8)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        x = box([1, 2]) if c else box([1, 2, 3])
        sum([y for y in x]) + sum([z for z in x if z > 1])"#},
    Value::int(11)
)]
fn a_filter_over_a_conditional_source_is_applied(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A conditional *between* two standalone comprehensions
// (`([x for x in xs]) if c else ([y for y in ys])`). This is the case
// kind inference unblocks: a comprehension used as a
// value is a lambda whose kind var resolves to `Data` from its collection domain, so
// the two `Case` arms join into the Σ instead of colliding as
// compute meets. (`sum`'s kind variable pins to the Σ the arms formed.)
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([x for x in [1, 2]]) if c else box([y for y in [1, 2, 3]]))"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum(box([x for x in [1, 2]]) if c else box([y for y in [1, 2, 3]]))"#},
    Value::int(6)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum(box([x * 10 for x in [1, 2]]) if c else box([y for y in [1, 2, 3]]))"#},
    Value::int(30)
)]
fn test_conditional_between_comprehensions(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Conditional element in a comprehension
//
// `[a if g(x) else b for x in xs]` — a per-element conditional — stays a value
// `Case` in the element's lambda, which lambda elimination compiles to a disjoint
// join of the arms over the element stream: `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)`.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// [1,2,3,4] with `x*10 if x>2 else 0` → [0,0,30,40].
#[case(
    "sum([(x * 10 if x > 2 else 0) for x in [1, 2, 3, 4]])",
    Value::int(70)
)]
// Both arms reference the element.
#[case(
    "sum([(x * 2 if x > 2 else x + 100) for x in [1, 2, 3, 4]])",
    Value::int(217)
)]
// A nested `elif` element: the inner conditional is an arm's value, compiled by the same rule.
#[case(
    "sum([(100 if x == 1 else 200 if x == 2 else 300) for x in [1, 2, 3]])",
    Value::int(600)
)]
// Degenerate gates: always-true / never-true.
#[case("sum([(x if x > 0 else 0) for x in [1, 2, 3]])", Value::int(6))]
#[case("sum([(99 if x > 100 else x) for x in [1, 2, 3]])", Value::int(6))]
fn test_conditional_element_comprehension(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// The conditional-element comprehension result is a collection over the source's
// positions, each holding the value of the arm its element selected.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_conditional_element_result() {
    // x>2 → x*10 (positions 2,3 → 30,40); else 0 (positions 0,1 → 0,0).
    let result = run_pipeline("[(x * 10 if x > 2 else 0) for x in [1, 2, 3, 4]]");
    assert_eq!(codomain_ints(&result), vec![0, 0, 30, 40]);
}

/// A conditional element of a comprehension nested in another comprehension or under a loop,
/// reading the enclosing binder, or reading a mutable variable.
#[rstest]
#[case::reading_the_outer_binder(indoc! {r#"
    out = test_sink()
    out << sum([sum([(w if w > 3 else 0) for z in [1, 2]]) for w in [3, 4]])
"#}, "[(): 8]")]
#[case::gating_on_the_inner_binder(indoc! {r#"
    out = test_sink()
    out << sum([sum([(w if z > 1 else z) for z in [1, 2]]) for w in [3, 4]])
"#}, "[(): 9]")]
#[case::under_a_loop(indoc! {r#"
    out = test_sink()
    for i in [1, 2]:
        out << sum([(i if q > 1 else q) for q in [1, 2, 3]])
"#}, "[3, 5]")]
#[case::reading_a_mutable_variable(indoc! {r#"
    x := 3
    out = test_sink()
    out << sum([x ^+ i if i > 1 else 0 for i in [1, 2, 3]])
"#}, "[(): 11]")]
fn a_conditional_element_reading_an_enclosing_binder(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

// ---------------------------------------------------------------------------
// Conditional induction writes — `if p: acc += e` in a mutation loop.
//
// `lower_loop_body_chain` lowers the `if` to a statement-`Case`; `WriterWalk`
// merges its branches into one writer decision — a single conditional write is
// `{commit: ĝ, writes: Case[ĝ → prev + e; true → prev]}` (a `!commit` position
// carries in the changelog).
// One writer over the full source → a single-writer `Transact` → the changelog
// `InductionStore`, read densely and reduced to the final accumulator.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Guard fires for 3, 4 → total = 3 + 4 = 7; positions 0, 1 carry.
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3, 4]:
            if x > 2:
                total += x
        total"#},
    7
)]
// Guard fires for none → total stays at its init.
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3]:
            if x > 10:
                total += x
        total"#},
    0
)]
// Guard fires for all → same as an unconditional accumulate (1+2+3 = 6).
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3]:
            if x > 0:
                total += x
        total"#},
    6
)]
// A non-zero init the leading carries fold to (only 3 fires → 100 + 3 = 103).
#[case(
    indoc::indoc! {r#"

        total := 100
        for x in [1, 2, 3]:
            if x == 3:
                total += x
        total"#},
    103
)]
// Fire early, then an **all-carry tail**: x=3 (position 0) writes +3; x=1
// (position 1) carries. The latest *change* is at position 0, but the final
// accumulator is at position 1 — so the scalar-final `ExtractFinal` must read the
// carried tail, not stop at the latest change tick. Pins the terminality/watermark
// decoupling (a sparse writer whose tail carries reads its true final value).
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [3, 1]:
            if x > 2:
                total += x
        total"#},
    3
)]
// **Trailing carries**: writes then a carrying tail (`x < 3` fires at 1,2; the
// final three positions carry). The scalar-final read must fold to the latest
// *written* value (1+2 = 3), not undercount because the changelog's latest change
// tick sits below the position watermark — the terminality-vs-watermark fix.
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3, 4, 5]:
            if x < 3:
                total += x
        total"#},
    3
)]
// A **partial op** (`//`) in the written value, guarded away from its bad input.
// The write value is compiled lazily (`filter_values(x != 0) ≫ (total // x)`), so
// `total // x` is evaluated only where `x != 0` — never at the `x == 0` position
// it would fault on. x=2 → 100 // 2 = 50; x=0 → guard false, carry → 50.
#[case(
    indoc::indoc! {r#"

        total := 100
        for x in [2, 0]:
            if x != 0:
                total := total // x
        total"#},
    50
)]
// An **absolute** conditional write (`total := 5`, a constant not reading the
// accumulator): the arm is `filter_values(x > 2) ≫ const(5)`. The filter routes
// the constant to the guard's positions only — `try_const_reduce` must not
// collapse `filter_values ≫ const` to a bare `const` (which would set 5 at every
// position). x=1,2 carry init 9; x=3,4 set 5 → final 5.
#[case(
    indoc::indoc! {r#"

        total := 9
        for x in [1, 2, 3, 4]:
            if x > 2:
                total := 5
        total"#},
    5
)]
// An **unconditional** write *before* a conditional write on the same accumulator.
// The unconditional `+= 1` applies at every position and must commit even where
// the guard fails — the guard change rides *on top* of it. x=1 → +1 (=1); x=2 →
// +1 then +10 (=12); x=3 → +1 then +10 (=23). A commit gate that only fired on the
// guard would drop the `+= 1` at x=1 (regressing to the prior value).
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            x := x + 1
            if i > 1:
                x := x + 10
        x"#},
    23
)]
// Same, with the unconditional write *after* the conditional (spliced into every
// path). x=1 → +1 (=1); x=2 → +10 then +1 (=12); x=3 → +10 then +1 (=23).
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            if i > 1:
                x := x + 10
            x := x + 1
        x"#},
    23
)]
// **Sibling** `if`s (not `elif`) writing the *same* accumulator: the write set is
// a nested value-`Case`, and `commit` is forced true wherever the carry differs
// from the entering value. i=1: +100 (=100); i=2: +2 then +100 (=202); i=3: +3
// (=205). Final 205.
#[case(
    indoc::indoc! {r#"

        a := 0
        for i in [1, 2, 3]:
            if i > 1:
                a := a + i
            if i < 3:
                a := a + 100
        a"#},
    205
)]
fn test_conditional_induction_write(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A binding whose value is a conditional, reading an earlier binding inside an arm. The
/// `if`/`else` compiles to a domain restrict, so the earlier binding travels into each arm
/// rather than being read at the loop's domain.
#[test]
fn a_binding_read_inside_a_conditional_binding_s_arm() {
    let source = indoc! {r#"
        total := 0
        out = test_sink()
        for x in [1, 2, 3, 4]:
            a = x * 10
            b = (total + a if x > 2 else a)
            total := b
            out << b
    "#};
    check_sink(source, "[10, 20, 50, 90]");
}

/// A nested guard holding a partial op its enclosing guard protects. The commit gate reads
/// the inner guard only where the outer one holds, so `10 // i` never divides by zero.
#[test]
fn a_nested_guard_is_evaluated_only_under_its_enclosing_guard() {
    let source = indoc! {r#"
        x := 0
        for i in [0, 1, 2]:
            if i != 0:
                if 10 // i > 3:
                    x += 1
        x
    "#};
    check_scalar(source, Value::int(2));
}

/// A branch's binding, read twice by the paths below it, is evaluated only where the branch
/// is taken: `t` is `12 // i`, which divides by zero at the position the outer guard refuses.
#[test]
fn a_branch_binding_read_by_nested_guards_is_evaluated_only_in_the_branch() {
    let source = indoc! {r#"
        x := 0
        for i in [0, 1, 2, 3, 4]:
            if i != 0:
                t = 12 // i
                if t != 4:
                    if 12 // (t - 4) < 0:
                        x += t
        x
    "#};
    check_scalar(source, Value::int(3));
}

/// A branch's binding read by two variables the branch writes. Both leave the branch in
/// one merged value, which is evaluated only where the branch is taken: `t` divides by
/// zero at `i = 2`.
#[test]
fn a_branch_binding_two_writes_read_is_evaluated_only_in_the_branch() {
    let source = indoc! {r#"
        out = test_sink()
        x := 0
        y := 0
        for i in [1, 2, 3]:
            if i != 2:
                t = 10 // (i - 2)
                x += t
                y += t * t
            out << x * 100 + y
    "#};
    check_sink(source, "[-900, -900, 200]");
}

// Two **separate** accumulators in one loop — one unconditional, one conditional.
// `cnt` commits on every position (its carry always differs from the entering
// value); `total` rides its own conditional value-`Case`. cnt = 3 (all), total =
// 2+3 = 5. Encoded as `cnt * 10 + total` = 35 to pin both independently.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_conditional_induction_two_accumulators() {
    check_scalar(
        indoc::indoc! {r#"

            cnt := 0
            total := 0
            for i in [1, 2, 3]:
                cnt := cnt + 1
                if i > 1:
                    total := total + i
            cnt * 10 + total"#},
        Value::int(35),
    );
}

// An `if`/`else` that writes the *same* accumulator on both arms: the write set
// is a per-position value-`Case` (`writes.total = Case[x>2 → prev+x; true →
// prev+1]`), compiled by the lazy value-preserving `filter_values`
// union-of-restricts inside the writer lambda (`⧺ᵢ filter_values(π̂ᵢ) ≫ eᵢ`; each
// arm's value is evaluated only where its guard holds — no eager both-arm eval).
#[rstest]
#[timeout(Duration::from_secs(10))]
// x=1,2 → +1 (else); x=3,4 → +x. total = 1+1+3+4 = 9.
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3, 4]:
            if x > 2:
                total += x
            else:
                total += 1
        total"#},
    9
)]
// elif chain, all arms write. x=1→+10, x=2→+20, x=3→+30. total = 60.
#[case(
    indoc::indoc! {r#"

        total := 0
        for x in [1, 2, 3]:
            if x == 1:
                total += 10
            elif x == 2:
                total += 20
            else:
                total += 30
        total"#},
    60
)]
fn test_conditional_induction_if_else_both_write(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}
/// A `box`ed conditional collection, end to end.
///
/// Two arms only: a three-arm `elif` chain currently fails in *inference*, on literal
/// singleton element types rather than on anything about sums
/// (`expected 2, found {2 | __elem == 3}`), so it is a separate gap and not covered here. Both arms enter the sum explicitly, the
/// join keeps both candidates, and `planning` realizes the Σ as the gated union — which
/// happens after inference, so no subtyping rule ever relates the two.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"
        c: Bool = True
        sum(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(3)
)]
#[case(
    indoc::indoc! {r#"
        c: Bool = False
        sum(box([1, 2]) if c else box([1, 2, 3]))"#},
    Value::int(6)
)]
#[case(
    indoc::indoc! {r#"
        n: Int = 2
        sum(box([1]) if n == 1 else box([2]) if n == 2 else box([3, 3]))"#},
    Value::int(2)
)]
fn test_boxed_conditional_collection(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A collection boxed inside a loop whose binder its domain reads: a filter reading the loop
/// variable, or a group of a `groupby` read at the loop's key. Lambda elimination moves the
/// morphisms out of the binder's scope, so each type naming it is generalized, a sum's
/// candidates among its parts (`src/ccl/design/type-parameters.md`, "Generalized types").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::summed("sum([sum(box([y for y in [1, 2, 3] if y > k])) for k in [0, 1]])", 11)]
#[case::iterated(
    "sum([sum([y for y in box([y for y in [1, 2, 3] if y > k])]) for k in [0, 1]])",
    11
)]
#[case::in_a_for_statement(
    indoc! {"
        t := 0
        for k in [0, 1]:
            for y in box([y for y in [1, 2, 3] if y > k]):
                t := t + y
        t
    "},
    11
)]
#[case::a_group(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        sum([sum([x for x in box(g1)]) for g1 in g])
    "},
    6
)]
#[case::a_group_chosen_over_a_list(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        c = 1 > 0
        sum([sum([x for x in (box(g1) if c else box([7]))]) for g1 in g])
    "},
    6
)]
#[case::a_list_chosen_over_a_group(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        c = 1 > 2
        sum([sum([x for x in (box(g1) if c else box([7]))]) for g1 in g])
    "},
    14
)]
#[case::chosen_per_group(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        sum([sum([x for x in (box(g1) if sum(g1) > 3 else box([7]))]) for g1 in g])
    "},
    12
)]
#[case::a_filtered_group_chosen_per_group(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        sum([sum([x for x in (box(g1) if sum(g1) > 3 else box([y for y in g1 if y > 0]))]) for g1 in g])
    "},
    6
)]
#[case::filters_reading_two_loops(
    indoc! {r"
        c = 1 > 0
        sum([sum([x for x in (box([y for y in [1, 2, 3] if y > k]) if c else box([y for y in [1, 2, 3] if y > j]))]) for k in [0, 1] for j in [1, 2]])
    "},
    22
)]
#[case::groups_at_two_keys(
    indoc! {r"
        g = groupby([1, 2, 3], \x -> x > 1)
        c = 1 > 0
        sum([sum([sum([x for x in (box(g1) if c else box(g2))]) for g2 in g]) for g1 in g])
    "},
    12
)]
// The loop feeds each element, so the loop's function type carries the box's domain, read
// through the binder: the domain is a projection of the boxed term, whose one candidate reads
// `i`.
#[case::fed_from_a_loop_over_it(
    indoc! {r"
        ch: Feed(_)
        for i in [1, 2]:
            for q in box([y for y in [1, 2, 3] if y > i]):
                ch << q
        sum([v for v in ch])
    "},
    8
)]
// The inner box's domain reads an element of the outer box: its one candidate reads `q`.
#[case::filtered_on_another_boxs_element(
    "sum([r for q in box([y for y in [1, 2, 3] if y > 1]) for r in box([z for z in [1, 2, 3] if z > q])])",
    3
)]
#[case::a_box_of_boxes(
    "sum([sum([sum(r) for r in box([box([y for y in [1, 2, 3] if y > k + z]) for z in [0, 1]])]) for k in [0, 1]])",
    19
)]
fn a_collection_boxed_under_the_binder_its_domain_reads(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A boxed conditional chosen once and observed by its keys. Realization unions one gated leg
/// per arm, and the value is the leg holding rows, keyed by its own keys
/// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
#[rstest]
#[case::fed_to_the_sink(indoc! {r#"
    out = test_sink()
    out << (box([1, 2]) if 2 > 1 else box([3, 4, 5]))
"#}, "[(): [1, 2]]")]
#[case::the_second_arm_fed_to_the_sink(indoc! {r#"
    c: Bool = False
    out = test_sink()
    out << (box([1, 2]) if c else box([3, 4, 5]))
"#}, "[(): [3, 4, 5]]")]
// A nested conditional realizes as three legs.
#[case::three_arms(indoc! {r#"
    c1: Bool = False
    c2: Bool = False
    out = test_sink()
    out << (box([1]) if c1 else (box([1, 2]) if c2 else box([1, 2, 3])))
"#}, "[(): [1, 2, 3]]")]
#[case::a_loop_source(indoc! {r#"
    out = test_sink()
    for q in (box([1, 2]) if 2 > 1 else box([3, 4, 5])):
        out << q
"#}, "[1, 2]")]
#[case::a_record_field(indoc! {r#"
    out = test_sink()
    r = (xs=(box([1, 2]) if 2 > 1 else box([3, 4, 5])), n=1)
    out << sum(r.xs)
"#}, "[(): 3]")]
fn a_boxed_conditional_keyed_by_its_arm(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// A conditional between two lists over one domain, the source of a loop nested in another.
/// Realization restricts each arm by its branch condition before taking the union, so the
/// arm the condition rejects holds no row beneath any enclosing position.
#[rstest]
#[case::fed_from_the_first_arm(
    indoc! {r"
        ch: Feed(_)
        for i in [1, 2]:
            for q in ([1, 2] if c else [3, 4]):
                ch << q
        sum([v for v in ch])
    "},
    true,
    6
)]
#[case::fed_from_the_second_arm(
    indoc! {r"
        ch: Feed(_)
        for i in [1, 2]:
            for q in ([1, 2] if c else [3, 4]):
                ch << q
        sum([v for v in ch])
    "},
    false,
    14
)]
#[case::accumulated_from_the_first_arm(
    indoc! {r"
        acc := 0
        for i in [1, 2]:
            for q in ([1, 2] if c else [3, 4]):
                acc := acc + q
        acc
    "},
    true,
    6
)]
#[case::accumulated_from_the_second_arm(
    indoc! {r"
        acc := 0
        for i in [1, 2]:
            for q in ([1, 2] if c else [3, 4]):
                acc := acc + q
        acc
    "},
    false,
    14
)]
fn a_conditional_list_as_a_nested_loop_source(
    #[case] body: &str,
    #[case] c: bool,
    #[case] expected: i64,
) {
    let c = if c { "2 > 1" } else { "1 > 2" };
    check_scalar(
        &formatdoc! {"
            c = {c}
            {body}"},
        Value::int(expected),
    );
}

/// **Two witnesses live at once, end to end.** A comprehension over two conditional
/// collections opens both sums while typing one body, and one site carries both:
/// `Σ (σ₄ : 𝐾₄). Σ (σ₇ : 𝐾₇). ((σ₄, σ₇) ⤇ Int)`. Typing is pinned by
/// `two_conditional_sources_keep_their_witnesses_apart` and
/// `a_nested_sum_is_consumed_by_an_aggregate` (both in `tests/it/type_check.rs`); this is the
/// compilation.
///
/// Realization takes both witnesses at once, so the legs are the four **combinations**, each
/// gated by the conjunction of its two path conditions. All four `(c, d)` assignments are
/// pinned because that is what distinguishes a correct fan-out from one whose legs are gated
/// on a *subset* of the witnesses: with `d`'s gate missing, two legs are live at once and the
/// sum double-counts, which a single assignment can easily fail to notice.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Σx over the taken arm times the other arm's width, plus the same the other way round.
#[case(true, true, 2 * 3 + 2 * 30)]
#[case(true, false, 3 * 3 + 2 * 60)]
#[case(false, true, 2 * 6 + 3 * 30)]
#[case(false, false, 3 * 6 + 3 * 60)]
fn two_conditional_sources_compile(#[case] c: bool, #[case] d: bool, #[case] expected: i64) {
    let code = indoc::formatdoc!(
        r#"

            c: Bool = {}
            d: Bool = {}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in (box([10, 20]) if d else box([10, 20, 30]))])"#,
        if c { "True" } else { "False" },
        if d { "True" } else { "False" },
    );
    check_scalar(&code, Value::int(expected));
}

/// **A filter over a product of two conditional domains.** With one conditional the site's
/// domain names one index, so every witness reference a filter's predicate carries is that
/// one; with two, the domain is a product and the predicate reads a position of it per
/// generator (`__elem.0 ▷ … ▷ (λ x → __elem.1 ▷ …)`, whether or not the predicate mentions
/// both binders). Each read is a slot of its own, so each comes back spelling the index in
/// whatever scope resolved it, and the correspondence back to the site is the read's
/// projection path (`ccl_utils::adopt_base_witnesses`).
///
/// Both filter positions, and all four `(c, d)` assignments, for the reason
/// `two_conditional_sources_compile` pins them: a leg gated on a subset of the witnesses
/// leaves two live at once, which one assignment can fail to notice.
#[rstest]
#[timeout(Duration::from_secs(30))]
// The filter on the first generator, each case `|ys| · Σx + |filtered xs| · Σy` (a
// unit factor written as the bare term).
#[case(true, true, 2 * 2 + 30)]
#[case(true, false, 3 * 2 + 60)]
#[case(false, true, 2 * 5 + 2 * 30)]
#[case(false, false, 3 * 5 + 2 * 60)]
fn a_filter_over_two_conditional_sources(#[case] c: bool, #[case] d: bool, #[case] expected: i64) {
    let code = indoc::formatdoc!(
        r#"

            c: Bool = {}
            d: Bool = {}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) if x > 1 for y in (box([10, 20]) if d else box([10, 20, 30]))])"#,
        if c { "True" } else { "False" },
        if d { "True" } else { "False" },
    );
    check_scalar(&code, Value::int(expected));
}

/// The same product with the restriction on the **second** generator, so the position the
/// filter reads is `.1` rather than `.0`. Which position owes the restriction is what a
/// path-blind alignment gets wrong without failing on the shape.
#[rstest]
#[timeout(Duration::from_secs(30))]
// Each case `|filtered ys| · Σx + |xs| · Σ(filtered ys)` (a unit factor written as the
// bare term).
#[case(true, true, 3 + 2 * 20)]
#[case(true, false, 2 * 3 + 2 * 50)]
#[case(false, true, 6 + 3 * 20)]
#[case(false, false, 2 * 6 + 3 * 50)]
fn a_filter_over_the_second_of_two_conditional_sources(
    #[case] c: bool,
    #[case] d: bool,
    #[case] expected: i64,
) {
    let code = indoc::formatdoc!(
        r#"

            c: Bool = {}
            d: Bool = {}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in (box([10, 20]) if d else box([10, 20, 30])) if y > 10])"#,
        if c { "True" } else { "False" },
        if d { "True" } else { "False" },
    );
    check_scalar(&code, Value::int(expected));
}

/// **A conditional as one generator among several.** A-normalization binds the conditional
/// generator's source ahead of the comprehension (`anf::bind_sources_ahead`), so the conditional
/// is realized in its binding, and the product reads it through `unbox` as it reads its other
/// generator.
///
/// Both orders.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in [10, 20]])"#},
    Value::int(3 * 30 + 2 * 6)
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in [10, 20]])"#},
    Value::int(2 * 30 + 2 * 3)
)]
// The conditional as the *second* generator.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x + y for x in [10, 20] for y in (box([1, 2]) if c else box([1, 2, 3]))])"#},
    Value::int(3 * 30 + 2 * 6)
)]
fn a_conditional_generator_beside_another(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A filter anywhere in the product, which is the same site with a restriction on it.
///
/// As in `a_conditional_generator_beside_another`, the conditional is realized in its binding,
/// so the site's domain holds the conditional rather than naming its witness
/// (`src/ccl/design/collections.md`, "Compiling a conditional collection"). The filter on
/// either generator restricts that product like a filter over any other source.
#[rstest]
#[timeout(Duration::from_secs(30))]
// The filter on the conditional generator.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) if x > 1 for y in [10, 20]])"#},
    Value::int(70)
)]
// ...and on the *other* generator, which the conditional never touches.
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in [10, 20] if y > 10])"#},
    Value::int(66)
)]
fn a_filtered_conditional_generator_beside_another(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **feed** collected while iterating a conditional collection. The channel is a
/// collection over the same witness the source binds — `Σ (σ : 𝐾). σ ⤇ Int` — and the
/// assembled channel's own type is the only thing that says so: `channelize` substitutes
/// the witness into the place type's domain, and a witness reference carries no kind, so a
/// slot lost at the erasure cannot be rebuilt. Losing it left `σ` free in the consumer's
/// domain (`(σ ⤇ Int) ⇒ Int` on `sum`), which the post-lambda-elim escape check reports.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", Value::int(6))]
#[case("True", Value::int(3))]
fn a_feed_from_a_loop_over_a_conditional_collection(#[case] cond: &str, #[case] expected: Value) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {cond}
            x = box([1, 2]) if c else box([1, 2, 3])
            o: Feed(_)
            for e in x:
                o << e
            sum(o)"},
        expected,
    );
}

/// A **product of conditional generators** — the shape that gives a comprehension a `Σ` with
/// one binder per generator. Coalesce resolves a witness reference by preferring one of the
/// position's names that the enclosing scope binds, so a site over several binders at once is
/// what makes that preference do more than pass a single name through.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", 198)]
#[case("True", 66)]
fn a_product_of_two_conditional_generators(#[case] c: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in (box([10, 20]) if c else box([10, 20, 30]))])"},
        Value::int(expected),
    );
}

/// Two of them over a condition the program computes, so it does not fold away and each
/// conditional's legs are gated by its first-match choices.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn a_product_of_two_conditional_generators_over_a_computed_condition() {
    check_scalar(
        indoc! {r"
            c = sum([1, 2]) > 2
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in (box([10, 20]) if c else box([10, 20, 30]))])"},
        Value::int(66),
    );
}

/// Three of them, so the site binds three indices and the scope the walk carries is three
/// deep.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", 2004)]
#[case("True", 223)]
fn a_product_of_three_conditional_generators(#[case] c: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            sum([p + q + r for p in (box([1, 2]) if c else box([1, 2, 3])) for q in (box([10]) if c else box([10, 20])) for r in (box([100]) if c else box([100, 200]))])"},
        Value::int(expected),
    );
}

/// A predicate reading **across** both binders. Its element reads are a projection each, at
/// different paths of the site's product domain, so each names a different index — which is
/// what `ccl_utils::type_element_reads_from_base` types from the base position for position.
/// A path-blind alignment gets this wrong without failing on the shape.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", "False", 175)]
#[case("True", "True", 43)]
fn a_predicate_reading_across_two_conditional_generators(
    #[case] c: &str,
    #[case] d: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            d: Bool = {d}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) for y in (box([10, 20]) if d else box([10, 20, 30])) if x + y > 12])"},
        Value::int(expected),
    );
}

/// **Two** filters on one conditional generator beside a filtered second: the inner predicate
/// sees the outer refinement, which the base does not carry, so the element read keeps its
/// own refinements while taking its index from the base.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", "False", 54)]
#[case("False", "True", 22)]
fn two_filters_on_one_conditional_generator_beside_a_filtered_second(
    #[case] c: &str,
    #[case] d: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            d: Bool = {d}
            sum([x + y for x in (box([1, 2]) if c else box([1, 2, 3])) if x > 1 if x < 3 for y in (box([10, 20]) if d else box([10, 20, 30])) if y > 10])"},
        Value::int(expected),
    );
}

/// The **let-bound** spelling of a product of conditional generators, which is the same
/// program placed differently: the `Case` sits in a binding rather than in the generator.
///
/// Each conditional is realized once, in its binding, and the product site reads both through
/// `unbox` (`src/ccl/design/collections.md`, "Compiling a conditional collection").
///
/// The inline spelling above pins the same answers, so the pair is what shows the placement
/// is what changed and not the program.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", 198)]
#[case("True", 66)]
fn a_product_of_two_let_bound_conditional_generators(#[case] c: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            xs = box([1, 2]) if c else box([1, 2, 3])
            ys = box([10, 20]) if c else box([10, 20, 30])
            sum([x + y for x in xs for y in ys])"},
        Value::int(expected),
    );
}

/// One binding consumed by **two** generators of one site. Both positions name the same
/// conditional, so the site's domain is the square of whichever domain it took, and both
/// generators read the one realized union rather than a pair of independent choices.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("False", 36)]
#[case("True", 12)]
fn one_let_bound_conditional_consumed_by_two_generators(#[case] c: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r"
            c: Bool = {c}
            xs = box([1, 2]) if c else box([1, 2, 3])
            sum([x + y for x in xs for y in xs])"},
        Value::int(expected),
    );
}

#[test]
fn refined_conditional_write() {
    check_scalar(
        indoc! {r#"
x: Mut({Int where _ >= 0}) := 0
for p in [1, 2, 3]:
    x := x ^+ 1
    if p > 1:
        x := x ^+ 1
x
        "#},
        Value::int(5),
    )
}
