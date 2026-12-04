//! Conditionals: value-selecting `Case` compilation via the literal
//! union-of-restricts forms (the C-form and the data-typed gate fan-out).
//!
//! See `src/ccl/design/mutability.md`, "Value-selecting `Case` and conditional induction writes (partially implemented)".

use std::time::Duration;

use cambra::interpreter::{ColumnValue, Tile, Value};
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;

/// The right operand of `and` and `or` need not be defined once the left fixes the result
/// (`docs/chl-spec.md`, "3.5 Short-circuit `not`, `and`, `or`"): each program answers without
/// dividing by zero.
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
fn boolean_unselected_operand_definedness(#[case] code: &str, #[case] expected: bool) {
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

// ---------------------------------------------------------------------------
// Comprehension over a conditional collection
//
// `[f(x) for x in (xs if c else ys)]` iterates the source `Case` where it stands:
// `crate::ccl::comprehension` encodes it like any other generator source, and
// A-normalization names it. Its type is a Σ over the arms' domains, and the
// comprehension's result is that sum bound back over the witness it named
// (`src/ccl/design/mutability.md`, "Value-selecting `Case` and conditional induction
// writes (partially implemented)").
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
/// The inner guard proves `u`, bound to `t - 4`, nonzero.
#[test]
fn a_branch_binding_read_by_nested_guards_is_evaluated_only_in_the_branch() {
    let source = indoc! {r#"
        x := 0
        for i in [0, 1, 2, 3, 4]:
            if i != 0:
                t = 12 // i
                if t != 4:
                    u = t - 4
                    if 12 // u < 0:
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
                d = i - 2
                t = 10 // d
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

// Inside an `if` branch its guard holds and no earlier guard held, which a refinement checked in
// the branch assumes where a name's value meets it (`docs/chl-spec.md`, "4.5 `if` / `elif` /
// `else`").
#[rstest]
#[case::return_annotation(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            n if n >= 0 else 0

        clamp(-3) + clamp(4)"},
    4
)]
#[case::rejected_guard(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            0 if n < 0 else n

        clamp(5)"},
    5
)]
#[case::literal_guard(
    indoc! {"
        def need(v: {Int where _ > 0}) => Int:
            v

        def f(n: Int) => Int:
            0 if True else need(n)

        f(-1)"},
    0
)]
#[case::and_operand(
    indoc! {"
        def need(v: {Int where _ > 0}) => Int:
            v

        def f(n: Int) => Int:
            1 if n > 0 and need(n) > 3 else 0

        f(5) + f(-5)"},
    1
)]
#[case::or_operand(
    indoc! {"
        def need(v: {Int where _ > 0}) => Int:
            v

        def f(n: Int) => Int:
            0 if n <= 0 or need(n) < 3 else 1

        f(5) + f(-5)"},
    1
)]
#[case::elif_chain(
    indoc! {"
        def clamp(n: Int, low: Int, high: {Int where _ >= low}) => {Int where _ >= low and _ <= high}:
            if n < low:
                low
            elif n > high:
                high
            else:
                n

        clamp(15, 0, 10)"},
    10
)]
#[case::conjunctive_guard(
    indoc! {"
        def f(n: Int) => {Int where _ >= 0 and _ <= 10}:
            n if n >= 0 and n <= 10 else 0

        f(5)"},
    5
)]
#[case::nested_conditional(
    indoc! {"
        def f(n: Int) => {Int where _ >= 0 and _ <= 10}:
            (n if n <= 10 else 0) if n >= 0 else 0

        f(12)"},
    0
)]
#[case::postcondition_naming_parameters(
    indoc! {"
        def max_of(a: Int, b: Int) => {Int where _ >= a and _ >= b}:
            a if a >= b else b

        max_of(3, 5)"},
    5
)]
#[case::branch_block(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            if n >= 0:
                k = n
                k
            else:
                0

        clamp(7)"},
    7
)]
#[case::statement_before_the_chain(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            z = 0
            n if n >= z else z

        clamp(7)"},
    7
)]
#[case::annotated_binding(
    indoc! {"
        def f(n: Int) => Int:
            x: {Int where _ >= 0} = n if n >= 0 else 0
            x

        f(-3)"},
    0
)]
#[case::binding_in_the_branch(
    indoc! {"
        def f(n: Int) => Int:
            if n >= 0:
                x: {Int where _ >= 0} = n
                x
            else:
                0

        f(3)"},
    3
)]
#[case::result_naming_a_parameter(
    indoc! {"
        def first(a: Int, b: Int) => {Int where _ >= a}:
            a

        first(3, 1)"},
    3
)]
#[case::argument(
    indoc! {"
        def half(n: Int, d: {Int where _ > 0}) => Int:
            n // d

        def f(n: Int, d: Int) => Int:
            half(n, d) if d > 0 else 0

        f(10, 2)"},
    5
)]
#[case::field_argument(
    indoc! {"
        def need(v: {Int where _ > 0}) => Int:
            v

        def f(p: {a: Int, b: Int}) => Int:
            need(p.a) if p.a > 0 else 0

        f((a=3, b=1))"},
    3
)]
#[case::exponent(
    indoc! {"
        def power(b: Int, e: Int) => Int:
            b ** e if e >= 0 else 1

        power(2, 10)"},
    1024
)]
#[case::method_argument(
    indoc! {"
        type Cents = Int

        def Cents::percent_off(self, pct: {Int where 0 <= _ and _ <= 100}) => Cents:
            Cents::new(self.extract() * (100 - pct) // 100)

        def discounted(price: Cents, pct: Int) => Cents:
            price.percent_off(pct) if 0 <= pct and pct <= 100 else price

        discounted(Cents::new(200), 25).extract()"},
    150
)]
#[case::conjunct_beside_a_call(
    indoc! {"
        def total(n: Int) => Int:
            sum([k * n for k in [1, 2]])

        def power(b: Int, e: Int) => Int:
            b ** e if total(e) < 100 and e >= 0 else 1

        power(2, 10)"},
    1024
)]
#[case::and_conjunct_beside_a_call(
    indoc! {"
        def total(n: Int) => Int:
            sum([k * n for k in [1, 2]])

        def big(b: Int, e: Int) => Bool:
            total(e) < 100 and e >= 0 and b ** e > 1000

        1 if big(2, 10) else 0"},
    1
)]
fn guard_holds_in_its_branch(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

// What a guard does not establish is refused as it would be without the guard.
#[rstest]
#[case::guard_too_weak(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            n if n >= -1 else 0

        clamp(5)"},
    "Annotation mismatch: annotated as {Int where _ >= 0}, but inferred as Int"
)]
#[case::guard_on_the_other_branch(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            0 if n >= 0 else n

        clamp(5)"},
    "Annotation mismatch: annotated as {Int where _ >= 0}, but inferred as Int"
)]
#[case::earlier_guard_rejects_too_little(
    indoc! {"
        def pick(n: Int) => {Int where _ > 10}:
            if n > 20:
                n
            elif n > 5:
                n
            else:
                11

        pick(15)"},
    "Annotation mismatch: annotated as {Int where _ > 10}, but inferred as Int"
)]
#[case::computed_value(
    indoc! {"
        def dec(n: Int) => {Int where _ >= 0}:
            n - 1 if n >= 1 else 0

        dec(5)"},
    "Annotation mismatch: annotated as {Int where _ >= 0}, but inferred as Int"
)]
#[case::bound_conditional(
    indoc! {"
        def clamp(n: Int) => {Int where _ >= 0}:
            m = n if n >= 0 else 0
            m

        clamp(5)"},
    "Annotation mismatch: annotated as {Int where _ >= 0}, but inferred as Int"
)]
#[case::left_operand(
    indoc! {"
        def need(v: {Int where _ > 0}) => Int:
            v

        def f(n: Int) => Int:
            1 if need(n) > 3 and n > 0 else 0

        f(5)"},
    "Type mismatch for this call: expected {Int where _ > 0}, found Int"
)]
#[case::written_in_the_branch(
    indoc! {"
        def need(v: {Int where _ >= 0}) => Int:
            v

        def f(n: Int) => Int:
            x: Mut(Int) := n
            if x >= 0:
                x := x - 10
                need(x)
            else:
                0

        f(5)"},
    "Type mismatch for this call: expected {Int where _ >= 0}, found Int"
)]
fn guard_does_not_establish(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A function whose parameter demands a positive value, ahead of each program that calls it.
const NEED: &str = indoc! {"
    def need(v: {Int where _ > 0}) => Int:
        v

"};

// A guard holds of a value whose type is still an inference variable where the check runs: an
// unannotated function's parameter, or a comprehension binder over one. Each call passes a value
// the demand refuses to an arm the guard rules out.
#[rstest]
#[case::parameter(
    indoc! {"
        def f(x):
            need(x) if x > 0 else 0

        f(-2) + f(3)"},
    3
)]
#[case::parameter_other_spelling(
    indoc! {"
        def f(x):
            need(x) if x >= 1 else 0

        f(-2) + f(3)"},
    3
)]
#[case::comprehension_binder(
    indoc! {"
        def f(xs):
            sum([(need(x) if x > 0 else 0) for x in xs])

        f([1, -2, 3])"},
    4
)]
#[case::elif(
    indoc! {"
        def f(x):
            if x <= 0:
                0
            elif x < 10:
                need(x)
            else:
                1

        f(-2) + f(3) + f(20)"},
    4
)]
#[case::and_operand(
    indoc! {"
        def f(x):
            1 if x > 0 and need(x) > 1 else 0

        f(-2) + f(3)"},
    1
)]
#[case::and_beside_another_name(
    indoc! {"
        def f(x, y):
            1 if x > 0 and y > 0 and need(x) > 1 else 0

        f(-2, 1) + f(3, 1) + f(3, 0)"},
    1
)]
#[case::or_operand(
    indoc! {"
        def f(x):
            1 if x <= 0 or need(x) > 1 else 0

        f(-2) + f(3)"},
    2
)]
fn a_guard_holds_of_an_unannotated_binder(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{NEED}{code}"), Value::int(expected));
}

// A guard too weak for the demand is refused at the call that passes the value it lets through.
#[rstest]
#[case::guard_too_weak(indoc! {"
    def f(x):
        need(x) if x > -1 else 0

    f(0)"})]
#[case::and_operand(indoc! {"
    def f(x):
        1 if x > -1 and need(x) > 1 else 0

    f(0)"})]
fn a_guard_on_an_unannotated_binder_does_not_establish(#[case] code: &str) {
    check_compile_error(
        &format!("{NEED}{code}"),
        "Type mismatch for this call: expected {Int where _ > 0}, found {Int where _ == 0}",
    );
}

// BUG: the rule that relates a list's elements to a comprehension binder over it decides a
// refinement deficit without a query, so an element `1` is refused at `{Int where _ > 0}`. Remove
// `should_panic` when that edge asks the solver as every other edge does.
#[rstest]
#[case::unguarded(indoc! {"
    def f(xs):
        sum([need(x) for x in xs])

    f([1, 3])"})]
#[case::guarded(indoc! {"
    def f(xs):
        sum([(need(x) if x >= 1 else 0) for x in xs])

    f([1, 3])"})]
#[should_panic(
    expected = "Type mismatch for this use: expected {Int where _ > 0}, found {Int where _ == 1}"
)]
fn bug_a_list_element_meets_a_binder_refinement_without_a_query(#[case] code: &str) {
    check_scalar(&format!("{NEED}{code}"), Value::int(4));
}

// A guard on a mutable variable holds of the variable's value where nothing written since the
// guard changes it. Each call passes a value the demand refuses to an arm the guard rules out.
#[rstest]
#[case::if_block(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            if x > 0:
                need(x)
            else:
                0

        f(5) + f(-1)"},
    5
)]
#[case::conditional(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            need(x) if x > 0 else 0

        f(5) + f(-1)"},
    5
)]
#[case::elif(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            if x > 100:
                1
            elif x > 0:
                need(x)
            else:
                0

        f(5) + f(-1) + f(200)"},
    6
)]
#[case::written_before_the_guard(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            x := x - 1
            if x > 0:
                need(x)
            else:
                0

        f(5) + f(1)"},
    4
)]
#[case::and_operand(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            1 if x > 0 and need(x) > 2 else 0

        f(5) + f(-1)"},
    1
)]
#[case::or_operand(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            1 if x <= 0 or need(x) > 2 else 0

        f(5) + f(-1) + f(1)"},
    2
)]
#[case::in_a_loop(
    indoc! {"
        def f(n: Int) => Int:
            x: Mut(Int) := n
            total: Mut(Int) := 0
            for k in [1, 2]:
                if x > 0:
                    total := total + need(x) * k
            total

        f(5) + f(-1)"},
    15
)]
fn a_guard_holds_of_a_mutable_variable(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{NEED}{code}"), Value::int(expected));
}

/// A fused program computes the right operand of `and` or `or` only at the rows its left operand
/// leaves undecided. Each program divides by zero, or raises to a negative exponent, at a row the
/// left operand decides.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::filter("sum([d for d in [0, 1, 2] if d != 0 and 10 // d > 3])", 3)]
#[case::filter_or("sum([1 for d in [0, 1, 2] if d == 0 or 10 // d > 3])", 3)]
#[case::element("sum([1 if d != 0 and 10 // d > 3 else 0 for d in [0, 1, 2]])", 2)]
#[case::field(
    "sum([1 for r in [(a=0, b=1), (a=2, b=4)] if r.a != 0 and r.b // r.a > 1])",
    1
)]
#[case::loop_guard(indoc! {"
    t := 0
    for d in [0, 1, 2]:
        if d != 0 and 10 // d > 3:
            t += 1
    t"}, 2)]
#[case::outside_value(indoc! {"
    total = sum([0])
    sum([x for x in [1, 2] if total != 0 and x // total > 0])"}, 0)]
#[case::top_level(indoc! {"
    n: Int = 0
    1 if n != 0 and 10 // n > 3 else 0"}, 0)]
#[case::exponent(indoc! {"
    e: Int = -1
    1 if e >= 0 and 2 ** e > 3 else 0"}, 0)]
#[case::call(indoc! {"
    def need(n: {Int where _ > 0}) => Int:
        12 // n
    n: Int = 0
    1 if n > 0 and need(n) > 3 else 0"}, 0)]
#[case::aggregate_operand("sum([1 for d in [0, 1, 2] if d != 0 and sum([1, 2]) // d > 1])", 1)]
// The first arm computes `10 // d` at the rows where `d > 5`. The second arm's `10 // d` is that
// computation, which it reads only where `d != 0`.
#[case::sibling_arm(
    "sum([10 // d if d > 5 else (1 if d != 0 and 10 // d > 1 else 0) for d in [0, 2, 6]])",
    2
)]
fn a_right_operand_is_computed_where_the_left_leaves_the_result_open(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// A right operand that does not fuse into the program computing `and` or `or`, a comprehension or
/// a lookup over the row, is computed only at the rows where the left operand leaves the result
/// open (`src/ccl/design/optimization.md`, "`and` and `or` outside a program").
#[rstest]
#[case::comprehension(indoc! {"
    def total(n: {Int where _ != 0}) => Int:
        sum([k // n for k in [10, 20]])
    sum([1 for d in [0, 1, 2] if d != 0 and total(d) > 1])"}, 2)]
#[case::lookup(indoc! {"
    m = map([k: k * 2 for k in [10, 5]])
    def or_zero(o: Option(Int)) => Int:
        match o:
            case Option::some(v):
                v
            case Option::none:
                0
    sum([1 for d in [0, 1, 2] if d != 0 and or_zero(m[10 // d]) > 0])"}, 2)]
#[case::or(indoc! {"
    def total(n: {Int where _ != 0}) => Int:
        sum([k // n for k in [10, 20]])
    sum([1 for d in [0, 1, 2] if d == 0 or total(d) > 20])"}, 2)]
#[case::element(indoc! {"
    def total(n: {Int where _ != 0}) => Int:
        sum([k // n for k in [10, 20]])
    sum([(1 if d != 0 and total(d) > 1 else 0) for d in [0, 1, 2]])"}, 2)]
#[case::nested(indoc! {"
    def total(n: {Int where _ != 0}) => Int:
        sum([k // n for k in [10, 20]])
    sum([1 for d in [0, 1, 2] if d != 0 and (total(d) > 20 or 10 // d > 3)])"}, 2)]
#[timeout(Duration::from_secs(10))]
fn an_unfused_right_operand_is_computed_where_the_left_leaves_the_result_open(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// BUG: a comprehension that reads nothing of the rows an arm of a conditional takes, or the right
/// operand of `and`, is computed whether or not a row takes it, and divides by zero. Remove
/// `should_panic` when it is computed only once a row takes the arm.
#[rstest]
#[case::conditional(indoc! {"
    n: Int = 0
    sum([k // n for k in [10, 20]]) if n != 0 else 0"})]
#[case::and(indoc! {"
    n: Int = 0
    1 if n != 0 and sum([k // n for k in [10, 20]]) > 1 else 0"})]
#[case::function_parameter(indoc! {"
    def f(n: Int) => Int:
        sum([k // n for k in [10, 20]]) if n != 0 else 0

    f(0)"})]
#[timeout(Duration::from_secs(10))]
#[should_panic(expected = "attempt to divide by zero")]
fn bug_a_comprehension_reading_no_row_is_computed_where_no_row_takes_its_arm(#[case] code: &str) {
    check_scalar(code, Value::int(0));
}
