//! Miscellaneous: operator-graph fan-out absence, scalar UDFs via lambda
//! (inline pass), multi-arg UDFs, and dependent group-by lookups.

use std::time::Duration;

use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{Tile, Value};
use cambra::pretty_graph::pretty_tile_operator;
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::*;

// ---------------------------------------------------------------------------
// Operator-graph shape: no spurious fan-outs for simple binops
// ---------------------------------------------------------------------------

// Test that we don't have splits in the operator graph for simple binops
#[rstest]
#[case("[1 + x + 1 for x in [1,2,3]]")]
#[case("[(x, x).0 + 2 for x in [1,2,3]]")]
#[case("[(x, 0) for x in [1,2,3]]")]
#[case("[(a=x + 1) for x in [1,2,3]]")]
#[case("[x for x in [1,2,3] if x + 1 < 2]")]
#[case("1 + 2 + 3")]
#[case::through_a_call(indoc! {"
    def g(x: Int) => Int:
        x * 3
    [g(x) * 2 + 1 for x in [1, 2, 3]]
"})]
#[case::through_a_local(indoc! {"
    def h(x: Int) => Int:
        y = x * 3
        y + y
    [h(x) + 1 for x in [1, 2, 3]]
"})]
#[case::through_an_unwrapped_option(indoc! {"
    [r.o.unwrap_or(0) + 1 for r in [(o=Option::some(1)), (o=Option::none), (o=Option::some(3))]]
"})]
#[case::through_a_match(indoc! {"
    def doubled(o: Option(Int)) => Int:
        match o:
            case Option::some(n):
                n * 2
            case Option::none:
                -1
    [doubled(r.o) + 1 for r in [(o=Option::some(1)), (o=Option::none), (o=Option::some(3))]]
"})]
#[case::through_a_match_on_a_conditional(MATCH_ON_A_CONDITIONAL)]
#[case::through_a_three_arm_match_on_a_conditional(THREE_ARM_MATCH_ON_A_CONDITIONAL)]
#[case::through_a_match_on_a_call(MATCH_ON_A_CALL)]
#[case::through_a_match_on_a_match(MATCH_ON_A_MATCH)]
#[case::through_a_parsed_option(indoc! {r#"
    import std::string
    [string::parse_int(w).unwrap_or(0) + 1 for w in ["1", "x", "3"]]
"#})]
#[case::through_a_match_on_a_parse(indoc! {r#"
    import std::string
    def doubled(w: String) => Int:
        match string::parse_int(w):
            case Option::some(n):
                n * 2
            case Option::none:
                -1
    [doubled(w) + 1 for w in ["1", "x", "3"]]
"#})]
fn test_no_fan_outs(#[case] code: &str) {
    let loaded = LoadedProgram::test(code);
    let compiled =
        compile_program(&mut GlobalContext::default(), &loaded).unwrap_or_render(&loaded);
    let op = &compiled.main().unwrap().op;
    let op_str = pretty_tile_operator(op.as_ref());
    assert!(!op_str.contains("FanOut#"), "found fan-out in {op_str}");
}

/// A `match` on a conditional's union: lambda elimination binds the scrutinee once, and its arms
/// read the union the program built.
const MATCH_ON_A_CONDITIONAL: &str = indoc! {"
    def f(x: Int) => Int:
        match `big(x * 10) if x > 1 else `small(x):
            case `big(n):
                n + 1
            case `small(n):
                n
    [f(x) + 1 for x in [1, 2, 3]]
"};

const THREE_ARM_MATCH_ON_A_CONDITIONAL: &str = indoc! {"
    def f(x: Int) => Int:
        match `big(x * 10) if x > 2 else (`mid(x + 5) if x > 1 else `small(x)):
            case `big(n):
                n + 1
            case `mid(n):
                n * 3
            case `small(n):
                n
    [f(x) + 1 for x in [1, 2, 3]]
"};

/// A `match` on the `Option` an inlined call answers.
const MATCH_ON_A_CALL: &str = indoc! {"
    def g(x: Int) => Option(Int):
        Option::some(x * 10) if x > 1 else Option::none
    def f(x: Int) => Int:
        match g(x):
            case Option::some(n):
                n + 1
            case Option::none:
                -1
    [f(x) + 1 for x in [1, 2, 3]]
"};

/// A `match` on the union another `match` constructs.
const MATCH_ON_A_MATCH: &str = indoc! {"
    def bumped(o: Option(Int)) => Option(Int):
        match o:
            case Option::some(n):
                Option::some(n + 1)
            case Option::none:
                Option::none
    def shown(o: Option(Int)) => Int:
        match bumped(o):
            case Option::some(n):
                n * 10
            case Option::none:
                -1
    [shown(r.o) for r in [(o=Option::some(1)), (o=Option::none), (o=Option::some(3))]]
"};

/// The matches `test_no_fan_outs` fuses into one program answer each row's arm.
#[rstest]
#[case::on_a_conditional(MATCH_ON_A_CONDITIONAL, &[2, 22, 32])]
#[case::with_three_arms(THREE_ARM_MATCH_ON_A_CONDITIONAL, &[2, 22, 32])]
#[case::on_a_call(MATCH_ON_A_CALL, &[0, 22, 32])]
#[case::on_a_match(MATCH_ON_A_MATCH, &[20, -1, 40])]
fn a_fused_match_answers(#[case] code: &str, #[case] expected: &[i64]) {
    assert_eq!(run_pipeline(code), make_int_list(expected));
}

/// A `let`'s definiens fuses into one program even where its body does not: here the `match`
/// arm reading a map stops the arms fusing, and the conditional lambda elimination binds as the
/// scrutinee still converts to one program, with no `Filter` per guarded arm.
#[test]
fn a_definiens_fuses_where_its_body_does_not() {
    let code = indoc! {"
        m = map([1: 10, 2: 20, 3: 30])
        def f(x: Int) => Int:
            match `big(x * 10) if x > 1 else `small(x):
                case `big(n):
                    m[n // 10].unwrap_or(0)
                case `small(n):
                    n
        [f(x) + 1 for x in [1, 2, 3]]
    "};
    let loaded = LoadedProgram::test(code);
    let compiled =
        compile_program(&mut GlobalContext::default(), &loaded).unwrap_or_render(&loaded);
    let filters = compiled
        .operator_graph
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                node,
                cambra::interpreter::operator_graph::GraphNode::Operator { kind: "Filter", .. }
            )
        })
        .count();
    assert_eq!(
        filters,
        0,
        "{}",
        pretty_tile_operator(compiled.main().unwrap().op.as_ref())
    );
    assert_eq!(run_pipeline(code), make_int_list(&[2, 21, 31]));
}

// ---------------------------------------------------------------------------
// User-defined functions (scalar UDFs via lambda)
//
// These tests validate pre-lambda-elimination inlining of compute-function
// bindings at their call sites. Leaving a scalar-domain function as a value
// would require iteration over a non-enumerable extent during compilation.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    inc = \x -> x + 1
    inc(4)"#}, Value::int(5))]
#[case(indoc::indoc! {r#"
    double = \x -> x * 2
    double(7)"#}, Value::int(14))]
#[case(indoc::indoc! {r#"
    neg = \x -> -x
    neg(3)"#}, Value::int(-3))]
#[case(indoc::indoc! {r#"
    identity = \x -> x
    identity(42)"#}, Value::int(42))]
fn test_scalar_udf(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    is_pos = \x -> x > 0
    is_pos(5)"#}, Value::Bool(true))]
#[case(indoc::indoc! {r#"
    is_pos = \x -> x > 0
    is_pos(-1)"#}, Value::Bool(false))]
fn test_udf_bool_codomain(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
// UDF called twice: body is duplicated at each call site (acceptable trade-off).
#[case(indoc::indoc! {r#"
    f = \x -> x + 1
    f(3) + f(4)"#}, Value::int(9))]
fn test_udf_called_multiple_times(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
// Nested call: f(f(3)) → f(6) → 12
#[case(indoc::indoc! {r#"
    f = \x -> x * 2
    f(f(3))"#}, Value::int(12))]
fn test_udf_nested_calls(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// Regression: collection and scalar lets should remain unaffected by the
// inlining pass.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    x = 4
    x + 1"#}, Value::int(5))]
fn test_scalar_let_unaffected(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    xs = [1, 2, 3]
    [x * 2 for x in xs]"#}, make_int_list(&[2, 4, 6]))]
fn test_collection_let_unaffected(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// Multi-arg UDFs: lowering uncurries syntactic multi-arg lambdas into a
// single tupled-domain function, and multi-arg calls into a single Apply on
// a tupled argument. This keeps `curry` out of the tree for the common case.
// The n-arm zip arm in operator_conversion dispatches between `MakeRecord`
// (scalar upstream) and `Zip` (function upstream), so bodies with nested
// BinOps also compile cleanly under scalar call sites. Nested lambdas that
// leave an internal `curry` in the tree remain unsupported; see
// src/ccl/design/optimization.md "Limitations".
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    add = \x, y -> x + y
    add(3, 4)"#}, Value::int(7))]
#[case(indoc::indoc! {r#"
    combine = \a, b -> a * b + 1
    combine(3, 4)"#}, Value::int(13))]
#[case(indoc::indoc! {r#"
    add3 = \x, y, z -> x + y + z
    add3(1, 2, 3)"#}, Value::int(6))]
#[case(indoc::indoc! {r#"
    mix = \x, y, z -> x * y - z
    mix(4, 5, 2)"#}, Value::int(18))]
fn test_multi_arg_udf(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A comprehension filter that references an enclosing multi-arg lambda's
// parameter lowers the filter into the comprehension's `Cast::target`
// predicate with that parameter free in it. The uniform substitution engine
// rewrites type-carried predicates along with the term spine, so uncurrying
// reaches the filter and the program compiles and runs (this used to be
// `substitute_param_in_body`'s fail-loud guard).
#[test]
fn test_multi_arg_param_in_filter_predicate() {
    let code = indoc::indoc! {r#"
        data = [1, 2, 30]
        pick = \lo, hi -> sum([x for x in data if x >= lo])
        pick(8, 0)"#};
    check_scalar(code, Value::int(30));
}

// ---------------------------------------------------------------------------
// Blocks that do nothing
//
// A block's value is its last statement's (`docs/chl-spec.md`, "4. Statement semantics"), so a
// branch or an arm that does nothing is written `()`, wherever its conditional stands.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// A loop body with no accumulator: as a `match` arm that does nothing, which is the case an `if`
// can express by omitting its `else` and a `match` cannot.
#[case(
    indoc! {r#"
        good: Feed(_)
        for m in [`a(2), `b(3)]:
            match m:
                case `a(n):
                    good << n
                case `b(k):
                    ()
        sum(good)
    "#},
    Value::int(2)
)]
// The same arm in a loop body that carries an accumulator, which is lowered by the other of the
// two loop-body grammars.
#[case(
    indoc! {r#"
        acc := 0
        for m in [`a(2), `b(3)]:
            match m:
                case `a(n):
                    acc += n
                case `b(k):
                    ()
        acc
    "#},
    Value::int(2)
)]
// As a branch whose value nothing reads: an `if` branch beside a feeding `else`, a `match` arm,
// and an `except` clause, at the top level, and an `if` branch in a function body.
#[case(
    indoc! {r#"
        out: Feed(_)
        if 1 > 2:
            ()
        else:
            out << 2
        out << 1
        sum(out)
    "#},
    Value::int(3)
)]
#[case(
    indoc! {r#"
        out: Feed(_)
        v = `a(1) if 1 > 0 else `b(2)
        match v:
            case `a(_):
                out << 1
            case `b(_):
                ()
        sum(out)
    "#},
    Value::int(1)
)]
#[case(
    indoc! {r#"
        out: Feed(_)
        try:
            out << 1
            raise 3
        except Int as e:
            ()
        out << 2
        sum(out)
    "#},
    Value::int(3)
)]
#[case(
    indoc! {r#"
        def f(o: Feed(Int), x):
            if x > 0:
                ()
            else:
                o << x
            o << 100
        out: Feed(Int)
        f(&out, 1)
        f(&out, -3)
        sum(out)
    "#},
    Value::int(197)
)]
// Inside a `with begin():` block, as the arm of a `match` whose other arm writes.
#[case(
    indoc! {r#"
        b: Cell(Int) := 0
        for m in [`a(2), `b(3)]:
            with begin():
                match m:
                    case `a(n):
                        b := b + n
                    case `b(k):
                        ()
        await_final(b)
    "#},
    Value::int(2)
)]
fn a_block_that_does_nothing_is_unit(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A branch that does nothing is spelled `()` whether or not its `if` is the block's value: at the
// end of a function, and before another statement.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::as_the_value_of_its_function(
    indoc! {"
        def f(o: Feed(Int), x):
            if x > 0:
                o << x
            else:
                ()
        out: Feed(Int)
        f(&out, 1)
        f(&out, 0)
        sum(out)"},
    1
)]
#[case::before_another_statement(
    indoc! {"
        def f(o: Feed(Int), x):
            if x > 0:
                o << x
            else:
                ()
            o << 100
        out: Feed(Int)
        f(&out, 1)
        f(&out, 0)
        sum(out)"},
    201
)]
fn a_do_nothing_branch_runs_in_either_position(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

// A `with begin():` block that does nothing is refused by the transaction rule: as a loop body's
// transaction, and standing alone.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc! {r#"
        b: Cell(Int) := 0
        for i in [1, 2]:
            with begin():
                ()
        await_final(b)
    "#}
)]
#[case(
    indoc! {r#"
        b: Cell(Int) := 0
        with begin():
            ()
        await_final(b)
    "#}
)]
fn a_transaction_that_does_nothing_has_no_footprint(#[case] code: &str) {
    check_compile_error(code, "this `with begin():` block does nothing");
}

// ---------------------------------------------------------------------------
// Opaque bindings (`^=`)
// ---------------------------------------------------------------------------

/// `^=` binds and evaluates exactly as `=` does — the two differ in what a type
/// reads in the binder's place, not in what the program computes.
#[rstest]
#[case(
    indoc! {r#"
        x = 5
        y ^= x
        y ^+ y
    "#},
    Value::int(10)
)]
#[case(
    indoc! {r#"
        r = (a=7, b=9)
        v ^= r.a
        v + 1
    "#},
    Value::int(8)
)]
fn an_opaque_binding_evaluates_as_a_plain_one(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// An opaque binding no type spells is inlined like any other. The binder is
/// kept only where a type still names it — a function binding that reaches
/// planning un-inlined is an iteration site the engine has no collection for.
#[test]
fn an_opaque_binding_no_type_names_is_still_inlined() {
    check_scalar(
        indoc! {r#"
            f ^= \x -> x + 1
            f(1)
        "#},
        Value::int(2),
    );
}

#[test]
fn an_invalid_definition_called_from_a_refinement_reports_the_lowering_error() {
    check_compile_error(
        indoc! {"
            def g(y):
                return y
            def f(x: Int) => {Int where g(x) == x}:
                x
            f(3)
        "},
        "`return` is not supported: a block's value is its last statement's value",
    );
}
