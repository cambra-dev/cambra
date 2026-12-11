//! User-defined functions (`def` and `lambda`), generator functions, and
//! polymorphic UDF chains (monomorphization through wrappers, diamonds, and
//! triple chains), plus nested generator functions.

use std::time::Duration;

use bit_set::BitSet;
use cambra::ccl::context::{GlobalContext, compile_program};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{ColumnValue, Consumer, Predicate, Tile, Value};
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::*;

// ---------------------------------------------------------------------------
// Regular function definitions — def f(x): body; f(arg)
// ---------------------------------------------------------------------------

// Scalar `def` calls (single- and multi-arg) work end-to-end via the
// uncurried definition/call shape and the inline pass for scalar UDFs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    def inc(x):
        x + 1
    inc(4)"#}, Value::int(5))]
#[case(indoc::indoc! {r#"
    def add(x, y):
        x + y
    add(3, 4)"#}, Value::int(7))]
fn test_function_def_scalar(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::result_context(
    indoc! {"
        def f(k: Int):
            []
        xs: _ |=> Int = f(2)
        ys: _ |=> String = f(2)
        sum(xs) + sum([1 for y in ys])
    "},
    Value::int(0),
)]
#[case::lexical_capture(
    indoc! {"
        base = 3
        def f(k):
            k + base
        def g(base):
            f(base)
        g(4)
    "},
    Value::int(7),
)]
#[case::local_boxed_collection(
    indoc! {"
        def f(choice):
            xs: List(Int) = box([1, 2]) if choice else box([4])
            [x + 1 for x in xs]
        sum(f(True)) + sum(f(False))
    "},
    Value::int(10),
)]
#[case::call_in_a_collection_predicate(
    indoc! {"
        def above(x, k):
            x > k
        def f(k):
            [x for x in [1, 2, 3] if above(x, k)]
        sum(f(1))
    "},
    Value::int(5),
)]
#[case::nested_capture(
    indoc! {"
        def f(a):
            def g(b):
                a + b
            g(1)
        f(2) + f(3)
    "},
    Value::int(7),
)]
fn specialization_with_a_scalar_input(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::product(
    indoc! {"
        def f(p):
            p.0 + p.1
        f((1, 2))
    "},
    Value::int(3),
)]
#[case::collection(
    indoc! {"
        def f(xs):
            sum(xs)
        f([1, 2, 3])
    "},
    Value::int(6),
)]
#[case::nominal(
    indoc! {"
        type Counter = Int
        def same(x):
            x
        same(Counter::new(3)).extract()
    "},
    Value::int(3),
)]
fn specialization_with_a_closed_structural_input(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A function passed as an argument reaches its call. In a multi-argument function the
// parameter is a component of the argument tuple, so the call's callee is a projection of
// that tuple until the inliner folds it (`src/ccl/design/optimization.md`, "Functions held
// in products"). Each multi-argument case panicked at run time before the fold.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::sole_parameter(
    indoc! {"
        def inc(x):
            x + 1
        def apply_to(h):
            h(1)
        apply_to(inc)
    "},
    Value::int(2),
)]
#[case::function_first(
    indoc! {"
        def inc(x):
            x + 1
        def apply_to(h, v):
            h(v)
        apply_to(inc, 1)
    "},
    Value::int(2),
)]
#[case::function_second(
    indoc! {"
        def inc(x):
            x + 1
        def apply_to(v, h):
            h(v)
        apply_to(1, inc)
    "},
    Value::int(2),
)]
#[case::lambda_argument(
    indoc! {r"
        def apply_to(h, v):
            h(v)
        apply_to(\x -> x + 1, 1)
    "},
    Value::int(2),
)]
#[case::two_functions(
    indoc! {"
        def inc(x):
            x + 1
        def dbl(x):
            x * 2
        def apply_to(f, g):
            g(f(3))
        apply_to(inc, dbl)
    "},
    Value::int(8),
)]
fn test_function_passed_as_an_argument(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A callee may be an expression that names its function statically: the result of a
// call, or a lambda.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::curried_chain(
    indoc! {r"
        def add(x):
            \y -> x + y
        add(1)(2)
    "},
    Value::int(3),
)]
#[case::lambda_in_call_position(r"(\x -> x + 1)(41)", Value::int(42))]
fn test_expression_callee(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A callee that is none of a name, a field, a call or a lambda is refused at lowering. A
/// conditional is one, and it would choose its function at run time, which a function has
/// no run-time value to do.
#[test]
fn a_callee_chosen_by_a_conditional_is_refused() {
    check_compile_error(
        indoc! {"
            def inc(x):
                x + 1
            def dbl(x):
                x * 2
            c = True
            (inc if c else dbl)(5)
        "},
        "a called expression must be a name, a field (`(r.f)(x)`), a call",
    );
}

/// A call applies a function, not a collection, even where the collection's keys fit the
/// argument (`docs/chl-spec.md`, "3.8 Function calls"): a collection is looked up.
#[test]
fn calling_a_collection_is_refused() {
    check_compile_error(
        indoc! {"
            pub def go(c: Int |=> Int) => Int:
                c(1)
            1
        "},
        "a compute function ⇒ and a data collection ⤇ met at one position",
    );
}

// A callee lowering accepts by its shape still refers to a function chosen at run time when
// the function it reaches depends on data: the inliner leaves a conditional, or an element
// of a collection, in call position. The refusal underlines the call.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::call_result(
    indoc! {"
        def pick(c):
            inc if c else dbl
        pick(c)(5)
    "},
    "pick(c)(5)",
)]
#[case::field(
    indoc! {"
        r = (f=inc if c else dbl, k=10)
        (r.f)(r.k)
    "},
    "(r.f)(r.k)",
)]
#[case::field_of_a_conditional_record(
    indoc! {"
        r = (f=inc,) if c else (f=dbl,)
        (r.f)(5)
    "},
    "(r.f)(5)",
)]
#[case::bound_name(
    indoc! {"
        g = inc if c else dbl
        g(5)
    "},
    "g(5)",
)]
#[case::call_result_in_a_comprehension(
    indoc! {"
        def pick(c):
            inc if c else dbl
        sum([pick(x > 1)(x) for x in [1, 2, 3]])
    "},
    "pick(x > 1)(x)",
)]
#[case::element_of_a_collection("sum([g(1) for g in [inc, dbl]])", "g(1)")]
fn a_call_to_a_function_chosen_at_run_time_is_refused(#[case] code: &str, #[case] site: &str) {
    use cambra::ccl::context::CompileError;
    let code = format!(
        "{}{code}",
        indoc! {"
            def inc(x):
                x + 1
            def dbl(x):
                x * 2
            c = True
        "}
    );
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let Err(errs) = compile_program(&mut ctx, &LoadedProgram::test(&code), consumer) else {
        panic!("expected a compile error, but the program compiled");
    };
    let [CompileError::Unsupported { message, span, .. }] = errs.as_slice() else {
        panic!("expected one unsupported-program error, got {errs:?}");
    };
    assert!(
        message.contains("the function this call reaches depends on run-time data"),
        "{message}"
    );
    assert_eq!(&code[span.start..span.end], site);
}

/// A function of no parameters is called with no arguments, which apply it to the unit
/// (`docs/chl-spec.md`, "3.8 Function calls").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_def(indoc! {"
    def zero() => Int:
        0
    zero() + 1
"}, Value::int(1))]
#[case::a_block_body(indoc! {"
    def total():
        xs = [1, 2, 3]
        sum(xs) * 2
    total()
"}, Value::int(12))]
#[case::a_lambda(indoc! {"
    three = \\ -> 3
    three() + three()
"}, Value::int(6))]
#[case::in_an_iteration(indoc! {"
    def two():
        2
    sum([x * two() for x in [1, 2, 3]])
"}, Value::int(12))]
#[case::an_associated_function(indoc! {"
    type Price = Int
    def Price::zero() => Price:
        Price::new(0)
    Price::zero().extract() + 5
"}, Value::int(5))]
#[case::a_trait_function(indoc! {"
    type Circle = Int
    trait One(S):
        def one() => S
    instance One(Circle):
        def one() => Circle:
            Circle::new(1)
    summon(One(Circle))::one().extract() + 1
"}, Value::int(2))]
#[case::a_field(indoc! {"
    r = (f=\\ -> 4, n=1)
    (r.f)() + r.n
"}, Value::int(5))]
fn a_function_of_no_parameters(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A function takes its parameter list, and a tuple is one value: a function of a pair takes
/// the pair, and a parameter list is written as a function type's domain
/// (`docs/chl-spec.md`, "Parameter lists").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_pair_passed_whole(indoc! {"
    def sum_of(p):
        p.0 + p.1
    pair = (3, 4)
    sum_of(pair) + sum_of((1, 2))
"}, Value::int(10))]
#[case::a_written_parameter_list(indoc! {"
    def add(a: Int, b: Int) => Int:
        a + b
    f: (Int, Int) => Int = add
    f(1, 2)
"}, Value::int(3))]
#[case::a_written_empty_list(indoc! {"
    def zero() => Int:
        0
    f: () => Int = zero
    f() + 1
"}, Value::int(1))]
#[case::a_parameter_list_through_a_parameter(indoc! {"
    def apply(f: (Int, Int) => Int, a: Int, b: Int) => Int:
        f(a, b)
    apply(\\x, y -> x * y, 3, 4)
"}, Value::int(12))]
fn a_parameter_list_is_not_a_tuple(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A type outside a function's scope holds the function as a type `let`
/// (`src/ccl/design/type-inference.md`, "A type `let`"): the group keys' refinement reads
/// `lines`, whose definition calls `add`. Inlining discharges that `let` as it substitutes `add`
/// in the tree, so the call in the type reduces as well. Before, the call was left there naming
/// `add`'s parameter list, and the program was refused.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_function_called_in_a_type_outside_its_scope() {
    check_tile(
        indoc! {r#"
            customers = [(name="cy", n=1)]
            def add(a, b):
                a + b
            lines = [(name=c.name, total=add(c.n, 150)) for c in customers]
            [sum([l.total for l in g]) for g in groupby(lines, \l -> l.name)]
        "#},
        Tile::data_function(
            Tile::Scalar(ColumnValue::Strings(vec!["cy".into()])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![151]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A call passes exactly as many arguments as its function has parameters, so a tuple does not
/// spread over a parameter list and a list does not pack into a tuple.
#[rstest]
#[case::a_pair_to_two_parameters(indoc! {"
    def add(a: Int, b: Int) => Int:
        a + b
    pair = (1, 2)
    add(pair)
"}, "`add` takes 2 arguments, got 1")]
#[case::two_arguments_to_a_pair(indoc! {"
    def sum_of(p):
        p.0 + p.1
    sum_of(1, 2)
"}, "`sum_of` takes 1 argument, got 2")]
#[case::an_argument_to_none(indoc! {"
    def zero() => Int:
        0
    zero(1)
"}, "`zero` takes 0 arguments, got 1")]
#[case::two_parameters_where_a_pair_is_taken(indoc! {"
    def add(a: Int, b: Int) => Int:
        a + b
    f: {Int, Int} => Int = add
    f((1, 2))
"}, "annotated as {Int, Int} => Int, but inferred as (Int, Int) => Int")]
#[case::a_list_keying_a_collection(indoc! {"
    m: (Int, Int) |=> Int = [(1, 2): 3]
    1
"}, "a collection is keyed by one value, not a parameter list")]
fn a_call_passes_its_function_s_parameter_list(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

// A polymorphic UDF applied at two *distinct* argument types in the same
// program, end-to-end. `x == x` is `∀α. α → Bool`, so the two calls have
// incompatible domains (Int vs String) — under a monomorphic `let` they would
// collide (`IncompatibleBounds`). Let-generalization + use-site monomorphization
// must specialize each call independently. `x == x` is deliberately *not* the
// identity (which lowering β-reduces away before inference), so a real `let f`
// survives to the solver and exercises the splice path. Both results are `Bool`,
// so they combine to a checkable scalar.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_function_def_polymorphic_used_at_two_types() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        f(1) and f("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// Two calls at the same *base* types but different argument literals. Every
// literal carries its own singleton, so the two uses instantiate the UDF at
// genuinely different refined types and must not share a specialization — the
// clone's interior is resolved against the argument that pinned it, so a shared
// clone would carry one call's argument type at the other's call site.
//
// These are regression guards for a specialization memo keyed on a *resolved
// type*: because a domain resolves from its upper bounds, an argument's refinement
// (a lower bound) was invisible in the key exactly where the definition body
// supplied something concrete, so a difference confined to such a position keyed
// equal. `\a, b -> a + b` at `(1, 2)` and `(1, 5)` both keyed on
// `((1, Int) ⇒ Int)`, shared a clone typing `.1` as `2`, and the post-inline
// consistency wall then panicked ("Type mismatch for this call: expected 5, found
// 2"). `SpecKey` reads both bound directions, so the two key apart.
//
// The controls matter as much as the cases: a difference in the *first* argument
// always keyed apart (its refinement reached the key), and two identical calls must
// still **share** — the fix must not degrade into cloning per call site.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Differs only in the second argument — the position the old key could not see.
#[case(indoc::indoc! {r#"
    h = \a, b -> a + b
    h(1, 2) + h(1, 5)"#}, Value::int(9))]
// Differs in the first argument: keyed apart even before the fix.
#[case(indoc::indoc! {r#"
    h = \a, b -> a + b
    h(2, 1) + h(5, 1)"#}, Value::int(9))]
// Three call sites, two of them differing only in an invisible position.
#[case(indoc::indoc! {r#"
    h = \a, b -> a + b
    h(1, 2) + h(1, 5) + h(1, 9)"#}, Value::int(19))]
// Identical calls: one specialization, shared.
#[case(indoc::indoc! {r#"
    h = \a, b -> a + b
    h(1, 2) + h(1, 2)"#}, Value::int(6))]
// A single-argument UDF, where the shared clone's body carried the first call's
// singleton on its parameter reference (`λ x : Int → x:<1> + 1`). That happened
// to compile to the right answer, so this case pins the *result* while the
// unit-level `SpecKey` tests pin the keying.
#[case(indoc::indoc! {r#"
    f = \x -> x + 1
    f(1) + f(2)"#}, Value::int(5))]
fn test_polymorphic_udf_calls_differing_only_in_a_literal(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Generator functions — def f(xs): for x in xs: yield expr
// ---------------------------------------------------------------------------

// End-to-end tests for calling list-producing user-defined functions (generator
// `def`s). Lowering is covered by unit tests in `src/ccl/lower.rs`; these check
// that inference, pre-lambda-elim inline
// (`ccl::inline::inline_non_iterable_lambdas`), lambda elimination, and operator
// conversion all compose correctly.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Simple map: yield x * 2
#[case(
    indoc::indoc! {r#"
        def doubles(xs):
            for x in xs:
                yield x * 2
        doubles([1, 2, 3])"#},
    make_int_list(&[2, 4, 6])
)]
// Same generator, but its result is *bound* to a variable before use
// (`y = doubles(...)` then `y`) rather than called inline. `inline` expands
// the call to `let y = (let __result = defer in … __result) in y`, and
// `channelize::lift_defer` lifts the inner result-defer scope out so the
// feeds land on `y`. The inline form above never reaches that path, so this
// case is its regression guard.
#[case(
    indoc::indoc! {r#"
        def doubles(xs):
            for x in xs:
                yield x * 2
        y = doubles([1, 2, 3])
        y"#},
    make_int_list(&[2, 4, 6])
)]
// A UDF that binds another generator's result to a local and returns it
// (`def wrap(xs): z = doubles(xs); z`). After inlining, `y = wrap(...)`
// becomes `let y = (let z = <doubles inlined> in z) in y` — the inner
// bound-expr contains a defer but is not itself `Defer`, so
// `channelize`'s defer-returning-let *collapse* fires (surfacing the inner
// defer for a subsequent `lift_defer`). Regression guard for that path.
#[case(
    indoc::indoc! {r#"
        def doubles(xs):
            for x in xs:
                yield x * 2
        def wrap(xs):
            z = doubles(xs)
            z
        y = wrap([1, 2, 3])
        y"#},
    make_int_list(&[2, 4, 6])
)]
// Map with captured parameter
#[case(
    indoc::indoc! {r#"
        def add_to(xs, n):
            for x in xs:
                yield x + n
        add_to([1, 2, 3], 10)"#},
    make_int_list(&[11, 12, 13])
)]
// A list-returning UDF over a *literal* argument, with a body that imposes
// nothing on that parameter (`yield k`, not `yield x + k`). The UDF is
// therefore generalized in `k`, so use-site monomorphization specializes its
// domain to the type actually flowing in — a literal's singleton,
// `{Int | __elem == 10}` — and coalesce's `refresh_lambda_param_slot` copies
// that refinement into the outer lambda's `param.ty`. This is what makes the
// refined-outer-parameter branch of `ccl::inline::inline_and_beta_reduce`
// (and its hard, release-mode `assert!`) live on an ordinary call path: the
// assert passes only because the argument's own type carries the very
// refinement the parameter demands, so beta-reduction *discharges* the
// precondition instead of dropping it. Contrast `add_to` above, where
// `x + n` forces `n` to plain `Int` and the parameter is unrefined.
#[case(
    indoc::indoc! {r#"
        def rep(k):
            for x in [1, 2, 3]:
                yield k
        rep(10)"#},
    make_int_list(&[10, 10, 10])
)]
// Filter via if-guard. The generator body's filter-feed lowers to a
// refined-source channel whose domain carries the bare element predicate
// `__elem ▷ source ▷ (λ x → x > n)` (the same form a filtered comprehension
// builds), so planning reifies it into an `IterateExtent` + `Restrict` and
// only guard-passing elements are yielded.
#[case(
    indoc::indoc! {r#"

        def positives(xs):
            n = 0
            for x in xs:
                if x > n:
                    yield x
        positives([-1, 2, -3, 4])"#},
    Tile::data_function(Tile::Scalar(ColumnValue::UInts(vec![1, 3])), Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 4]))), Predicate::True, BitSet::new())
)]
fn test_generator_function(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// Mutability design notes, §4b — generator with loop-carried mutable state.  The body
// mutates a pre-loop variable (`total += item`) and yields its updated
// value each iteration, producing a running-total stream.  This routes
// through the causal `LetRec` the unified phase emits (recognized onto the
// `Transact`, then the induction store), with the yield-defer hoisted out as a
// `__to_*` feed field on the history record.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        def running_totals(items):
            total := 0
            for item in items:
                total += item
                yield total
        running_totals([1, 2, 3, 4])"#},
    make_int_list(&[1, 3, 6, 10])
)]
fn test_generator_with_loop_carried_mutation(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// Generator function composed with aggregate: sum(doubles([1, 2, 3])) == 12
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"
        def doubles(xs):
            for x in xs:
                yield x * 2
        sum(doubles([1, 2, 3]))"#},
    Value::int(12)
)]
fn test_generator_function_with_aggregate(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// F2 (PR #227) — a generator UDF that is *polymorphic over its element type*
// (`yield 1` ignores the element, so `ones : ∀α. [α] ⇒ [Int]`), applied at two
// *distinct* element types in one program. The old generator carve-out kept
// such UDFs monomorphic and shared, so the `Int`-list and `String`-list calls
// collided into one parameter (`IncompatibleBounds`) and the program failed to
// compile. Per-type monomorphization specializes the generator once per element
// type — and because its domain is iterable, `inline` leaves each specialization
// *cached* rather than duplicating it — so both calls compile and run. Summing
// the two `[Int]` results (3 ones + 2 ones) gives a single checkable scalar.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_generator_polymorphic_over_element_type() {
    let code = indoc::indoc! {r#"
        def ones(xs):
            for x in xs:
                yield 1
        sum(ones([1, 2, 3])) + sum(ones(["a", "b"]))"#};
    check_scalar(code, Value::int(5));
}

// ---------------------------------------------------------------------------
// Chained monomorphization — a polymorphic UDF used only inside another
// polymorphic UDF's definition. Such a use becomes concrete only inside the
// wrapper's per-type clones, so it specializes during each clone's re-entrant
// coalesce, against the inner binding's still-in-scope frame. The wrapper
// bodies below are structural (a real call, not a bare variable), so no
// pre-inference beta-reduction rescues the chain.
// ---------------------------------------------------------------------------

// Scalar poly-calls-poly at two concrete use types — the chained variant of
// `test_function_def_polymorphic_used_at_two_types`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_calls_poly_at_two_types() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        g = \y -> f(y)
        g(1) and g("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// An empty list's element is pinned to a type the operators reading it accept. Here
// the read is inside a generalized definition, so the obligation watches the
// comparison's operand variable there rather than the element variable, which sits in
// the enclosing scope. Called and uncalled.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::called("sum(f(1))", Value::int(0))]
#[case::uncalled("1", Value::int(1))]
fn test_empty_list_read_inside_a_generalized_definition(
    #[case] tail: &str,
    #[case] expected: Value,
) {
    let code = indoc! {r"
        xs = []
        def f(a):
            [x for x in xs if x == a]
    "};
    check_scalar(&format!("{code}{tail}"), expected);
}

// A lambda whose parameter nothing reads takes the parameter type of the function it is
// joined with: the other branch's `+` requires `Int` of `y`. `f` is not called, which
// is what leaves `x` with no value either.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_unread_lambda_parameter_takes_its_type_from_the_join() {
    check_scalar(
        indoc! {r"
            c = True
            f = (\x -> 1) if c else (\y -> y + 2)
            3
        "},
        Value::int(3),
    );
}

// A definition sound alone whose body a use's types fail: `a if c else "s"` joins
// `a` with `String`, which has a type until a use makes `a` an `Int`. The pin
// succeeds, since `x` is not in the signature, so the error the specialization
// raises is the use's, and is reported at the use.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_error_a_use_causes_in_the_body_is_reported_at_the_use() {
    let code = indoc! {r#"
        def f(c, a):
            x = a if c else "s"
            a
        f(True, 2)
    "#};
    check_compile_error(code, "Conflicting Types: Int | String");
    check_compile_error(code, "[<test>:4:1]");
}

#[test]
fn a_reemitted_argument_keeps_its_contribution_origin() {
    use cambra::ccl::context::CompileError;
    let code = indoc! {r#"
        def f(a):
            x = a if a > 0 else "s"
            1
        f(1)
    "#};
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let Err(errors) = compile_program(&mut ctx, &LoadedProgram::test(code), consumer) else {
        panic!("the inconsistent body must be rejected");
    };
    let [CompileError::Infer { related, .. }] = errors.as_slice() else {
        panic!("expected one inference error, got {errors:?}");
    };
    let contributions: Vec<_> = related
        .iter()
        .filter(|(_, label)| label.starts_with("contributes {Int"))
        .map(|(span, _)| span.start)
        .collect();
    assert_eq!(contributions, [code.rfind("f(1)").unwrap()]);
}

// A call that fails against a definition the definition alone already rejects reports the
// definition's error, at the definition: `a` is read both as a tuple and as a record.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_call_of_a_definition_wrong_alone_reports_the_definition() {
    let code = indoc! {r#"
        def f(c, a):
            y = (a.0, a.foo)
            a
        f(True, 2)
    "#};
    check_compile_error(code, "neither a tuple nor a record");
    check_compile_error(code, "[<test>:1:1]");
}

/// The source text each inference error of `code` underlines.
fn inference_error_sites(code: &str) -> Vec<String> {
    use cambra::ccl::context::CompileError;
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let Err(errs) = compile_program(&mut ctx, &LoadedProgram::test(code), consumer) else {
        panic!("expected a compile error, but the program compiled");
    };
    errs.iter()
        .map(|e| match e {
            CompileError::Infer { span, .. } => code[span.start..span.end].to_string(),
            other => panic!("expected an inference error, got {other:?}"),
        })
        .collect()
}

// An error a use causes through another definition is the outermost use's, reported at
// the use `f` of `f(2)`: `f` is sound alone, and only `f(2)` makes `b`, and so `g`'s `a`,
// an `Int`. The specialization of `g`
// that fails is the one inside `f(2)`'s clone, whose call node is a copy with no source
// position of its own.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_error_a_use_causes_through_another_definition_is_reported_at_the_outer_use() {
    let code = indoc! {r#"
        def g(c, a):
            x = a if c else "s"
            a
        def f(b):
            g(True, b)
        f(2)
    "#};
    assert_eq!(inference_error_sites(code), ["f"]);
}

// When the enclosing definition alone already makes the call fail, the error is that
// definition's, reported once at the call in its body rather than again at each use.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::called("f(1)")]
#[case::unused("1")]
fn an_error_the_enclosing_definition_causes_is_reported_in_its_body(#[case] result: &str) {
    let definition = indoc! {r#"
        def g(c, a):
            x = a if c else "s"
            a
        def f(b):
            g(True, 2)
    "#};
    let code = [definition, result].concat();
    assert_eq!(inference_error_sites(&code), ["g"]);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::different_widths("(4, 5, 6)", "Tuples of different widths meet")]
#[case::different_field_types(r#"(4, "s")"#, "The values that meet here have no common type")]
fn a_projection_in_an_unused_call_still_checks_the_whole_join(
    #[case] argument: &str,
    #[case] diagnostic: &str,
) {
    let code = indoc! {"
        def g(c, a, b):
            x = a if c else b
            x.0
        def f(unused):
            g(True, (2, 3), ARGUMENT)
        1
    "};
    check_compile_error(&code.replace("ARGUMENT", argument), diagnostic);
}

#[test]
fn a_result_annotation_does_not_hide_a_conflicting_join_in_an_unused_call() {
    check_compile_error(
        indoc! {r#"
            def g(c, a, b) => {x: Int}:
                a if c else b
            def f(unused):
                g(True, (x=2, y=3), (x=4, y="s"))
            1
        "#},
        "The values that meet here have no common type",
    );
}

#[test]
fn a_nested_definition_checks_its_captured_argument_in_an_unused_call() {
    check_compile_error(
        indoc! {r#"
            def outer(a):
                def nested(flag):
                    b = a if flag else "s"
                    flag
                1
            def f(unused):
                outer(2)
            1
        "#},
        "The values that meet here have no common type",
    );
}

#[test]
fn an_unused_nested_join_checks_the_full_types_of_captured_parameters() {
    check_compile_error(
        indoc! {r#"
            def outer(R, A <: R, B <: R, a: A, b: B, witness: R) requires A <: R, B <: R:
                def local(flag):
                    selected = a if flag else b
                    seen: R = selected
                    flag
                witness
            def caller(unused):
                x = outer((x=2, y=3), (x=4, y="s"), (x=5))
                x.x
            1
        "#},
        "Conflicting Types: Int | String",
    );
}

#[test]
fn written_subtype_bounds_only_require_the_common_supertype() {
    check_scalar(
        indoc! {r#"
            def outer(R, A <: R, B <: R, a: A, b: B, witness: R):
                witness
            x = outer((x=2, y=3), (x=4, y="s"), (x=5))
            x.x
        "#},
        Value::int(5),
    );
}

// A use that shares another use's specialization reports that specialization's error
// too: both calls instantiate `f` at the same types, so the second reuses the first's
// clone, and each call is a use whose types fail the body.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_error_a_shared_specialization_raises_is_reported_at_each_use() {
    let code = indoc! {r#"
        def f(c, a):
            x = a if c else "s"
            a
        p = f(True, 2)
        f(True, 2)
    "#};
    assert_eq!(inference_error_sites(code), ["f", "f"]);
}

// The generalized wrapper's clone reaches the inner definition's variables through multiple
// paths. FreshenCache::record_copy asserts one copy per original in debug builds.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_calls_poly_list_body() {
    let code = indoc! {r"
        f = \x -> [x for z in [1, 2]]
        g = \y -> f(y)
        sum(g(5))
    "};
    check_scalar(code, Value::int(10));
}

// Collection (comprehension) UDF chained through a poly wrapper at one
// element type.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_collection_udf_through_poly_wrapper() {
    let code = indoc::indoc! {r#"
        f = \xs -> [x for x in xs]
        g = \ys -> f(ys)
        g([1, 2, 3])"#};
    check_tile(code, make_int_list(&[1, 2, 3]));
}

// Collection UDF chained through a poly wrapper at two element types — the
// `inline`-keeps-shared path: one cached specialization per element type.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_collection_udf_through_poly_wrapper_two_element_types() {
    let code = indoc::indoc! {r#"
        f = \xs -> [1 for x in xs]
        g = \ys -> f(ys)
        sum(g([1, 2, 3])) + sum(g(["a", "b"]))"#};
    check_scalar(code, Value::int(5));
}

#[test]
fn a_collection_wrapper_preserves_each_boxs_keys() {
    check_scalar(
        indoc! {r#"
            copy = \xs -> [x for x in xs]
            wrap = \ys -> copy(ys)
            a = box([1, 2])
            b = box([3, 4, 5])
            sum(wrap(a)) + sum(wrap(b))
        "#},
        Value::int(15),
    );
}

#[test]
fn a_collection_wrapper_preserves_the_element_type_for_its_consumer() {
    check_compile_error(
        indoc! {r#"
            copy = \xs -> [x for x in xs]
            wrap = \ys -> copy(ys)
            sum(wrap(["a", "b"]))
        "#},
        "Type mismatch for `sum`: expected Int, found String",
    );
}

// Generator `def` chained through a poly wrapper at two element types — the
// chained variant of `test_generator_polymorphic_over_element_type`.
//
// The generator call sits *inside a lambda body* rather than at the statement level, so
// the defer/feed plumbing has to carry the generator's body across a binder. `channelize`
// once dropped it there — the wrapper desugared to `λ ys → λ __floated___floated_chain_0 →
// ()`, returning unit, and inference rejected `sum(wrap(...))`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_generator_def_through_poly_wrapper_two_element_types() {
    let code = indoc::indoc! {r#"
        def ones(xs):
            for x in xs:
                yield 1
        wrap = \ys -> ones(ys)
        sum(wrap([1, 2, 3])) + sum(wrap(["a", "b"]))"#};
    check_scalar(code, Value::int(5));
}

// Triple chain (poly → poly → poly) with a concrete leaf use.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_triple_poly_chain_collection() {
    let code = indoc::indoc! {r#"
            f = \xs -> [x for x in xs]
            g = \ys -> f(ys)
            h = \zs -> g(zs)
            sum(h([1, 2, 3]))"#};
    check_scalar(code, Value::int(6));
}

// Triple chain at two concrete leaf types: every layer specializes twice.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_triple_poly_chain_at_two_types() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        g = \y -> f(y)
        h = \z -> g(z)
        h(1) and h("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// Diamond: two poly wrappers over one poly base, each used at a different
// type. The base's specializations are demanded from two *distinct* freshly
// minted wrapper clones, sharing one memo.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_diamond() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        g = \y -> f(y)
        h = \z -> f(z)
        g(1) and h("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// The inner UDF used both directly (concrete in the main walk) and through a
// poly wrapper (concrete only inside the wrapper's clone).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_used_directly_and_through_wrapper() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        g = \y -> f(y)
        f(1) and g("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// N outer × M inner: the wrapper uses the inner UDF twice (param-dependent
// and concrete), and is itself used at two types. The four interior `f` uses
// collapse onto two specializations (Int, String).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_fanout_inside_wrapper() {
    let code = indoc::indoc! {r#"
        f = \x -> x == x
        g = \y -> f(y) and f("z")
        g(1) and g("foo")"#};
    check_scalar(code, Value::Bool(true));
}

// Chained variant of `test_udf_containing_filter`: the inner generalized
// definition anchors a cast-target refinement, so the wrapper-driven
// specialization exercises predicate-cell de-aliasing through *two* layers of
// cloning (the `CellRemap` retirement chains).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_filter_udf_through_poly_wrapper() {
    let code = indoc::indoc! {r#"
        f = \xs -> [x for x in xs if x > 1]
        g = \ys -> f(ys)
        g([1, 2, 3])"#};
    check_tile(
        code,
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// Chained variant of `test_udf_used_inside_filter_predicate`: the generalized
// predicate UDF's only use lives inside a refinement predicate anchored in
// *another* generalized definition — the coalesce walk reaches it through the
// wrapper clone's cast-target predicate.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_predicate_udf_used_inside_poly_wrapper_filter() {
    let code = indoc::indoc! {r#"
        p = \x -> x > 1
        g = \ys -> [y for y in ys if p(y)]
        g([1, 2, 3])"#};
    check_tile(
        code,
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// A multi-arg poly wrapper around a collection UDF (uncurrying composes with
// chaining).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_poly_chain_with_extra_param() {
    let code = indoc::indoc! {r#"
        f = \xs -> [x for x in xs]
        g = \ys, n -> sum(f(ys)) + n
        g([1, 2], 10)"#};
    check_scalar(code, Value::int(13));
}

// A generalized definition the program never exercises at a concrete type is
// an *ambiguous program*: residual inference variables reach the post-infer
// typecheck wall, which must surface a rendered diagnostic — not panic.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_unexercised_generic_definition_is_an_error_not_a_panic() {
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = indoc! {r"
        f = \x -> [x for z in [1, 2]]
        f
    "};
    let result = compile_program(&mut ctx, &LoadedProgram::test(code), consumer);
    let Err(errs) = result else {
        panic!("ambiguous (never-exercised) generic must fail with a diagnostic");
    };
    let rendered = format!("{errs:?}");
    assert!(
        rendered.starts_with("[Infer")
            && rendered.contains("Nothing determines the type of this expression"),
        "expected the residual-inference-variable wall, got: {rendered}"
    );
}

// Nested generator calls: one generator feeds into another.
// Exercises the ANF lift for defer-returning Compose sources introduced when
// `For` was replaced with `Compose+Lambda`.
#[rstest]
#[timeout(Duration::from_secs(10))]
// doubles(add_one([1,2,3])) == [4, 6, 8]
#[case(
    indoc::indoc! {r#"
        def add_one(xs):
            for x in xs:
                yield x + 1
        def doubles(xs):
            for x in xs:
                yield x * 2
        doubles(add_one([1, 2, 3]))"#},
    Tile::data_function(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])), Box::new(Tile::Scalar(ColumnValue::ints(vec![4, 6, 8]))), Predicate::True, BitSet::new())
)]
// sum(doubles(add_one([1,2,3]))) == 18
#[case(
    indoc::indoc! {r#"
        def add_one(xs):
            for x in xs:
                yield x + 1
        def doubles(xs):
            for x in xs:
                yield x * 2
        sum(doubles(add_one([1, 2, 3])))"#},
    Tile::Scalar(ColumnValue::ints(vec![18]))
)]
fn test_nested_generator_functions(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// A generator called in a filter or a group-by key: its body stays in the predicate until
/// planning lifts the predicate or the key out of it, which channelizes it.
#[rstest]
#[case::in_a_filter(indoc! {r#"
    def triples(hxs):
        for hx in hxs:
            yield hx * 3
    out = test_sink()
    out << sum([x for x in [1, 4, 7] if max(triples([1, 2])) > x + 1])
"#}, "[(): 5]")]
#[case::in_a_key(indoc! {r#"
    def triples(hxs):
        for hx in hxs:
            yield hx * 3
    out = test_sink()
    out << sum([sum(g) for g in groupby([1, 1, 2], \e -> max(triples([1, 2])) // e)])
"#}, "[(): 4]")]
#[case::in_a_key_under_a_loop(indoc! {r#"
    def triples(hxs):
        for hx in hxs:
            yield hx * 3
    out = test_sink()
    for i in [1, 2]:
        out << sum([sum(g) for g in groupby([1, 1, 2], \e -> max(triples([1, 2])) * i)])
"#}, "[4, 4]")]
fn a_generator_called_in_a_predicate(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

// ---------------------------------------------------------------------------
// Function-kind inference on a parameter
// ---------------------------------------------------------------------------

/// A parameter's `FunKind` is **inferred from the argument**, and the resolved
/// kind is read downstream.
///
/// `xs` is a parameter, so lowering has nothing to stamp its type with and
/// inference mints a `FunKind::Var`
/// (`src/ccl/design/type-inference.md`, "4.6 Data vs compute functions"). Iterating it pins that variable to the `Data` of the
/// collection passed in, and compilation *reads* the resolved kind — `inline`
/// only inlines a compute function, so a parameter left at the `Compute` default is
/// inlined as one and the program compiles to the wrong shape.
///
/// This is the one place a kind is genuinely solved rather than declared, so it
/// pins the part of the kind-variable machinery that has to stay. Deliberately
/// one level deep: the wrapper chains above cover the same fact through
/// monomorphization, and this is the minimal program that depends on it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_parameter_iterated_as_a_collection_resolves_data() {
    check_tile(
        indoc::indoc! {r#"
            f = \xs -> [x for x in xs if x > 1]
            f([1, 2, 3])"#},
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// Destructuring a function does not care which kind it is.
///
/// A filtered comprehension lowers to a `cast`, and `emit_cast` destructures the
/// cast's value to reach its domain and codomain (`Typing::as_function`). That
/// value is the comprehension's collection, `Data` by construction, so a demand
/// stamping `Compute` rejects the program — the kinds are incomparable, and
/// "what is this function's domain?" is the same question for either.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn destructuring_a_collection_does_not_demand_a_compute_function() {
    check_tile(
        "[x for x in [1, 2, 3] if x > 1]",
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// ---------------------------------------------------------------------------
// Polymorphic aliases — `g = f` (`docs/chl-spec.md`, "6.10 Polymorphic types")
// ---------------------------------------------------------------------------

// A name of a generalized binding is generalized too, so each use of the alias
// specializes the binding it names at its own types. Each case was rejected while
// an alias was monomorphic: two uses at different types conflicted, and an alias
// nothing used was left with an unresolved type.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::used_at_two_types(
    indoc! {r#"
        def add(a, b):
            a + b
        plus = add
        plus(1, 2) == 3 and plus("a", "b") == "ab"
    "#},
    Value::Bool(true),
)]
#[case::alias_of_an_alias(
    indoc! {r#"
        def add(a, b):
            a + b
        plus = add
        sum2 = plus
        sum2(1, 2) == 3 and plus("a", "b") == "ab" and add(3, 4) == 7
    "#},
    Value::Bool(true),
)]
#[case::inside_a_definition(
    indoc! {r#"
        def add(a, b):
            a + b
        def check(x):
            plus = add
            plus(x, 1) == x + 1 and plus("a", "b") == "ab"
        check(5)
    "#},
    Value::Bool(true),
)]
#[case::unused(
    indoc! {"
        def add(a, b):
            a + b
        plus = add
        1
    "},
    Value::int(1),
)]
#[case::of_a_lambda_binding(
    indoc! {r#"
        same = \x -> x == x
        also = same
        also(1) and also("s")
    "#},
    Value::Bool(true),
)]
// `g: _ = f` is the alias `g = f`: a `_` annotation states nothing.
#[case::with_a_hole_annotation(
    indoc! {r#"
        def id(x):
            x
        g: _ = id
        g(1) == 1 and g("s") == "s"
    "#},
    Value::Bool(true),
)]
fn alias_of_a_polymorphic_binding_is_polymorphic(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// An alias of a generator specializes the generator per element type, as a direct
// call does.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn alias_of_a_generator() {
    check_scalar(
        indoc! {"
            def doubled(xs):
                for x in xs:
                    yield x * 2
            twice = doubled
            sum(twice([1, 2, 3]))
        "},
        Value::int(12),
    );
}

#[test]
fn chained_generator_aliases_keep_each_calls_channel() {
    check_scalar(
        indoc! {r#"
            def ones(xs):
                for x in xs:
                    yield 1
            first = ones
            second = first
            sum(second([1, 2, 3])) + 10 * sum(second(["a", "b"]))
        "#},
        Value::int(23),
    );
}

// The alias carries the requirements of the binding it names, so a call through
// it is checked against them at the call.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn alias_carries_the_requirements_of_its_binding() {
    check_compile_error(
        indoc! {r#"
            def add(a, b):
                a + b
            plus = add
            plus(1, "s")
        "#},
        "No Addable instance",
    );
}

/// Each call through the local alias supplies the values used by the filter and
/// has the effect of evaluating it. The handler covers both calls.
#[test]
fn a_local_alias_keeps_the_returned_filter_and_its_effect() {
    check_scalar(
        indoc! {"
            def p(x):
                if x == 3:
                    raise 100 + x
                x > 1
            def keep(xs, k):
                [x + k for x in xs if p(x + k)]
            def caught(n: Int) => Int causes nothing:
                f = keep
                try:
                    sum(f([0, 1, 2], n))
                except Int as e:
                    e
            caught(7) + caught(1)
        "},
        Value::int(127),
    );
}

#[rstest]
#[case::exact("numbers: Int => Int = id")]
#[case::bounded("numbers <: (Int => Int) = id")]
fn a_written_alias_checks_its_own_domain(#[case] binding: &str) {
    let source = indoc::formatdoc! {r#"
        def id(x):
            x
        {binding}
        numbers("abc")
    "#};
    check_compile_error(&source, "expected Int, found String");
}

// An alias of a monomorphic binding stays monomorphic. `m`'s variables sit one
// level above its binding, as a generalized binding's do, so this pins that
// generalization asks whether the name is a generalized binding rather than
// reading its type's level: the alias is rejected exactly as `m` itself is.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn alias_of_a_monomorphic_binding_is_monomorphic() {
    check_compile_error(
        indoc! {r#"
            pair = (\x -> x, 1)
            m = pair.0
            g = m
            (g(1), g("s"))
        "#},
        "The values that meet here have no common type",
    );
}

// A generalized definition beside a monomorphic binding shares the binding rather than
// quantifying its variables: two uses of the definition at different types meet in the
// one binding, as two direct uses do (`src/ccl/design/type-inference.md`, "A monomorphic
// binding's variables sit at its level").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_feed(indoc! {r#"
    out: Feed(_)
    def put(x):
        out << x
        x
    put(1)
    put("s")
    out
"#})]
#[case::a_call_result(indoc! {r#"
    def id(v):
        v
    g = id(\v -> v)
    def h(y):
        g(y)
    h(1)
    h("s")
"#})]
fn a_generalized_sibling_shares_a_monomorphic_binding(#[case] code: &str) {
    check_compile_error(code, "Conflicting Types: Int | String");
}

/// A definition applied to each group of a group-by is specialized at the group's type, which
/// reads the group's key. That specialization stands under the key's binder rather than where
/// the definition does (`src/ccl/design/type-inference.md`, "A specialization stands where its
/// types are in scope"). Two uses at one type share it, and a definition the specialized one
/// calls is placed beside it.
#[rstest]
#[case::whole(
    indoc! {r#"
        def big(g):
            [z * 2 for z in g]
    "#},
    r"[big(g) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[2, 4], [2: 6, 3: 8, 4: 10], [5: 12, 6: 14, 7: 16]]]"
)]
#[case::filtered(
    indoc! {r#"
        def big(g):
            [z * 2 for z in g if z > 1]
    "#},
    r"[big(g) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 4], [2: 6, 3: 8, 4: 10], [5: 12, 6: 14, 7: 16]]]"
)]
#[case::through_a_binding(
    indoc! {r#"
        def big(g):
            h = [y for y in g if y > 1]
            [sum([y for y in h if y > x]) for x in h]
    "#},
    r"[big(g) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[1: 0], [2: 9, 3: 5, 4: 0], [5: 15, 6: 8, 7: 0]]]"
)]
#[case::with_a_second_argument(
    indoc! {r#"
        def above(g, t):
            [z for z in g if z > t]
    "#},
    r"[above(g, 2) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [[], [2: 3, 3: 4, 4: 5], [5: 6, 6: 7, 7: 8]]]"
)]
#[case::calling_another_definition(
    indoc! {r#"
        def small(g):
            [z + 1 for z in g if z > 1]
        def big(g):
            sum(small(g))
    "#},
    r"[big(g) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8], \e -> e // 3)]",
    "[(): [3, 15, 24]]"
)]
#[case::used_twice(
    indoc! {r#"
        def big(g):
            [z * 2 for z in g]
    "#},
    r"[(big(g), big(g)) for g in groupby([1, 2, 3, 4], \e -> e // 3)]",
    "[(): [(_0: [2, 4], _1: [2, 4]), (_0: [2: 6, 3: 8], _1: [2: 6, 3: 8])]]"
)]
fn a_definition_applied_to_each_group(
    #[case] definitions: &str,
    #[case] row: &str,
    #[case] expected: &str,
) {
    check_sink(
        &indoc::formatdoc!(
            r#"
            {definitions}out = test_sink()
            out << {row}
            "#
        ),
        expected,
    );
}

/// A definition's declared type parameter instantiated at nested groups, whose inner domains read
/// the outer group-by: the specialization's variable for the parameter stands where the
/// specialization does, so it may resolve to a type reading that binder
/// (`src/ccl/design/type-inference.md`, "A specialization stands where its types are in scope").
///
/// `function` defines `same` under `nested`, so its specialization stands at the definition, in the
/// scope the definition stands in. A constructor is bound around the whole module, so
/// `constructor`'s specialization stands under only the binders its placement enters, wherever
/// `Box1` is declared.
#[rstest]
#[case::function(indoc! {r#"
    nested = [groupby(grp, \x -> x > 3) for grp in groupby([1, 2, 3, 4], \x -> x > 2)]
    def same(V, x: V) => V:
        x
    n = same(nested)
"#})]
#[case::constructor(indoc! {r#"
    type Box1(V) = V

    nested = [groupby(grp, \x -> x > 3) for grp in groupby([1, 2, 3, 4], \x -> x > 2)]
    n = Box1::new(nested).extract()
"#})]
fn a_type_parameter_instantiated_at_nested_groups(#[case] code: &str) {
    check_scalar(
        &format!("{code}\nsum([sum([sum(inner) for inner in outer]) for outer in n])"),
        Value::int(10),
    );
}

#[rstest]
#[case::constructor(indoc! {"
    def read(o: Option(Int)):
        match o:
            case Option::some(n):
                def add(x):
                    x + o!
                add(3)
            case Option::none:
                0
    read(Option::some(4))
"})]
#[case::default_arm(indoc! {"
    def read(o: Option(Int)):
        match o:
            case Option::none:
                0
            case _:
                def add(x):
                    x + o!
                add(3)
    read(Option::some(4))
"})]
fn a_local_function_keeps_the_facts_of_its_defining_arm(#[case] code: &str) {
    check_scalar(code, Value::int(7));
}

#[test]
fn a_call_in_an_arm_cannot_justify_an_unwrap_in_an_outer_definition() {
    check_compile_error(
        indoc! {"
            def read(o: Option(Int)):
                def add(x):
                    x + o!
                match o:
                    case Option::some(n):
                        add(n)
                    case Option::none:
                        0
            read(Option::some(4))
        "},
        "where not _.is_none()",
    );
}

#[rstest]
#[case::payload(indoc! {"
    def total(xs):
        sum(xs)
    def read(o: Option(Int)):
        match o:
            case Option::some(n):
                total([x for x in [1, 2, 3, 4] if x > n])
            case Option::none:
                0
    read(Option::some(2))
"}, 7)]
#[case::group(indoc! {r"
    def total(xs):
        sum(xs)
    o = Option::some(1)
    match o:
        case Option::some(n):
            sum([total(g) for g in groupby([1, 2, 3, 4], \e -> e // 3)])
        case Option::none:
            0
"}, 10)]
#[case::handler(indoc! {"
    def total(xs):
        sum(xs)
    try:
        raise 2
    except Int as n:
        total([x for x in [1, 2, 3, 4] if x > n])
"}, 7)]
fn a_specialization_in_an_arm_stands_under_the_binder_it_reads(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// A definition applied under a `match` pattern's binder to a collection filtered by that binder.
#[rstest]
#[case::applied_in_place(indoc! {r"
    def big(g):
        sum([z * 2 for z in g])
    xs = [1, 2, 3, 4]
    v = `some(2)
    match v:
        case `some(t):
            big([x for x in xs if x > t])
        case `none(_):
            0
"})]
#[case::through_a_binding(indoc! {r"
    def big(g):
        sum([z * 2 for z in g])
    xs = [1, 2, 3, 4]
    v = `some(2)
    match v:
        case `some(t):
            ys = [x for x in xs if x > t]
            big(ys)
        case `none(_):
            0
"})]
fn a_definition_applied_under_a_pattern_binder_it_reads(#[case] code: &str) {
    check_scalar(code, Value::int(14));
}

/// **A specialization stands under the binders its arguments read**, not only those its resolved
/// instance reads (`src/ccl/design/type-inference.md`, "A specialization stands where its types
/// are in scope"). A comprehension over a box is keyed by its source's projected witness, which
/// the meet with `f`'s `UIntRanges` keeps where the source's candidates are dense ranges, so `g`'s
/// specialization stands under the source's binder: `ys`, or the temporary binding an inline
/// source. Filtered, the argument fails `f`'s `List` and the resolved instance's domain admits
/// nothing, so it reads no binder; the pin still gives the clone the argument, and placing it by
/// what the argument reads lets the membership refuse it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_definition_specialized_for_an_argument_reading_a_binder_stands_under_it() {
    check_scalar(
        indoc! {r"
            def f(c: List(Int)):
                sum(c)
            def g(c):
                f(c)
            ys: List(Int) = box([1, 2, 3])
            g(box([x + 1 for x in ys]))
        "},
        Value::int(9),
    );
    check_scalar(
        indoc! {r"
            def f(c: List(Int)):
                sum(c)
            def g(c):
                f(c)
            g(box([x + 1 for x in box([1, 2, 3])]))
        "},
        Value::int(9),
    );
    let msg = compile_panic(indoc! {r"
        def f(c: List(Int)):
            sum(c)
        def g(c):
            f(c)
        ys = [1, 2, 3]
        g(box([x for x in ys if x > 1]))
    "});
    let expected = "Type mismatch for collection annotation: expected List(_), found {UInt where _ < 3 and ys[_]! > 1}";
    assert!(
        msg.starts_with("compilation failed:") && msg.contains(expected),
        "expected a compile error containing {expected:?}; got: {msg}"
    );
}

/// A returned comprehension whose element and filter read a parameter beside the source,
/// called at two lengths.
#[test]
fn a_returned_comprehension_reading_a_parameter_beside_its_source() {
    check_scalar(
        indoc! {"
            def keep(xs, k):
                [x + k for x in xs if x + k > 1]
            y = sum(keep([0, 1, 2], 0)) + sum(keep([0, 1], 3))
            y
        "},
        Value::int(9),
    );
}

#[test]
fn repeated_polymorphic_filter_uses_share_their_specialization() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::names::SyntheticKind;
    use cambra::ccl::{Expr, Name, TypedExprNode};

    let code = indoc! {r#"
        p = \x -> x == x
        g = \xs -> [x for x in xs if p(x)]
        a = g([1, 2])
        b = g([1, 2])
        c = g(["a", "b"])
        sum(a) + sum(b) + sum([1 for z in c])
    "#};
    let expr = compile_to(&LoadedProgram::test(code), Phase::Infer)
        .expect("the repeated filter uses type-check");
    fn count(expr: &Expr) -> usize {
        let own = match &expr.node {
            TypedExprNode::Let { binding, .. } => usize::from(matches!(
                &binding.name,
                Name::Synthetic { kind: SyntheticKind::Mono(source), .. } if source.base() == "p"
            )),
            _ => 0,
        };
        expr.fold_children(own, |total, child| total + count(child))
    }
    assert_eq!(count(&expr), 2);
    check_scalar(code, Value::int(8));
}
