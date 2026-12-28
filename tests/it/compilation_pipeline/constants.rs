//! Link-time constants (`docs/chl-spec.md`, "9.19 Constants"): `const` marks a value parameter
//! whose value is fixed once the program is linked, a binding is a constant when its
//! definition is one, a declaration's refinements name only constants, and a type reaching a
//! `const` parameter is one type per value its imports and runs give it ("Nominal type
//! identity").

use std::time::Duration;

use cambra::ccl::context::{GlobalContext, check_program};
use cambra::interpreter::Value;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;
use super::modules::{compile_errors, program, report_count};

/// A module whose type reaches its `const` parameter through a refinement, and whose other
/// type reaches it through a method. It holds state, so it is run.
const SHOP: &str = indoc! {"
    const param max_rate: Int
    limit = max_rate * 2
    pub type Capped = {Int where _ <= limit}
    pub type Tag = Int
    pub def Tag::rate(self) => Int:
        max_rate
    visits: Cell(Int) := 0
"};

/// [`SHOP`] without its state, so it is imported.
const LIBRARY: &str = indoc! {"
    const param max_rate: Int
    limit = max_rate * 2
    pub type Capped = {Int where _ <= limit}
    pub type Tag = Int
    pub def Tag::rate(self) => Int:
        max_rate
"};

/// A module that passes its own `const` parameter on to a run of `shop`.
const MID: &str = indoc! {"
    const param r: Int
    run shop(max_rate=r + 1) as s
    pub t = s::Tag::new(1)
    visits: Cell(Int) := 0
"};

/// A binding whose definition is built from literals, constants, operators and the fields of
/// records is a constant, with the value it computes.
#[rstest]
#[case::arithmetic(
    indoc! {"
        a = 3
        b = a * 2 + 1
        b
    "},
    7
)]
#[case::comparison_and_ternary(
    indoc! {"
        a = 3
        b = 10 if 1 < a < 5 else 20
        b
    "},
    10
)]
#[case::record_field(
    indoc! {"
        p = (x=2, y=3)
        q = p.x + p.y
        q
    "},
    5
)]
#[case::root_parameter(
    indoc! {"
        const param n: Int = 4
        m = n * n
        m
    "},
    16
)]
#[timeout(Duration::from_secs(10))]
fn a_constant_has_the_value_it_computes(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A root `const` parameter's default past `i64` is that integer, and so is a constant computed
/// from it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_root_parameter_past_i64_has_the_value_it_computes() {
    check_scalar(
        indoc! {"
            const param n: Int = 9223372036854775808
            m = n * n
            m
        "},
        Value::Int("85070591730234615865843651857942052864".parse().unwrap()),
    );
}

/// Lowering settles a constant body for every `def`, and a call in a body stays a call. Each
/// `def` here calls the one below twice on its result; a body that inlined each call's function
/// over its argument would square at each level, past any memory by the sixth.
#[test]
fn a_def_calling_another_twice_keeps_its_constant_body_the_size_it_is_written() {
    check_scalar(
        indoc! {"
            def f0(x: Int) => Int:
                x + x
            def f1(x: Int) => Int:
                f0(f0(x))
            def f2(x: Int) => Int:
                f1(f1(x))
            def f3(x: Int) => Int:
                f2(f2(x))
            def f4(x: Int) => Int:
                f3(f3(x))
            def f5(x: Int) => Int:
                f4(f4(x))
            1
        "},
        Value::int(1),
    );
}

/// A binding whose definition is not a constant is an ordinary value wherever no constant is
/// required, and nothing reports it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_binding_no_constant_requires_is_any_value() {
    check_scalar(
        indoc! {"
            total := 0
            limit = total + 1
            limit
        "},
        Value::int(1),
    );
}

/// A binding read where a constant is required is refused at the read when its definition
/// is not a constant, with what the definition reads beside it: a value parameter without
/// `const`, a mutable variable, a call of a function whose body reads a value the run
/// computes or takes a mutable variable, a builtin's call, a comprehension, or an operation with
/// no value.
#[rstest]
#[case::parameter(
    indoc! {"
        param n: Int = 1
        limit = n
    "},
    "`n` is a parameter without `const`"
)]
#[case::mutable(
    indoc! {"
        total := 0
        limit = total
    "},
    "`total` is a mutable variable"
)]
#[case::call_reading_a_value_the_run_computes(
    indoc! {"
        n = sum([1, 2])
        def f(x):
            x + n
        limit = f(1)
    "},
    "`f` may not be called in a constant"
)]
#[case::call_of_a_builtin("limit = sum([1, 2])\n", "builtins are not supported yet")]
#[case::call_of_a_function_taking_a_mutable_variable(
    indoc! {"
        def f(p: Mut(Int)) => Int:
            p
        limit = f(1)
    "},
    "`p` is a mutable variable the caller passes, and a function called in a constant reads \
     only values"
)]
#[case::comprehension("limit = [x for x in [1, 2]]\n", "this is not a constant")]
#[case::no_value("limit = 1 // 0\n", "`1 // 0` has no value")]
#[timeout(Duration::from_secs(10))]
fn a_constant_reads_only_constants(#[case] binding: &str, #[case] why: &str) {
    let code = formatdoc! {"
        {binding}
        type T = {{Int where _ <= limit}}
        T::new(0).extract()
    "};
    let errors = compile_errors(&program(&code, &[]));
    assert!(
        errors.contains("`limit` is not a constant, since its definition is not one"),
        "{errors}"
    );
    assert!(errors.contains(why), "{errors}");
}

/// A constant too large to compute is refused with its operands named by their size: printing
/// their digits would print hundreds of kilobytes.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_constant_too_large_to_compute_names_its_operands_by_size() {
    let errors = compile_errors(&program(
        indoc! {"
            a = 2 ** 524000
            limit = a * a
            type T = {Int where _ <= limit}
            T::new(0).extract()
        "},
        &[],
    ));
    assert!(
        errors.contains(
            "`*` of an integer of 524001 bits and an integer of 524001 bits is too large to \
             compute at compile time"
        ),
        "{errors}"
    );
    assert!(errors.len() < 4096, "{} bytes of errors", errors.len());
}

/// A function a constant calls requires and causes nothing, which inference states: a read that
/// requires a constant is refused when its term calls a function whose clause or parameter type
/// requires or causes something.
#[rstest]
#[case::an_effect_its_clause_states(
    indoc! {"
        out: Feed(Int)
        def f(x: Int) => Int causes Append(out):
            x
        limit = f(1)
        type T = {Int where _ <= limit}
        T::new(0).extract()
    "},
    "this must be a constant, and `f`, which it calls, causes Append(out)"
)]
#[case::a_read_its_parameter_type_makes(
    indoc! {"
        t := 0
        def f(n: {Int where _ <= t or True}) => Int:
            n
        limit = f(1)
        type T = {Int where _ <= limit}
        T::new(0).extract()
    "},
    "this must be a constant, and `f`, which it calls, requires Read(t)"
)]
#[case::a_run_argument(
    indoc! {"
        out: Feed(Int)
        def f(x: Int) => Int causes Append(out):
            x
        run shop(max_rate=f(5)) as eu
        1
    "},
    "this must be a constant, and `f`, which it calls, causes Append(out)"
)]
#[timeout(Duration::from_secs(10))]
fn a_function_a_constant_calls_requires_and_causes_nothing(#[case] root: &str, #[case] why: &str) {
    let errors = compile_errors(&program(root, &[("shop", SHOP)]));
    assert!(errors.contains(why), "{errors}");
}

/// A function another module exports, which a constant calls through that module's interface,
/// requires and causes nothing as the exporting module's check infers.
#[test]
fn another_modules_function_a_constant_calls_requires_and_causes_nothing() {
    let cfg = indoc! {"
        pub def g(x: Int) => Int requires Transaction:
            x
    "};
    let root = indoc! {"
        import cfg
        run shop(max_rate=cfg::g(5)) as eu
        1
    "};
    let checked = check_program(
        &mut GlobalContext::default(),
        &program(root, &[("shop", SHOP), ("cfg", cfg)]),
    );
    let errors = format!("{:?}", checked.expect_err("the run's argument is refused"));
    assert!(
        errors.contains("this must be a constant, and `g`, which it calls, requires Transaction"),
        "{errors}"
    );
}

/// `const` marks only a value parameter: not a binding, which is a constant when its
/// definition is one, and not a type parameter, which is fixed at link time already.
#[rstest]
#[case::binding(
    indoc! {"
        const limit = 1
        limit
    "},
    "`const` marks a parameter, `const param x: T`"
)]
#[case::type_parameter(
    indoc! {"
        const param T <: Int
        1
    "},
    "`T` is a type parameter, which is fixed at link time already"
)]
#[timeout(Duration::from_secs(10))]
fn const_marks_a_value_parameter(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A declaration's refinement reads a constant binding or another module's public constant,
/// qualified or through a `use` name, as the value it is.
#[rstest]
#[case::binding(
    program(
        indoc! {"
            limit = 2 * 5
            type Capped = {Int where _ <= limit}
            Capped::new(3).extract()
        "},
        &[]
    ),
    3
)]
#[case::imported(
    program(
        indoc! {"
            import cfg
            type Small = {Int where _ <= cfg::rate}
            Small::new(3).extract()
        "},
        &[("cfg", "pub rate = 5\n")]
    ),
    3
)]
#[case::used(
    program(
        indoc! {"
            import cfg use rate
            type Small = {Int where _ <= rate}
            Small::new(3).extract()
        "},
        &[("cfg", "pub rate = 5\n")]
    ),
    3
)]
#[timeout(Duration::from_secs(10))]
fn a_declaration_refines_by_a_constant(
    #[case] program: cambra::ccl::load::LoadedProgram,
    #[case] expected: i64,
) {
    check_program_scalar(&program, Value::int(expected));
}

/// A construction the constant's value refuses is refused, and so is a refinement naming an
/// imported member that is not `const`.
#[rstest]
#[case::beyond_the_constant(
    indoc! {"
        import cfg
        type Small = {Int where _ <= cfg::rate}
        Small::new(30).extract()
    "},
    "pub rate = 5\n",
    "expected {Int where _ <= 5}"
)]
#[case::tuple_position(
    indoc! {"
        import cfg
        type Small = {Int where _ <= cfg::rate}
        Small::new(30).extract()
    "},
    "pub rate = (2, 5).1\n",
    "expected {Int where _ <= 5}"
)]
#[case::tuple_element(
    indoc! {"
        import cfg
        type Small = {Int where _ <= cfg::rate}
        Small::new(30).extract()
    "},
    "pub rate = (2, 5)[1]!\n",
    "read a tuple's position with `.0`"
)]
#[case::tuple_pattern(
    indoc! {"
        import cfg
        type Small = {Int where _ <= cfg::rate}
        Small::new(30).extract()
    "},
    indoc::indoc! {r#"
        pairs = (2, 5)
        (lo, hi) = pairs
        pub rate = hi
        "#},
    "expected {Int where _ <= 5}"
)]
#[case::imported_not_a_constant(
    indoc! {"
        import cfg
        type Small = {Int where _ <= cfg::rate}
        Small::new(3).extract()
    "},
    "pub rate = len([1, 2])\n",
    "`cfg::rate` is not a constant, since its definition is not one"
)]
#[timeout(Duration::from_secs(10))]
fn a_declaration_refuses_what_its_constant_refuses(
    #[case] root: &str,
    #[case] cfg: &str,
    #[case] needle: &str,
) {
    let errors = compile_errors(&program(root, &[("cfg", cfg)]));
    assert!(errors.contains(needle), "{errors}");
}

/// A constant computes each arithmetic, comparison and `&`/`|`/`^` operator, `and` and `not`,
/// and each of their binary `^` siblings as the operator.
/// `T::new(100000)` breaks the bound, so its refusal names the value of `limit`.
#[rstest]
#[case::arithmetic("limit = ((2 + 3) * 4 - 1) * 100 + ((2 ^+ 3) ^* 4 ^- 1)\n", 1919)]
#[case::comparison("limit = 1 if 1 < 2 <= 2 == 2 > 1 >= 1 != 0 and not 2 < 2 else 0\n", 1)]
#[case::refined_comparison(
    "limit = 1 if 1 ^< 2 ^<= 2 ^== 2 ^> 1 ^>= 1 ^and not 2 ^< 2 else 0\n",
    1
)]
#[case::refined_logic("limit = 1 if (2 ^> 3 ^or 2 ^>= 2) ^and 1 ^== 1 else 0\n", 1)]
#[case::refined_logic_false("limit = 1 if 2 ^> 3 ^or 2 ^> 2 else 0\n", 0)]
#[case::floor_division("limit = 17 // 5\n", 3)]
#[case::power("limit = 2 ** 3\n", 8)]
#[case::logic("limit = 1 if ((1 < 2) & (2 < 3)) | (3 < 1) else 0\n", 1)]
#[case::xor("limit = 1 if (1 < 2) ^ (2 < 3) else 0\n", 0)]
#[case::xor_true("limit = 1 if (1 < 2) ^ (3 < 1) else 0\n", 1)]
#[timeout(Duration::from_secs(10))]
fn a_constant_computes_each_operator(#[case] binding: &str, #[case] value: i64) {
    let code = formatdoc! {"
        {binding}
        type T = {{Int where _ <= limit}}
        T::new(100000).extract()
    "};
    let errors = compile_errors(&program(&code, &[]));
    let expected = format!("expected {{Int where _ <= {value}}}");
    assert!(errors.contains(&expected), "{errors}");
}

/// A run's `const` argument is the value a constructor's refinement checks against, whether
/// the run, an import or a constant of another module gives it, or a call of a function whose
/// body is a constant over its parameters, defined above, imported or named through `use`.
#[rstest]
#[case::run(
    indoc! {"
        run shop(max_rate=5) as eu
        eu::Capped::new(3).extract()
    "},
    3
)]
#[case::import(
    indoc! {"
        import library(max_rate=5)
        library::Capped::new(3).extract()
    "},
    3
)]
#[case::imported_constant(
    indoc! {"
        import cfg
        run shop(max_rate=cfg::rate + 1) as eu
        eu::Capped::new(11).extract()
    "},
    11
)]
#[case::method(
    indoc! {"
        run shop(max_rate=5) as eu
        eu::Tag::new(1).rate()
    "},
    5
)]
#[case::used_constant(
    indoc! {"
        import cfg use rate
        run shop(max_rate=rate) as eu
        eu::Tag::new(1).rate()
    "},
    5
)]
#[case::call(
    indoc! {"
        def plus(x: Int) => Int:
            y = x + 1
            y
        def twice_plus(x: Int) => Int:
            plus(plus(x))
        run shop(max_rate=twice_plus(3)) as eu
        eu::Tag::new(1).rate()
    "},
    5
)]
#[case::imported_function(
    indoc! {"
        import cfg
        run shop(max_rate=cfg::double(3)) as eu
        eu::Tag::new(1).rate()
    "},
    6
)]
#[case::used_function(
    indoc! {"
        import cfg use double
        run shop(max_rate=double(3) + 1) as eu
        eu::Capped::new(14).extract()
    "},
    14
)]
#[timeout(Duration::from_secs(10))]
fn a_run_gives_its_constant_a_value(#[case] root: &str, #[case] expected: i64) {
    check_program_scalar(
        &program(
            root,
            &[
                ("shop", SHOP),
                ("library", LIBRARY),
                (
                    "cfg",
                    "pub rate = 5\npub def double(x: Int) => Int:\n    x * 2\n",
                ),
            ],
        ),
        Value::int(expected),
    );
}

/// A `const` argument past `i64` is the integer it writes: the type it reaches refines by it,
/// refuses a value one past it, and is the type a run whose argument computes the same integer
/// reaches.
#[rstest]
#[case::refines(
    indoc! {"
        run shop(max_rate=9223372036854775808) as eu
        eu::Capped::new(18446744073709551616).extract()
    "},
    Ok("18446744073709551616")
)]
#[case::refuses_one_past(
    indoc! {"
        run shop(max_rate=9223372036854775808) as eu
        eu::Capped::new(18446744073709551617).extract()
    "},
    Err("expected {Int where _ <= 18446744073709551616}")
)]
#[case::one_value(
    indoc! {"
        run shop(max_rate=9223372036854775808) as eu
        run shop(max_rate=9223372036854775807 + 1) as us
        def f(c: eu::Capped) => Int:
            c.extract()
        f(us::Capped::new(3))
    "},
    Ok("3")
)]
#[timeout(Duration::from_secs(10))]
fn a_constant_past_i64_is_the_integer_it_writes(
    #[case] root: &str,
    #[case] expected: Result<&str, &str>,
) {
    let program = program(root, &[("shop", SHOP)]);
    match expected {
        Ok(value) => check_program_scalar(&program, Value::Int(value.parse().unwrap())),
        Err(needle) => {
            let errors = compile_errors(&program);
            assert!(errors.contains(needle), "{errors}");
        }
    }
}

/// A construction the run's value refuses is refused, and an argument for a `const`
/// parameter must be a constant.
#[rstest]
#[case::beyond_the_value(
    indoc! {"
        run shop(max_rate=5) as eu
        eu::Capped::new(30).extract()
    "},
    "expected {Int where _ <= 10}"
)]
#[case::not_a_constant(
    indoc! {"
        x := 5
        run shop(max_rate=x) as eu
        1
    "},
    "`x` is a mutable variable, so it is not a constant"
)]
#[case::call(
    indoc! {"
        n = sum([1, 2])
        def f(x):
            x + n
        run shop(max_rate=f(5)) as eu
        1
    "},
    "`f` may not be called in a constant"
)]
#[timeout(Duration::from_secs(10))]
fn a_run_refuses_what_its_constant_refuses(#[case] root: &str, #[case] needle: &str) {
    let errors = compile_errors(&program(root, &[("shop", SHOP)]));
    assert!(errors.contains(needle), "{errors}");
}

/// Two runs reach one type exactly when their `const` arguments have one value, however each
/// writes it, a call included, and a run of a run compares by the value its arguments compute.
#[rstest]
#[case::one_value(
    indoc! {"
        run shop(max_rate=5) as eu
        run shop(max_rate=2 + 3) as us
        def f(c: eu::Capped) => Int:
            c.extract()
        f(us::Capped::new(3))
    "},
    &[("shop", SHOP)],
    3
)]
#[case::a_call(
    indoc! {"
        def plus(x: Int) => Int:
            x + 1
        run shop(max_rate=5) as eu
        run shop(max_rate=plus(4)) as us
        def f(c: eu::Capped) => Int:
            c.extract()
        f(us::Capped::new(3))
    "},
    &[("shop", SHOP)],
    3
)]
#[case::through_a_run(
    indoc! {"
        run mid(r=4) as m
        run shop(max_rate=5) as five
        def f(t: five::Tag) => Int:
            t.rate()
        f(m::t)
    "},
    &[("shop", SHOP), ("mid", MID)],
    5
)]
#[timeout(Duration::from_secs(10))]
fn runs_with_one_value_reach_one_type(
    #[case] root: &str,
    #[case] modules: &[(&str, &str)],
    #[case] expected: i64,
) {
    check_program_scalar(&program(root, modules), Value::int(expected));
}

/// Imports and runs given different values reach different types, through a refinement or
/// through a method, and a diagnostic writes each value.
#[rstest]
#[case::refinement(
    indoc! {"
        import library(max_rate=5) as eu
        import library(max_rate=6) as us
        def f(c: eu::Capped) => Int:
            c.extract()
        f(us::Capped::new(3))
    "},
    "expected library(max_rate=5)::Capped, found library(max_rate=6)::Capped"
)]
#[case::method(
    indoc! {"
        import library(max_rate=5) as eu
        import library(max_rate=6) as us
        def f(t: eu::Tag) => Int:
            t.rate()
        f(us::Tag::new(1))
    "},
    "expected library(max_rate=5)::Tag, found library(max_rate=6)::Tag"
)]
#[case::through_a_run(
    indoc! {"
        run mid(r=4) as m
        run shop(max_rate=6) as other
        def f(t: other::Tag) => Int:
            t.rate()
        f(m::t)
    "},
    "expected shop(max_rate=6)::Tag, found shop(max_rate=5)::Tag"
)]
#[timeout(Duration::from_secs(10))]
fn copies_with_different_values_reach_different_types(#[case] root: &str, #[case] needle: &str) {
    let errors = compile_errors(&program(
        root,
        &[("shop", SHOP), ("library", LIBRARY), ("mid", MID)],
    ));
    assert!(errors.contains(needle), "{errors}");
}

/// A method reaches a `const` parameter through a function of its module as it does by
/// naming it, so imports given different values reach different types.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_method_reaches_a_constant_through_a_function() {
    let errors = compile_errors(&program(
        indoc! {"
            import lib(k=1) as a
            import lib(k=2) as b
            x: a::Box = b::Box::new(1)
            x.extract()
        "},
        &[(
            "lib",
            indoc! {"
                const param k: Int
                def plus(x):
                    x + k
                pub type Box = Int
                pub def Box::get(self) => Int:
                    plus(1)
            "},
        )],
    ));
    assert!(
        errors.contains("annotated as lib(k=1)::Box, but inferred as lib(k=2)::Box"),
        "{errors}"
    );
}

/// A module whose constants divide by a `const` parameter only where it is not zero.
const CALC: &str = indoc! {"
    const param d: Int
    pub q = 10 // d if d != 0 else 0
    pub big = d != 0 and 10 // d > 1
    visits: Cell(Int) := 0
"};

/// A run's value decides a condition or a boolean operation, which leaves the other operand
/// unread, as the runtime does.
#[rstest]
#[case::ternary(
    indoc! {"
        run calc(d=0) as c
        type T = {Int where _ <= c::q}
        T::new(0).extract()
    "},
    0
)]
#[case::boolean(
    indoc! {"
        run calc(d=0) as c
        k = 1 if c::big else 0
        type T = {Int where _ <= k}
        T::new(0).extract()
    "},
    0
)]
#[timeout(Duration::from_secs(10))]
fn a_runs_value_decides_what_a_constant_reads(#[case] root: &str, #[case] expected: i64) {
    check_program_scalar(&program(root, &[("calc", CALC)]), Value::int(expected));
}

/// The module a ternary constant's refinement is declared in.
const TIERS: &str = indoc! {"
    const param m: Int
    lim = 10 if m > 3 else 1
    pub type T = {Int where _ <= lim}
    visits: Cell(Int) := 0
"};

/// A declaration's refinement reads a ternary over a `const` parameter, which takes the arm
/// each run's value decides.
#[rstest]
#[case::low(
    indoc! {"
        run tiers(m=1) as low
        low::T::new(1).extract()
    "},
    1
)]
#[case::high(
    indoc! {"
        run tiers(m=5) as high
        high::T::new(7).extract()
    "},
    7
)]
#[timeout(Duration::from_secs(10))]
fn a_refinement_reads_a_ternary_constant(#[case] root: &str, #[case] expected: i64) {
    check_program_scalar(&program(root, &[("tiers", TIERS)]), Value::int(expected));
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_ternary_constant_refuses_what_its_arm_refuses() {
    let errors = compile_errors(&program(
        indoc! {"
            run tiers(m=1) as low
            low::T::new(7).extract()
        "},
        &[("tiers", TIERS)],
    ));
    assert!(errors.contains("expected {Int where _ <= 1}"), "{errors}");
}

/// A run that gives a tuple to a `const` parameter a declaration's refinement reads is
/// refused at the run, whether the refinement reads the parameter or a constant bound to it,
/// and whether its annotation is written or `_`.
#[rstest]
#[case::annotated(indoc! {"
    const param p: {Int, Int}
    pub type T = {Int where _ <= p.0}
"})]
#[case::inferred(indoc! {"
    const param p: _
    pub type T = {Int where _ <= p.0}
"})]
#[case::through_a_constant(indoc! {"
    const param p: {Int, Int}
    q = p
    pub type T = {Int where _ <= q.0}
"})]
#[timeout(Duration::from_secs(10))]
fn a_refinement_reading_a_tuple_constant_is_refused(#[case] pairs: &str) {
    let errors = compile_errors(&program(
        indoc! {"
            run pairs(p=(5, 6)) as a
            a::T::new(3).extract()
        "},
        &[("pairs", pairs)],
    ));
    assert!(
        errors.contains(
            "`p` is `(5, 6)` here, and a declaration's refinement reads it; a tuple, a record or \
             a list constant in a declaration's refinement is not supported yet"
        ),
        "{errors}"
    );
}

/// A constant with no value is reported once, where it is computed: a refinement, a `const`
/// parameter's default or a route's address that reads it, in its module or another,
/// reports nothing more.
#[rstest]
#[case::refinement(indoc! {"
    limit = 1 // 0
    type T = {Int where _ <= limit}
    T::new(0).extract()
"})]
#[case::default(indoc! {"
    limit = 1 // 0
    const param p: Int = limit
    p
"})]
#[case::route(indoc! {r#"
    import std::http as http_api
    port = 1 // 0
    run std::http::serve(port=port, method="GET", path="/x") as http_resps
    http_resps_replies: Feed(http_api::Response)
    reqs = [request.body() for request in http_resps::requests]
    for r in reqs:
        http_resps_replies << http_api::ok_text("x")
    http_resps::respond(http_resps_replies)
"#})]
#[case::imported(indoc! {"
    import cfg
    type T = {Int where _ <= cfg::rate}
    T::new(0).extract()
"})]
#[case::used(indoc! {"
    import cfg use rate
    type T = {Int where _ <= rate}
    T::new(0).extract()
"})]
#[timeout(Duration::from_secs(10))]
fn a_constant_with_no_value_is_reported_once(#[case] code: &str) {
    let errors = compile_errors(&program(code, &[("cfg", "pub rate = 1 // 0\n")]));
    assert_eq!(report_count(&errors), 1, "{errors}");
    assert!(errors.contains("`1 // 0` has no value"), "{errors}");
}

/// A module whose `Order` reaches `max_order` through `Amount`, the type its constructor
/// holds.
const ORDERS: &str = indoc! {"
    const param max_order: Int
    pub type Amount = {Int where _ <= max_order}
    pub type Order:
        placed(Amount)
    pub def total(o: Order) => Int:
        match o:
            case Order::placed(a):
                a.extract()
"};

/// [`ORDERS`] with state, so it is run.
const ORDERS_RUN: &str = indoc! {"
    const param max_order: Int
    pub type Amount = {Int where _ <= max_order}
    pub type Order:
        placed(Amount)
    pub def total(o: Order) => Int:
        match o:
            case Order::placed(a):
                a.extract()
    visits: Cell(Int) := 0
"};

/// A type that reaches a `const` parameter through another type takes each run's value for
/// that type too, both where it is built and where a pattern reads the other type back.
#[rstest]
#[case::run(indoc! {"
    run ledger(max_order=100) as s
    s::total(s::Order::placed(s::Amount::new(5)))
"})]
#[case::import(indoc! {"
    import orders(max_order=100)
    orders::total(orders::Order::placed(orders::Amount::new(5)))
"})]
#[timeout(Duration::from_secs(10))]
fn a_type_reaches_a_constant_through_another_type(#[case] root: &str) {
    check_program_scalar(
        &program(root, &[("orders", ORDERS), ("ledger", ORDERS_RUN)]),
        Value::int(5),
    );
}

/// An argument or a default that has no value at the arguments a run of its module gives it is
/// reported once, at the statement in that module, with a label at each run of the module
/// whose arguments give it none.
#[rstest]
#[case::an_argument(
    indoc! {"
        const param r: Int
        run shop(m=10 // r) as s
        pub v = s::v
    "},
    indoc! {"
        const param m: Int
        visits := 0
        pub v = m
    "},
    "`m` has no value at this run: `10 // 0` has no value"
)]
#[case::a_default(
    indoc! {"
        const param r: Int
        run shop(m=r) as s
        pub v = s::v
    "},
    indoc! {"
        const param m: Int
        const param d: Int = 10 // m
        visits := 0
        pub v = d
    "},
    "`d` has no value at this run: `10 // 0` has no value"
)]
#[timeout(Duration::from_secs(10))]
fn a_constant_with_no_value_at_a_runs_arguments_is_labelled_at_the_run(
    #[case] mid: &str,
    #[case] shop: &str,
    #[case] message: &str,
) {
    let errors = compile_errors(&program(
        indoc! {"
            run mid(r=0) as a
            run mid(r=0) as b
            run mid(r=1) as c
            a::v + b::v + c::v
        "},
        &[("mid", mid), ("shop", shop)],
    ));
    assert!(errors.contains(message), "{errors}");
    assert!(errors.contains("mid.cambra:2:1"), "{errors}");
    assert!(errors.contains("the run `a`, whose copy fails"), "{errors}");
    assert!(errors.contains("the run `b`, whose copy fails"), "{errors}");
    assert!(!errors.contains("the run `c`"), "{errors}");
    assert_eq!(report_count(&errors), 1, "{errors}");
}

/// In a module checked alone, a read of a `const` parameter is known to be the parameter, so
/// a value built from it meets a refinement that reads it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_read_of_a_const_parameter_meets_a_refinement_that_reads_it() {
    let program = program(
        indoc! {"
            const param max_rate: Int
            pub type Capped = {Int where _ <= max_rate}
            pub def top(n: Int) => Capped:
                Capped::new(max_rate)
        "},
        &[],
    );
    check_program(&mut GlobalContext::default(), &program)
        .unwrap_or_else(|errors| panic!("{errors:?}"));
}

/// A run's `const` argument over the `const` parameters of the module checked alone is what
/// the run's predicates read, and what a read of the run's parameter is known to be, so the
/// module's own refinements over its parameters meet the run's.
#[rstest]
#[case::a_parameter("r")]
#[case::an_operation("r + 1")]
#[timeout(Duration::from_secs(10))]
fn a_runs_const_argument_over_the_modules_own_parameters_meets_its_refinements(
    #[case] argument: &str,
) {
    let shop = indoc! {"
        const param max_rate: Int
        pub type Capped = {Int where _ <= max_rate}
        pub top = Capped::new(max_rate)
        visits := 0
    "};
    let mid = formatdoc! {"
        const param r: Int
        run shop(max_rate={argument}) as a
        pub def g(n: {{Int where _ <= {argument}}}) => Int:
            a::Capped::new(n).extract()
        pub h = a::top.extract()
    "};
    check_program(
        &mut GlobalContext::default(),
        &program(&mid, &[("shop", shop)]),
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
}
