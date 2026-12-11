//! `raise` and `try` (`docs/chl-spec.md`, "Exceptions"), compiled through exception
//! elimination (`src/ccl/design/ir.md`, "Exceptions").

use super::helpers::*;
use cambra::interpreter::Value;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

/// `raise` and `try` in straight-line code: an exception ends its path, the statements before
/// it stand, and the first exception in written order escapes.
#[rstest]
#[case::writes_before_stand(indoc! {"
    t := 0
    try:
        t := 5
        raise 1
        t := 7
    except Int:
        t := t + 100
    t
"}, Value::int(105))]
#[case::reraise_to_an_outer_try(indoc! {r#"
    y = try:
            try:
                raise 1
            except Int as e:
                raise "again"
        except String as s:
            9
    y
"#}, Value::int(9))]
#[case::first_operand_wins(indoc! {"
    def f(x):
        if x > 0:
            raise x
        x
    y = try:
            f(1) + f(2)
        except Int as e:
            e
    y
"}, Value::int(1))]
#[case::and_short_circuits(indoc! {"
    def f(x):
        if x > 0:
            raise x
        True
    y = try:
            False and f(1)
        except Int as e:
            True
    y
"}, Value::Bool(false))]
#[case::raise_in_a_match_arm(indoc! {"
    def f(o):
        match o:
            case `some(v):
                v
            case `none:
                raise 0
    y = try:
            f(`none)
        except Int as e:
            e - 1
    y
"}, Value::int(-1))]
#[case::feed_after_a_raise_skipped(indoc! {"
    ys: Feed(_)
    try:
        ys << 1
        raise 0
        ys << 2
    except Int:
        ys << 3
    sum([y for y in ys])
"}, Value::int(4))]
#[case::a_nominal_exception(indoc! {"
    type Negative = {qty: Int}
    def checked(qty: Int) => Int:
        if qty < 0:
            raise Negative::new((qty=qty))
        qty
    def checked_or_zero(qty: Int) => Int:
        try:
            checked(qty)
        except Negative:
            0
    checked_or_zero(-3) * 10 + checked_or_zero(4)
"}, Value::int(4))]
#[case::an_operand_feeds_before_a_later_operand_raises(indoc! {"
    o: Feed(_)
    def g(x: Int, o: Feed(Int)) => Int:
        o << x
        x
    def f(x: Int) => Int:
        if x > 0:
            raise x
        x
    y = try:
            g(5, &o) + f(1)
        except Int as e:
            e
    y * 100 + sum(o)
"}, Value::int(105))]
#[case::a_function_raising_in_a_guard_called_twice(indoc! {"
    def p(x: Int) => Bool:
        if x == 3:
            raise x
        x > 5
    def classify(x: Int) => Int:
        if x == 1:
            10
        elif p(x):
            20
        else:
            30
    y = try:
            classify(1) + classify(7)
        except Int as e:
            e * 1000
    y
"}, Value::int(30))]
#[case::a_caught_exception_and_a_passed_one(indoc! {"
    type NotFound = {key: String}
    type Timeout = {ms: Int}
    def lookup(k: String) => Int:
        if k == \"a\":
            raise NotFound::new((key=k))
        if k == \"b\":
            raise Timeout::new((ms=50))
        1
    def safe(k: String) => Int:
        try:
            lookup(k)
        except NotFound as nf:
            0
    y = try:
            safe(\"a\") + safe(\"b\")
        except Timeout as t:
            -1
    y
"}, Value::int(-1))]
fn straight_line(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// An exception escaping a loop body: the loop raises the exception of its first raising
/// iteration, and the iterations after it contribute nothing.
#[rstest]
#[case::first_raising_iteration(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3]:
                t := t + i
                if i == 2:
                    raise i
            0
        except Int as e:
            e * 100
    t * 1000 + r
"}, 3200)]
#[case::no_iteration_raises(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3]:
                t := t + i
                if i == 9:
                    raise i
            7
        except Int as e:
            e * 100
    t * 1000 + r
"}, 6007)]
#[case::first_of_two_raises(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3, 4]:
                if i >= 2:
                    raise i * 10
                t := t + i
            0
        except Int as e:
            e
    t * 1000 + r
"}, 1020)]
#[case::write_after_a_raise_skipped(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3]:
                t := t + 1
                if i == 2:
                    raise i
                t := t + 100
            0
        except Int as e:
            e
    t * 10 + r
"}, 1022)]
#[case::caught_inside_the_body(indoc! {"
    t := 0
    for i in [1, 2, 3]:
        try:
            if i == 2:
                raise i
            t := t + i
        except Int as e:
            t := t + 100
    t
"}, 104)]
#[case::feeds_beside_an_accumulator(indoc! {"
    o: Feed(_)
    t := 0
    r = try:
            for i in [1, 2, 3]:
                t := t + 1
                o << i
                if i == 2:
                    raise i
                o << i * 100
            0
        except Int as e:
            e
    sum(o) * 10 + r + t * 1000
"}, 3032)]
#[case::a_loop_that_only_feeds(indoc! {"
    o: Feed(_)
    r = try:
            for i in [1, 2, 3]:
                o << i
                if i == 2:
                    raise i
            0
        except Int as e:
            e
    sum(o) * 10 + r
"}, 32)]
#[case::nested_loops(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3]:
                for j in [10, 20]:
                    t := t + j
                    if i == 2 and j == 20:
                        raise i
            0
        except Int as e:
            e
    t * 10 + r
"}, 602)]
#[case::a_raising_source(indoc! {"
    def src(n):
        if n > 2:
            raise n
        [1, 2]
    t := 0
    r = try:
            for i in src(5):
                t := t + i
            0
        except Int as e:
            e
    t * 10 + r
"}, 5)]
#[case::over_a_map_by_key(indoc! {"
    m = map([3: 30, 1: 10, 2: 20])
    r = try:
            for v in m:
                if v > 15:
                    raise v
            0
        except Int as e:
            e
    r
"}, 20)]
#[case::over_a_retained_boxed_map(indoc! {"
    items = box(map([3: 30, 1: 10, 2: 20]))
    r = try:
            for v in items:
                raise v
            0
        except Int as e:
            e
    r + sum(items)
"}, 70)]
#[case::feeding_from_a_boxed_map(indoc! {"
    o: Feed(_)
    r = try:
            for v in box(map([3: 30, 1: 10, 2: 20])):
                o << v
                if v == 20:
                    raise v
            0
        except Int as e:
            e
    sum(o) * 10 + r
"}, 320)]
#[case::raising_source_with_boxed_map(indoc! {"
    def src(n: Int):
        if n < 0:
            raise n
        box(map([2: 20, 1: 10]))
    r = try:
            for v in src(0):
                raise v
            0
        except Int as e:
            e
    r
"}, 10)]
fn loops(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A comprehension whose elements may raise raises the exception of its first raising
/// position, as a loop over its source would.
#[rstest]
#[case::one_generator(indoc! {"
    y = try:
            sum([f(x) for x in [1, 3, 2, 4]])
        except Int as e:
            e
    y
"}, 3)]
#[case::no_element_raises(indoc! {"
    y = try:
            sum([f(x) for x in [1, 2, 1]])
        except Int as e:
            e
    y
"}, 40)]
#[case::a_filter_skips_a_raising_position(indoc! {"
    y = try:
            sum([f(x) for x in [1, 3, 2, 4] if x != 3])
        except Int as e:
            e
    y
"}, 4)]
#[case::two_generators(indoc! {"
    y = try:
            sum([f(x * j) for x in [1, 3, 2] for j in [1, 10]])
        except Int as e:
            e
    y
"}, 10)]
#[case::a_raising_source(indoc! {"
    def g():
        raise 7
        [1, 2]
    y = try:
            sum([x for x in g()])
        except Int as e:
            e
    y
"}, 7)]
#[case::nested(indoc! {"
    y = try:
            sum([sum([f(x + j) for j in [0, 1]]) for x in [1, 2, 0]])
        except Int as e:
            e
    y
"}, 3)]
#[case::in_a_raising_loop(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3]:
                t := t + sum([f(x + i) for x in [0, 1]])
            0
        except Int as e:
            e
    t * 100 + r
"}, 3003)]
#[case::caught_in_a_loop(indoc! {"
    t := 0
    for i in [0, 1, 2, 3]:
        v = try:
                sum([f(x + i) for x in [0, 1]])
            except Int as e:
                e
        t := t + v
    t
"}, 46)]
#[case::of_pairs(indoc! {"
    y = try:
            sum([p.1 for p in [x: f(x) for x in [1, 3, 2]]])
        except Int as e:
            e
    y
"}, 3)]
// A comprehension in the element of another: each row's inner comprehension is scanned on its
// own, and the first exception in the rows' order escapes.
#[case::nested(indoc! {"
    y = try:
            sum([sum([f(v) for v in r]) for r in [[1, 2], [0, 1]]])
        except Int as e:
            e
    y
"}, 40)]
#[case::nested_raises(indoc! {"
    y = try:
            sum([sum([f(v) for v in r]) for r in [[1, 2], [4, 1]]])
        except Int as e:
            e
    y
"}, 4)]
fn comprehensions(#[case] code: &str, #[case] expected: i64) {
    let f = indoc! {"
        def f(x):
            if x > 2:
                raise x
            x * 10
    "};
    check_scalar(&format!("{f}{code}"), Value::int(expected));
}

#[test]
fn a_pure_callback_does_not_order_a_comprehension() {
    check_scalar(
        indoc! {r#"
            def total(f: (Int => Int), xs: _ |=> Int) => Int:
                sum([f(x) for x in xs])
            m = map([(a=1): 1, (a=2): 2, (a=3): 3])
            total(\x -> x, m)
        "#},
        Value::int(6),
    );
}

/// A guard that raises is evaluated only where the guards before it failed.
#[rstest]
#[case::the_first_guard(indoc! {"
    y = try:
            if p(3):
                1
            else:
                2
        except Int as e:
            e
    y
"}, 103)]
#[case::a_later_guard_reached(indoc! {"
    y = try:
            if 0 > 1:
                1
            elif p(3):
                2
            else:
                4
        except Int as e:
            e
    y
"}, 103)]
#[case::a_later_guard_not_reached(indoc! {"
    y = try:
            if 2 > 1:
                1
            elif p(3):
                2
            else:
                4
        except Int as e:
            e
    y
"}, 1)]
#[case::a_guard_that_holds(indoc! {"
    y = try:
            if p(2):
                1
            else:
                2
        except Int as e:
            e
    y
"}, 1)]
#[case::a_statement_guard(indoc! {"
    t := 0
    try:
        t := 5
        if p(3):
            t := 6
        t := 7
    except Int as e:
        t := t + e
    t
"}, 108)]
#[case::in_a_loop(indoc! {"
    t := 0
    r = try:
            for i in [1, 2, 3, 4]:
                if p(i):
                    t := t + i
            0
        except Int as e:
            e
    t * 1000 + r
"}, 2103)]
fn raising_guards(#[case] code: &str, #[case] expected: i64) {
    let p = indoc! {"
        def p(x):
            if x == 3:
                raise 100 + x
            x > 1
    "};
    check_scalar(&format!("{p}{code}"), Value::int(expected));
}

/// A handler returning the whole Int type fixes the common result. The callback
/// must therefore return an Int even when the caller discards the result.
#[test]
fn a_discarded_callback_result_must_join_its_handler() {
    let definition = indoc! {"
        pub def recover(f, x):
            try:
                f(x)
            except Int as e:
                e + 100
    "};
    let ty = super::type_parameters::printed_annotation(definition, "recover");
    assert!(
        ty.contains("=> Int requires") && !ty.contains("Join("),
        "{ty}"
    );
    check_compile_error(
        &formatdoc! {r#"
            {definition}
            def throws(x: Int) => String:
                if x > 0:
                    raise x
                "hello"

            def test(ignored):
                value = recover(throws, 2)
                ignored

            1
        "#},
        "Type mismatch for this call: expected Int, found String",
    );
}

/// With an independent fallback the result is determined at the call. The
/// join must still be checked when nothing outside the call reads the value.
#[test]
fn a_discarded_callback_result_must_join_a_supplied_fallback() {
    check_compile_error(
        indoc! {r#"
            def recover(f, x, fallback):
                try:
                    f(x)
                except Int:
                    fallback

            def throws(x: Int) => String:
                if x > 0:
                    raise x
                "hello"

            def test(ignored):
                value = recover(throws, 2, 100)
                ignored

            1
        "#},
        "Conflicting Types: Int | String",
    );
}

/// Each callback use contributes the exceptions that escape its enclosing handlers.
#[rstest]
#[case::through_another_definition(indoc! {"
    def recover(f, x):
        try:
            f(x)
        except Int as e:
            e + 100
    def relay(g, x):
        recover(g, x)
    relay(throws, 2) + relay(\\x -> x, 3)
"}, 105)]
#[case::nested_handlers(indoc! {r#"
    def recover(f, x):
        try:
            try:
                f(x)
            except Int as e:
                raise "again"
        except String:
            9
    recover(throws, 2)
"#}, 9)]
#[case::a_second_call_outside_the_try(indoc! {"
    def choose(f, x, handled):
        if handled:
            try:
                f(x)
            except Int as e:
                e + 100
        else:
            f(x)
    y = try:
            choose(throws, 2, False)
        except Int as e:
            e
    y
"}, 2)]
#[case::a_new_exception_of_the_caught_type(indoc! {"
    def again(f, x):
        try:
            f(x)
        except Int as e:
            raise e + 100
    y = try:
            again(throws, 2)
        except Int as e:
            e
    y
"}, 102)]
fn inferred_callback_handlers(#[case] body: &str, #[case] value: i64) {
    let throws = indoc! {"
        def throws(x: Int) => Int:
            if x > 0:
                raise x
            x
    "};
    check_scalar(&format!("{throws}{body}"), Value::int(value));
}

/// `Raise(T)` in a `causes` clause: under `only`, a body raising a subtype of `T` fits.
#[rstest]
#[case::only_the_raised_type(indoc! {"
    def f(x: Int) => Int causes only Raise(Int):
        if x > 1:
            raise x
        x
    y = try:
            f(5)
        except Int as e:
            e + 100
    y
"}, 105)]
#[case::only_a_wider_type(indoc! {"
    def f(x: Int) => Int causes only Raise(Int):
        if x > 1:
            raise 2
        x
    y = try:
            f(5)
        except Int as e:
            e + 100
    y
"}, 102)]
#[case::stated_and_not_raised(indoc! {"
    def f(x: Int) => Int causes Raise(Int):
        x
    y = try:
            f(5)
        except Int as e:
            e + 100
    y
"}, 5)]
fn raise_clauses(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[rstest]
#[case::an_exception_escaping_the_program(
    indoc! {"
        def f(x: Int) => Int:
            if x > 1:
                raise x
            x
        f(5)
    "},
    "no exception may escape the program"
)]
#[case::a_stated_exception_escaping_the_program(
    indoc! {"
        def f(x: Int) => Int causes Raise(Int):
            x
        f(5)
    "},
    "no exception may escape the program"
)]
#[case::a_clause_catching_nothing(
    indoc! {"
        y = try:
                5
            except Int:
                0
        y
    "},
    "catches nothing its `try` block raises"
)]
#[case::a_raise_escaping_a_loop_over_positions_with_no_order(
    indoc! {"
        m = map([(a=1): 10, (a=2): 20])
        r = try:
                for v in m:
                    if v > 15:
                        raise v
                0
            except Int as e:
                e
        r
    "},
    "this loop runs in its source's position order, since an exception of type `Int` may escape \
     its body, but this source has positions of type `{a: Int}`, which have no order"
)]
#[case::a_raising_callback_orders_a_comprehension(
    indoc! {"
        def total(f: (Int => Int causes _), xs: _ |=> Int) => Int:
            sum([f(x) for x in xs])
        m = map([(a=1): 1, (a=2): 2, (a=3): 3])
        def toss(x: Int) => Int:
            raise x
        try:
            total(toss, m)
        except Int as n:
            n
    "},
    "this call runs a loop in its source's position order, since the loop's body causes \
     `Raise(Int)`, but the source this call gives it has positions of type `{a: Int}`, which have no order"
)]
#[case::a_raise_beyond_an_only_clause(
    indoc! {"
        def f(x: Int) => Int causes only Raise(String):
            if x > 1:
                raise x
            x
        y = try:
                f(5)
            except Int as e:
                e
        y
    "},
    "Type mismatch for the exception type the definition's clause lists: expected String, found Int"
)]
fn refused(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A shape exception elimination does not compile yet is refused at the source that wrote it: the
/// `raise` in a function value, and the block in a loop an exception escapes.
#[rstest]
// A function value in a collection stays in the tree as a lambda that may raise, which
// elimination does not rewrite yet.
#[case::a_function_value_in_a_collection(
    indoc! {"
        def f(x: Int) => Int causes Raise(Int):
            raise x
        fs = [\\ x -> f(x)]
        y = try:
                [g(2) for g in fs]
            except Int as e:
                [e]
        y
    "},
    "an exception raised inside a Lambda",
    "raise x"
)]
// Each iteration of a loop an exception escapes runs where no earlier one raised, which a
// block's site cannot carry yet.
#[case::a_loop_of_blocks_an_exception_escapes(
    indoc! {"
        pool: Cell(Int) := 100
        out: Feed(_)
        r = try:
                for x in [1, 2]:
                    with begin():
                        pool := pool - x
                        if pool < 99:
                            raise 7
                0
            except Int as e:
                e
        out << r
        out
    "},
    "in a loop an exception escapes, is not compiled yet",
    "with begin():"
)]
fn refused_at_its_source(#[case] code: &str, #[case] needle: &str, #[case] source: &str) {
    let message = compile_panic(code);
    assert!(
        message.contains(needle)
            && message.contains(source)
            && !message.contains("internal compiler error"),
        "{message}"
    );
}

/// A feed after a block an exception escapes, in the same `try` block or in its `except` clause,
/// runs on the path the block took: the clause's feed where its transaction aborted.
#[test]
fn a_feed_after_a_block_an_exception_escapes_runs_on_its_path() {
    check_sink(
        indoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            try:
                with begin():
                    pool := pool - 5
                    if pool < 200:
                        raise 7
                out << 2
            except Int as e:
                out << e
        "},
        "[`out<<#1(()): 7]",
    );
}

/// Every type may be raised, and a clause catches by subtyping: a collection is caught by its
/// own type, and a type parameter by itself, at each type a use instantiates it at
/// (`docs/chl-spec.md`, "Exceptions").
#[rstest]
#[case::a_collection(indoc! {"
    def f(x: Int) => Int:
        if x > 1:
            raise [x, x + 1]
        x
    y = try:
            f(5)
        except Array(2, Int) as e:
            sum([v * 10 for v in e])
    y
"}, Value::int(110))]
#[case::a_collection_beside_a_base_type(indoc! {"
    def f(x: Int) => Int:
        if x > 3:
            raise [x, x + 1]
        if x > 1:
            raise x
        x
    y = try:
            f(5) + f(2)
        except Int as n:
            n
        except Array(2, Int) as e:
            sum(e)
    y
"}, Value::int(11))]
#[case::a_type_parameter_by_itself(indoc! {r#"
    def g(A, x: A) => Int:
        try:
            raise x
        except A:
            1
    g(3) + g("s")
"#}, Value::int(2))]
#[case::a_parameter_raised_out_to_the_caller(indoc! {"
    def g(A, x: A) => Int:
        raise x
    y = try:
            g(3)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
#[case::a_function_every_path_through_which_raises(indoc! {"
    def g(x):
        raise x
    y = try:
            g(3)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
// A raised type a clause writes over a type parameter is the type each use passes it.
#[case::a_written_raise_of_a_type_parameter(indoc! {"
    def f(T, x: T) => Int causes Raise(T):
        raise x
    y = try:
            f(3)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
// So is one a parameter's function type writes: the function passed raises the type a use
// gives `T`.
#[case::a_written_raise_of_a_parameters_function(indoc! {"
    def apply(T, f: (T => Int causes Raise(T)), x: T) => Int causes Raise(T):
        f(x)
    def boom(x: Int) => Int causes Raise(Int):
        raise x
    y = try:
            apply(boom, 3)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
// The same, with the argument before the function: what the argument gives `T` arrives before
// the function's raise, and `T` still widens to take it.
#[case::a_written_raise_of_a_parameters_function_passed_last(indoc! {"
    def apply(T, x: T, f: (T => Int causes Raise(T))) => Int causes Raise(T):
        f(x)
    def boom(x: Int) => Int causes Raise(Int):
        raise x
    y = try:
            apply(3, boom)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
#[case::through_a_generic_caller(indoc! {"
    def g(x):
        raise x
    def h(x):
        g(x)
    y = try:
            h(3)
        except Int as e:
            e + 1
    y
"}, Value::int(4))]
#[case::a_call_standing_as_a_statement(indoc! {"
    def g(x):
        raise x
    t := 0
    try:
        g(3)
    except Int as e:
        t := e
    t
"}, Value::int(3))]
fn an_exception_of_any_type_is_caught(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// An exception holding a function is not compiled yet: an exception travels to its handler in
/// the outcome of each call and iteration it leaves, which holds data.
#[rstest]
#[case::a_function(indoc! {"
    def f(x: Int) => Int:
        if x > 1:
            raise \\y -> x + y
        x
    f(5)
"})]
#[case::a_collection_of_functions(indoc! {"
    def f(x: Int) => Int:
        if x > 1:
            raise [\\y -> x + y]
        x
    f(5)
"})]
#[case::a_function_in_a_clause(indoc! {"
    def f(x: Int) => Int causes Raise(Int => Int):
        x
    f(5)
"})]
fn an_exception_holding_a_function_refused(#[case] code: &str) {
    check_compile_error(code, "which holds a function, is not compiled yet");
}

/// A clause takes an exception's type whole or not at all: the first clause whose type does not
/// exclude the exception's must cover it (`docs/chl-spec.md`, "Exceptions").
#[rstest]
#[case::a_refinement_of_the_raised_type(indoc! {"
    def f(n: Int) => Int:
        if n > 1:
            raise n
        n
    y = try:
            f(5)
        except {Int where _ > 0}:
            0
    y
"}, "{Int where _ > 0}")]
#[case::through_a_parameter_seen_at_a_wider_type(indoc! {"
    def g(h: (Int => Int causes Raise(Int)), x: Int) => Int:
        try:
            h(x)
        except {Int where _ > 0}:
            1
        except Int:
            2
    def f(x: Int) => Int:
        if x > 1:
            raise 2
        x
    g(f, 5)
"}, "{Int where _ > 0}")]
#[case::at_a_use_passing_an_unannotated_parameter(indoc! {"
    def g(h, x):
        try:
            h(x)
        except {Int where _ > 0}:
            1
    def f(n: Int) => Int:
        if n > 1:
            raise n
        n
    g(f, 5)
"}, "{Int where _ > 0}")]
#[case::a_record_missing_a_field(indoc! {"
    def f(n: Int) => Int:
        if n > 1:
            raise (code=n, kind=1)
        n
    y = try:
            f(5)
        except {code: Int, message: String}:
            0
    y
"}, "{code: Int, message: String}")]
#[case::one_tag_of_a_variant(indoc! {"
    def f(n: Int) => Int:
        v: {`a{Int} | `b{Int}} = `a(n)
        if n > 1:
            raise v
        n
    y = try:
            f(5)
        except {`a{Int}}:
            0
    y
"}, "{`a{Int}}")]
#[case::a_wider_collection_type(indoc! {"
    y = try:
            raise [1, 2]
        except List(Int):
            0
    y
"}, "List(Int)")]
#[case::part_of_a_type_parameter(indoc! {"
    def g(A, x: A) => Int:
        try:
            raise x
        except Int:
            1
    g(3)
"}, "Int")]
#[case::part_of_an_unannotated_parameter(indoc! {"
    def g(x):
        try:
            raise x
        except Int:
            1
    g(3)
"}, "Int")]
#[case::a_callback_declaring_an_exception_its_body_never_raises(indoc! {"
    def recover(f, x):
        try:
            f(x)
        except {Int where _ > 0}:
            0
    def identity(x: Int) => Int causes Raise(Int):
        x
    recover(identity, 2)
"}, "{Int where _ > 0}")]
#[case::the_caught_parameter_is_a_singleton_at_this_call(indoc! {"
    def recover(A, f, x: A) => Int:
        try:
            f(x)
        except A:
            9
    def identity(x: Int) => Int causes Raise(Int):
        x
    recover(identity, 3)
"}, "{Int where _ == 3}")]
fn a_clause_taking_part_of_a_type_refused(#[case] code: &str, #[case] clause: &str) {
    check_compile_error(
        code,
        &format!("this `except {clause}` would catch some exceptions of type"),
    );
}

/// Each clause covers or excludes the exception's type, so which one catches it never depends on
/// the type a call is seen at: `raise 2` is `Raise(Int@2)`, which `except {Int where _ > 0}`
/// covers, and a clause of another type passes it on.
#[rstest]
#[case::a_covering_refinement(indoc! {"
    def f(x: Int) => Int:
        if x > 1:
            raise 2
        x
    y = try:
            f(5)
        except {Int where _ > 0} as e:
            e + 100
    y
"}, 102)]
#[case::an_excluding_refinement_first(indoc! {"
    def f(x: Int) => Int:
        if x > 10:
            raise 7
        if x > 1:
            raise 2
        x
    y = try:
            f(5)
        except {Int where _ > 5}:
            0
        except Int as e:
            e + 200
    y
"}, 202)]
#[case::an_excluding_base_type_first(indoc! {"
    def f(x: Int) => Int:
        if x > 10:
            raise \"big\"
        if x > 1:
            raise 2
        x
    y = try:
            f(5)
        except String:
            0
        except Int as e:
            e + 200
    y
"}, 202)]
#[case::an_excluding_tag(indoc! {"
    def f(x: Int) => Int:
        if x > 10:
            raise `b(x)
        if x > 1:
            raise `a(x)
        x
    y = try:
            try:
                f(5)
            except {`b{Int}}:
                0
        except {`a{Int} | `b{Int}}:
            7
    y
"}, 7)]
#[case::an_excluding_width(indoc! {"
    def f(x: Int) => Int:
        if x > 10:
            raise (x, x, x)
        if x > 1:
            raise (x, 1)
        x
    y = try:
            f(5)
        except {Int, Int, Int}:
            0
        except {Int, Int} as e:
            e.0 + 200
    y
"}, 205)]
#[case::a_wider_record(indoc! {"
    def f(x: Int) => Int:
        if x > 1:
            raise (code=x, kind=1)
        x
    y = try:
            f(5)
        except {code: Int} as e:
            e.code
    y
"}, 5)]
fn a_clause_covering_or_excluding_accepted(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// What is known of a raised value never decides the clause that catches it: `raise 2` is
/// `Raise(Int@2)` and `raise n` is `Raise(Int)`, and `except Int` covers both.
#[rstest]
#[case::a_literal(1, 102)]
#[case::a_variable(0, 105)]
fn a_raise_is_caught_by_a_covering_type(#[case] literal: i64, #[case] expected: i64) {
    let code = format!(
        indoc! {"
            def f(n: Int, literal: Int) => Int:
                if literal == 1:
                    raise 2
                raise n
            y = try:
                    f(5, {literal})
                except Int as e:
                    e + 100
            y
        "},
        literal = literal
    );
    check_scalar(&code, Value::int(expected));
}

/// A `try` inside a `with begin():` block: its blocks are paths of the transaction, as an `if`'s
/// are, and an exception it catches does not abort the transaction. Each body is
/// order-insensitive, so the final pool is one value whatever order the transactions commit in.
#[rstest]
#[case::writes_before_the_raise_stand(indoc! {"
    with begin():
        try:
            pool := pool - 5
            raise 1
        except Int:
            pool := pool - 50
"}, 45)]
#[case::a_raise_reading_the_snapshot(indoc! {"
    for r in [10, 200, 30]:
        with begin():
            try:
                if pool < r:
                    raise r
                pool := pool - r
            except Int:
                pool := pool + 1
"}, 61)]
#[case::a_called_function_raises(indoc! {"
    for r in [10, 20, 30]:
        with begin():
            try:
                pool := pool - check(r)
            except Int:
                pool := pool - 1
"}, 88)]
#[case::a_try_in_value_position(indoc! {"
    for r in [10, 20, 30]:
        with begin():
            d = try:
                    check(r)
                except Int as e:
                    0
            pool := pool - d
"}, 90)]
fn caught_inside_a_block(#[case] code: &str, #[case] expected: i64) {
    let defs = indoc! {"
        def check(v):
            if v > 15:
                raise v
            v
        pool: Cell(Int) := 100
    "};
    check_scalar(
        &format!("{defs}{code}\nawait_final(pool)"),
        Value::int(expected),
    );
}

/// An exception escaping a `with begin():` block aborts its transaction: none of its writes
/// commits, including the writes before the raise, and the `try` around the block catches it.
#[rstest]
#[case::a_standalone_block(indoc! {"
    y = try:
            with begin():
                pool := pool - 5
                raise 7
            0
        except Int as e:
            e
    await_final(pool) + y
"}, 107)]
#[case::a_block_in_a_loop(indoc! {"
    for r in [10, 20, 5]:
        try:
            with begin():
                pool := pool - r
                check(pool - 70)
        except Int:
            pass
    await_final(pool)
"}, 75)]
#[case::a_raise_after_a_read_of_a_write(indoc! {"
    for r in [10, 20, 30]:
        try:
            with begin():
                pool := pool - r
                if pool < 75:
                    raise pool
                pool := pool - 1
        except Int:
            pass
    await_final(pool)
"}, 89)]
#[case::a_raise_before_a_block(indoc! {"
    for r in [10, 20, 5]:
        try:
            check(r)
            with begin():
                pool := pool - r
        except Int:
            pass
    await_final(pool)
"}, 85)]
#[case::a_block_in_value_position(indoc! {"
    for r in [10, 20, 5]:
        try:
            d = with begin():
                pool := pool - r
                check(r)
            pass
        except Int:
            pass
    await_final(pool)
"}, 85)]
// A write on some paths of a block that never reads it holds no snapshot to keep elsewhere, and
// the abort leaves it unwritten all the same: `20` raises, so only `5` writes.
#[case::a_write_on_some_paths_the_block_never_reads(indoc! {"
    for r in [10, 20, 5]:
        try:
            with begin():
                if r != 10:
                    pool := r
                check(r)
        except Int:
            pass
    await_final(pool)
"}, 5)]
// A block after it in the same `try`, writing the same variable, runs where the first one did
// not raise: its source is gated on the first block's outcome, which their shared store computes.
#[case::a_block_after_one_whose_transaction_aborts(indoc! {"
    for r in [10, 20, 5]:
        try:
            with begin():
                pool := pool - r
                check(r)
            with begin():
                pool := pool + 1
        except Int:
            pass
    await_final(pool)
"}, 87)]
fn escaping_a_block(#[case] code: &str, #[case] expected: i64) {
    let defs = indoc! {"
        def check(v):
            if v > 15:
                raise v
            v
        pool: Cell(Int) := 100
    "};
    check_scalar(&format!("{defs}{code}"), Value::int(expected));
}

/// A block an exception escapes whose abort is not compiled, and one in a loop an exception
/// escapes, which runs only where no earlier iteration raised, a condition on the loop's state,
/// are refused rather than committed on every path.
#[rstest]
#[case::an_exception_escaping_a_loop_of_blocks(indoc! {"
    y = try:
            for r in [10, 20, 5]:
                with begin():
                    pool := pool - r
                    check(r)
            0
        except Int as e:
            e
    await_final(pool) + y
"}, "in a loop an exception escapes, is not compiled yet")]
#[case::an_induction_write_in_the_block(indoc! {"
    n := 0
    for r in [10, 20, 5]:
        try:
            with begin():
                pool := pool - r
                n := n + 1
                check(r)
        except Int:
            pass
    await_final(pool) + n
"}, "undoing such a write when the exception aborts the transaction is not compiled yet")]
#[case::a_block_mentioning_no_variable_that_feeds(indoc! {"
    out: Feed(_)
    for r in [10, 20, 5]:
        try:
            with begin():
                out << r
                check(r)
        except Int as e:
            out << 0 - e
    out
"}, "sends output and mentions no root cell is not compiled yet")]
fn escaping_a_block_refused(#[case] code: &str, #[case] needle: &str) {
    let defs = indoc! {"
        def check(v):
            if v > 15:
                raise v
            v
        pool: Cell(Int) := 100
    "};
    check_compile_error(&format!("{defs}{code}"), needle);
}

/// An exception escaping a block that only reads sends none of its outputs, as a writing
/// transaction's abort does: the block is a transaction of `pool`'s store.
#[test]
fn escaping_a_reading_block_sends_no_output() {
    check_sink(
        indoc! {"
            def check(v):
                if v > 15:
                    raise v
                v
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20, 5]:
                got = try:
                        d = with begin():
                            out << pool + r
                            check(r)
                        d
                    except Int as e:
                        0 - e
                out << got
        "},
        "[`got.d.out<<(0): 110, `got.d.out<<(2): 105, `out<<(0): 10, `out<<(1): -20, \
         `out<<(2): 5]",
    );
}

/// An exception escaping a block sends none of the outputs inside it, and the code after the
/// block reads the outcome: the clause that catches it runs, or the value where none escaped.
/// The aborted transaction, at item 1, sends nothing.
#[test]
fn escaping_a_block_sends_no_output() {
    check_sink(
        indoc! {"
            def check(v):
                if v > 15:
                    raise v
                v
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20, 5]:
                got = try:
                        d = with begin():
                            pool := pool - r
                            out << pool
                            check(r)
                        d
                    except Int as e:
                        0 - e
                out << got
        "},
        "[`got.d.out<<(0): 90, `got.d.out<<(2): 85, `out<<(0): 10, `out<<(1): -20, \
         `out<<(2): 5]",
    );
}

/// A clause after a block in a loop feeds where the exception it catches escaped the block: its
/// condition reads the block's outcome, a value the block's store computes, so its feed's
/// channel gates its values.
#[rstest]
#[case::a_clause_that_feeds(indoc! {"
    for r in [10, 20, 5]:
        try:
            with begin():
                pool := pool - r
                check(r)
        except Int as e:
            out << e
"}, "[1: 20]")]
#[case::a_clause_and_the_value_both_feed(indoc! {"
    for r in [10, 20, 5]:
        try:
            d = with begin():
                pool := pool - r
                check(r)
                pool
            out << d
        except Int as e:
            out << 0 - e
"}, "[`out<<(0): 90, `out<<(2): 85, `out<<#1(1): -20]")]
fn a_clause_after_a_block_in_a_loop_feeds(#[case] code: &str, #[case] expected: &str) {
    let defs = indoc! {"
        def check(v):
            if v > 15:
                raise v
            v
        pool: Cell(Int) := 100
        out = test_sink()
    "};
    check_sink(&format!("{defs}{code}"), expected);
}

/// A clause inside a block feeds through the commit, as a feed on any path of the block does.
#[test]
fn a_clause_inside_a_block_feeds() {
    check_sink(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20, 30]:
                with begin():
                    try:
                        if r > 15:
                            raise r * 2
                        pool := pool - r
                    except Int as e:
                        out << e
        "},
        "[1: 40, 2: 60]",
    );
}

/// A `try` ending a block in value position: the value of the block is the value of whichever of
/// its blocks ran, and a clause's path commits with no write.
#[test]
fn a_try_ends_a_block_in_value_position() {
    check_sink(
        indoc! {"
            def check(v):
                if v > 15:
                    raise v
                v
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20, 5]:
                got = with begin():
                    try:
                        d = check(r)
                        pool := pool - d
                        pool
                    except Int as e:
                        0 - e
                out << got
        "},
        "[90, -20, 85]",
    );
}

/// A comprehension whose filter may raise: each position evaluates its filter, then its
/// element where the filter holds, and the first exception in position order escapes.
#[rstest]
#[case::the_filter_raises(indoc! {"
    y = try:
            sum([x for x in [1, 3, 2, 4] if p(x)])
        except Int as e:
            e
    y
"}, 103)]
#[case::no_filter_raises(indoc! {"
    y = try:
            sum([x for x in [1, 2, 4] if p(x)])
        except Int as e:
            e
    y
"}, 6)]
#[case::an_element_before_a_filter(indoc! {"
    y = try:
            sum([f(x) for x in [4, 3] if p(x)])
        except Int as e:
            e
    y
"}, 4)]
#[case::a_filter_before_an_element(indoc! {"
    y = try:
            sum([f(x) for x in [3, 4] if p(x)])
        except Int as e:
            e
    y
"}, 103)]
#[case::two_generators(indoc! {"
    y = try:
            sum([x * j for x in [1, 2] for j in [1, 3] if p(x * j)])
        except Int as e:
            e
    y
"}, 103)]
#[case::the_result_read_twice(indoc! {"
    y = try:
            xs = [x for x in [1, 2, 4] if p(x)]
            sum(xs) * 10 + sum([1 for v in xs])
        except Int as e:
            e
    y
"}, 62)]
#[case::caught_in_a_loop(indoc! {"
    t := 0
    for i in [0, 1, 2]:
        v = try:
                sum([x + i for x in [0, 1] if p(x + i)])
            except Int as e:
                e
        t := t + v
    t
"}, 105)]
#[case::nested(indoc! {"
    y = try:
            sum([sum([v for v in r if p(v)]) for r in [[1, 2], [4, 5]]])
        except Int as e:
            e
    y
"}, 11)]
#[case::nested_raises(indoc! {"
    y = try:
            sum([sum([v for v in r if p(v)]) for r in [[1, 2], [3, 5]]])
        except Int as e:
            e
    y
"}, 103)]
fn raising_filters(#[case] code: &str, #[case] expected: i64) {
    let defs = indoc! {"
        def f(x):
            if x > 2:
                raise x
            x * 10
        def p(x):
            if x == 3:
                raise 100 + x
            x > 1
    "};
    check_scalar(&format!("{defs}{code}"), Value::int(expected));
}

/// A filtered comprehension a function returns, called twice, whose filter may raise: each call's
/// filter and element read that call's arguments.
#[test]
fn a_raising_filter_in_a_returned_comprehension() {
    check_scalar(
        indoc! {"
            def p(x):
                if x == 3:
                    raise 100 + x
                x > 1
            def keep(xs, k):
                [x + k for x in xs if p(x + k)]
            y = try:
                    sum(keep([0, 1, 2], 0)) + sum(keep([0, 1], 3))
                except Int as e:
                    e
            y
        "},
        Value::int(103),
    );
}

/// Taking the function as an argument leaves its filter latent. Calling it in the
/// same effect-free definition must report the exception at the call.
#[test]
fn a_returned_filters_effect_belongs_to_the_call() {
    let defs = indoc! {"
        def p(x):
            if x == 3:
                raise 100 + x
            x > 1
        ys = [0, 1, 2]
        def keep(k: Int):
            [x + k for x in ys if p(x + k)]
        def discard(f, x: Int) => Int:
            x
    "};
    let pure = indoc! {"
        def pure(n: Int) => Int causes nothing:
            discard(keep, n)
        pure(7)
    "};
    check_scalar(&format!("{defs}{pure}"), Value::int(7));

    let calls = indoc! {"
        def limited(n: Int) => Int causes nothing:
            sum(keep(n))
        limited(1)
    "};
    check_compile_error(&format!("{defs}{calls}"), "this has `Raise(");
}

/// An exception from a function passed as a value is raised where the function is applied. An
/// unannotated parameter causes what each use passes, so a `try` around its call catches at the
/// uses that raise and has no dead clause at the definition, whatever the uses pass.
#[rstest]
#[case::stated(
    "def apply(g: (Int => Int causes Raise(Int)), x: Int) => Int:",
    "apply(h, 7)",
    107
)]
#[case::unannotated("def apply(g, x):", "apply(h, 7)", 107)]
#[case::unannotated_passed_nothing_raising("def apply(g, x):", "apply(k, 7)", 7)]
#[case::unannotated_and_unused("def apply(g, x):", "7", 7)]
#[case::settled_pure("def apply(g, x):", "apply(pure, 7)", 7)]
fn an_exception_through_a_function_parameter(
    #[case] head: &str,
    #[case] call: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {"
            {head}
                try:
                    g(x)
                except Int as e:
                    e + 100
            def h(x: Int) => Int:
                if x > 1:
                    raise x
                x
            def k(x):
                x
            def pure(x: Int) => Int:
                x
            {call}
        "},
        Value::int(expected),
    );
}

/// A type parameter only a parameter's `Raise(E)` clause names is fixed by the function each use
/// passes there (`docs/chl-spec.md`, "Type parameters").
#[test]
fn a_raise_parameter_only_a_clause_names_is_fixed_by_the_argument() {
    check_scalar(
        indoc! {r#"
            def boom(n: Int) => Int:
                raise "bad"
            def call(E, g: (Int => Int causes Raise(E)), n: Int) => Int causes Raise(E):
                g(n)
            y = try:
                    call(boom, 1)
                except String as e:
                    7
            y
        "#},
        Value::int(7),
    );
}

#[test]
fn a_forwarded_callback_can_supply_an_exception_at_use() {
    check_scalar(
        indoc! {"
            def once(f, x: Int) => Int:
                f(x)
            def handled(f, x: Int):
                try:
                    once(f, x)
                except Int as e:
                    100 + e
            def fail(x: Int) => Int:
                raise x
            def pure(x: Int) => Int:
                x
            handled(fail, 1) + handled(pure, 2)
        "},
        Value::int(103),
    );
    check_compile_error(
        indoc! {"
            def once(f, x: Int) => Int:
                f(x)
            def pure(x: Int) => Int:
                x
            try:
                once(pure, 1)
            except Int as e:
                e
        "},
        "catches nothing its `try` block raises",
    );
    check_compile_error(
        indoc! {"
            def once(E <: Effect except Raise(*), f: (Int => Int causes E), x: Int) => Int causes E:
                f(x)
            def handled(f, x: Int):
                try:
                    once(f, x)
                except Int as e:
                    e
            0
        "},
        "catches nothing its `try` block raises",
    );
}

#[rstest]
#[case::captured(
    indoc! {"
        def fail(x):
            if x > 0:
                raise x
            x
        def relay(x):
            fail(x)
        y = try:
                relay(1) + relay(2)
            except Int as e:
                e
        y
    "},
    &["relay", "fail"], 1
)]
#[case::locally_defined(
    indoc! {"
        def fail(x):
            if x > 0:
                raise x
            x
        def relay(x):
            def local(y):
                fail(y)
            local(x)
        y = try:
                relay(1) + relay(2)
            except Int as e:
                e
        y
    "},
    &["relay", "local", "fail"], 1
)]
#[case::written(
    indoc! {"
        def fail(x) causes Raise(Int):
            x
        def relay(x):
            fail(x)
        y = try:
                relay(1) + relay(2)
            except Int as e:
                e
        y
    "},
    &["relay", "fail"], 3
)]
#[case::method(
    indoc! {r#"
        type Parcel(T) = T
        def Parcel::fail(T, self: Parcel(T)) => Int:
            raise 1
        def relay(T, x: Parcel(T)) => Int:
            x.fail()
        y = try:
                relay(Parcel::new(1)) + relay(Parcel::new("x"))
            except Int as e:
                e
        y
    "#},
    &["relay", "Parcel::fail"], 1
)]
#[case::deferred_method(
    indoc! {r#"
        type Parcel(T) = T
        def Parcel::fail(T, self: Parcel(T)) => Int:
            raise 1
        def constrain(T, x: Parcel(T)) => Int:
            0
        def relay(x) => Int:
            y = x.fail()
            y + constrain(x)
        y = try:
                relay(Parcel::new(1)) + relay(Parcel::new("x"))
            except Int as e:
                e
        y
    "#},
    &["relay", "Parcel::fail"], 1
)]
#[case::lambda_method(
    indoc! {r#"
        type Parcel(T) = T
        def Parcel::fail(T, self: Parcel(T)) => Int:
            raise 1
        def apply_to(T, f: (Parcel(T) => Int causes _), x: Parcel(T)) => Int:
            f(x)
        def relay(T, x: Parcel(T)) => Int:
            apply_to(\p -> p.fail(), x)
        y = try:
                relay(Parcel::new(1)) + relay(Parcel::new("x"))
            except Int as e:
                e
        y
    "#},
    &["relay", "Parcel::fail"], 1
)]
fn each_nested_specialization_has_one_exception_per_use(
    #[case] code: &str,
    #[case] names: &[&str],
    #[case] expected: i64,
) {
    use cambra::ccl::capabilities::Effect;
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::names::SyntheticKind;
    use cambra::ccl::{Expr, Name, Type, TypedExprNode};

    fn raises(
        e: &Expr,
        names: &[&str],
        out: &mut Vec<(String, Vec<cambra::ccl::capabilities::Raised>)>,
    ) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && let Name::Synthetic {
                kind: SyntheticKind::Mono(src),
                ..
            } = &binding.name
            && names.contains(&src.base())
            && let Type::Fun { capabilities, .. } = bound_expr.ty.former()
        {
            out.push((
                src.base().to_string(),
                capabilities
                    .set()
                    .causes
                    .into_iter()
                    .filter_map(|effect| match effect {
                        Effect::Raise(raised) => Some(raised),
                        _ => None,
                    })
                    .collect(),
            ));
        }
        e.walk_children(|c| raises(c, names, out));
    }

    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let expr = compile_to(&loaded, Phase::Infer).expect("the program compiles");
    let mut instances = Vec::new();
    raises(&expr, names, &mut instances);
    assert_eq!(instances.len(), names.len() * 2, "{instances:?}");
    assert!(instances.iter().all(|(_, r)| r.len() == 1), "{instances:?}");
    let keys = |name| -> std::collections::BTreeSet<_> {
        instances
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, r)| r[0].key())
            .collect()
    };
    assert_eq!(keys("relay").len(), 2);
    for name in names {
        assert_eq!(keys("relay"), keys(name), "{instances:?}");
    }
    check_scalar(code, Value::int(expected));
}
