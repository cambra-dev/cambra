//! `raise` and `try` (`docs/chl-spec.md`, "Exceptions"), compiled through exception
//! elimination (`src/ccl/design/ir.md`, "Exceptions").

use super::helpers::*;
use bit_set::BitSet;
use cambra::interpreter::{ColumnValue, Predicate, Tile, Value};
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
// A loop that only feeds or yields is a feed-only loop although its body raises or catches.
#[case::a_feeding_loop_nested_in_a_raising_one(indoc! {"
    out: Feed(_)
    try:
        for x in [1, 2]:
            for y in [10, 20, 30]:
                if x * y > 30:
                    raise y
                out << x * y
    except Int as e:
        out << 1000 * e
    sum(out)
"}, 20080)]
#[case::a_generator_whose_body_catches(indoc! {"
    def gen(xs):
        for x in xs:
            try:
                if x > 2:
                    raise 7
                yield x
            except Int as e:
                yield 100 * e
    sum(gen([1, 2, 3]))
"}, 703)]
#[case::a_generator_whose_inner_loop_catches(indoc! {"
    def gen(xs):
        for x in xs:
            for y in [10, 20]:
                try:
                    if x > 2:
                        raise 7
                    yield x * y
                except Int as e:
                    yield e
    sum(gen([1, 2, 3]))
"}, 104)]
fn loops(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A `try` around a loop that feeds and raises: each feed fires on the paths that reach it, the
/// loop's up to the iteration that raises, and the clause's and the rest's after it.
#[rstest]
#[case::raising_at_the_first_position(indoc! {"
    try:
        for x in [1, 2]:
            out << x
            raise 0
    except Int as e:
        ()
    out << 0
"}, "[`out<<(0): 1, `out<<#1(()): 0]")]
#[case::raising_at_a_later_position(indoc! {"
    try:
        for x in [1, 2, 3]:
            out << x
            if x > 1:
                raise 0
    except Int as e:
        ()
    out << 0
"}, "[`out<<(0): 1, `out<<(1): 2, `out<<#1(()): 0]")]
#[case::over_groups(indoc! {"
    try:
        for g in groupby([1, 2, 3], \\k -> k // 2):
            out << 0
            raise 0
    except Int as e:
        ()
    out << 0
"}, "[`out<<(0): 0, `out<<#1(()): 0]")]
#[case::raising_before_the_loop(indoc! {"
    try:
        if True:
            raise 0
        for x in [1, 2]:
            out << x
            raise 0
    except Int as e:
        out << 9
    out << 0
"}, "[`out<<#1(()): 9, `out<<#2(()): 0]")]
#[case::in_a_called_function(indoc! {"
    def emit(o: Feed(Int)):
        try:
            if True:
                raise 0
            for x in [1, 2]:
                o << x
                raise 0
        except Int as e:
            o << 9
        o << 0
    emit(&out)
    out << 0
"}, "[`emit()/emit.o<<#1(()): 9, `emit()/emit.o<<#2(()): 0, `out<<(()): 0]")]
#[case::in_a_loop_that_writes(indoc! {"
    t := 0
    for a in [1, 2]:
        try:
            for b in [1, 2]:
                out << b
                if b == a:
                    raise 0
        except Int as e:
            out << a
        t += 1
    out << t
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<((_0: 1, _1: 0)): 1, `out<<((_0: 1, _1: 1)): 2, \
     `out<<#1(0): 1, `out<<#1(1): 2, `out<<#2(()): 2]")]
fn a_try_around_a_feeding_loop(#[case] code: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A loop whose body catches what it raises and writes no mutable variable declared outside it
/// is a feed-only loop, as one that does not raise is. Its step binds what the clause feeds.
#[rstest]
#[case::a_clause_feeding_a_binding_of_the_outer_step(indoc! {"
    for a in [1, 2]:
        s = a + 1
        for x in [s for y in [5]]:
            try:
                if x > 2:
                    raise 0
            except Int as e:
                out << x
"}, "[(_0: 1, _1: 0): 3]")]
#[case::a_clause_feeding_a_group_s_aggregate(indoc! {r#"
    for g in groupby([1, 6, 3], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [5]]:
            try:
                if x > 3:
                    raise 0
            except Int as e:
                out << s
"#}, "[(_0: 3, _1: 0): 6]")]
#[case::a_clause_feeding_a_row_s_sum(indoc! {"
    for g in [[1, 2], [3, 4]]:
        s = sum(g)
        for x in [s for y in [5]]:
            try:
                if x > 3:
                    raise 0
            except Int as e:
                out << s
"}, "[(_0: 1, _1: 0): 7]")]
#[case::over_an_empty_group(indoc! {r#"
    for g in groupby([], \k -> k // 2):
        s = sum(g)
        for x in [s for y in [] if y == 5]:
            try:
                if False:
                    raise 0
            except Int as e:
                out << s
"#}, "[]")]
fn a_loop_that_catches_what_it_raises_only_feeds(#[case] code: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A `try` around a loop that raises, in a loop that feeds and writes no mutable variable
/// declared outside it. The inner loop's recurrence is a binding of the outer loop's step, and
/// every feed reading it reads the step's shared value, which binds it once
/// (`src/ccl/design/mutability.md`, "A loop step's shared value").
#[rstest]
#[case::a_clause_that_feeds(indoc! {"
    for a in [1, 2]:
        try:
            for b in [1, 2]:
                out << b
                raise 0
        except Int as e:
            out << 9
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<((_0: 1, _1: 0)): 1, `out<<#1(0): 9, `out<<#1(1): 9]")]
#[case::a_feed_after_the_try(indoc! {"
    for a in [1, 2]:
        try:
            for b in [1, 2]:
                out << b
                raise 0
        except Int as e:
            ()
        out << 9
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<((_0: 1, _1: 0)): 1, `out<<#1(0): 9, `out<<#1(1): 9]")]
#[case::in_a_called_function(indoc! {"
    def emit(o: Feed(Int)):
        try:
            for b in [1, 2]:
                o << b
                raise 0
        except Int as e:
            o << 9
    for a in [1, 2]:
        emit(&out)
"}, "[`emit()/emit.o<<((_0: 0, _1: 0)): 1, `emit()/emit.o<<((_0: 1, _1: 0)): 1, \
     `emit()/emit.o<<#1(0): 9, `emit()/emit.o<<#1(1): 9]")]
#[case::the_inner_loop_reads_the_element(indoc! {"
    for a in [1, 2, 3]:
        try:
            for b in [1, 2]:
                out << a + b
                raise 0
        except Int as e:
            out << a * 10
"}, "[`out<<((_0: 0, _1: 0)): 2, `out<<((_0: 1, _1: 0)): 3, `out<<((_0: 2, _1: 0)): 4, \
     `out<<#1(0): 10, `out<<#1(1): 20, `out<<#1(2): 30]")]
#[case::a_raise_before_the_inner_loop(indoc! {"
    for a in [1, 2]:
        try:
            if a > 1:
                raise 0
            for b in [1, 2]:
                out << b
                raise 0
        except Int as e:
            out << 9
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<#1(0): 9, `out<<#1(1): 9]")]
#[case::outside_every_loop(indoc! {"
    def emit(o: Feed(Int), n: Int):
        try:
            if n > 1:
                raise 0
            for b in [1, 2]:
                o << b
                raise 0
        except Int as e:
            o << 9
    try:
        for a in [1, 2]:
            emit(&out, a)
        raise 0
    except Int as e:
        out << 5
"}, "[`emit()/emit.o<<((_0: 0, _1: 0)): 1, `emit()/emit.o<<#1(0): 9, `emit()/emit.o<<#1(1): 9, \
     `out<<(()): 5]")]
#[case::a_conditional_raise_before_the_loop(indoc! {"
    v = 0
    try:
        if v > 1:
            raise 0
        for a in [1, 2]:
            try:
                for b in [1, 2]:
                    out << b
                    raise 0
            except Int as e:
                out << 9
    except Int as e:
        out << 5
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<((_0: 1, _1: 0)): 1, `out<<#1(0): 9, `out<<#1(1): 9]")]
#[case::a_branch_outside_every_loop(indoc! {"
    v = 0
    if v > 1:
        out << 5
    else:
        for a in [1, 2]:
            try:
                for b in [1, 2]:
                    out << b
                    raise 0
            except Int as e:
                out << 9
"}, "[`out<<#1((_0: 0, _1: 0)): 1, `out<<#1((_0: 1, _1: 0)): 1, `out<<#2(0): 9, `out<<#2(1): 9]")]
#[case::a_conditional_raise_and_a_branching_handler(indoc! {"
    v = 0
    try:
        if v > 1:
            raise 0
        for a in [1, 2]:
            try:
                if a > 1:
                    raise 0
                for b in [1, 2]:
                    out << b
                    raise 0
            except Int as e:
                out << 9
    except Int as e:
        if v > 3:
            out << 7
        else:
            out << 11
"}, "[`out<<((_0: 0, _1: 0)): 1, `out<<#1(0): 9, `out<<#1(1): 9]")]
fn a_try_around_a_raising_loop_in_a_feeding_loop(#[case] code: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\n{code}"), expected);
}

/// A raise in an inner loop's conditional that reads the outer loop's element, so a row ends in
/// one arm of the conditional and the next row starts in the other. The inner loop's induction
/// store is nested under the outer loop's map.
#[test]
fn a_try_around_a_loop_raising_on_the_outer_element() {
    check_sink(
        indoc! {"
            out = test_sink()
            for a in [1, 2, 3]:
                try:
                    for b in [1, 2]:
                        if a + b > 3:
                            raise a
                        out << b
                except Int as e:
                    out << e * 10
        "},
        "[`out<<((_0: 0, _1: 0)): 1, `out<<((_0: 0, _1: 1)): 2, `out<<((_0: 1, _1: 0)): 1, \
         `out<<#1(1): 20, `out<<#1(2): 30]",
    );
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

/// A `try` over a call of a parameter whose clause ends in `_` catches what each use's function
/// raises, beside what the clause states, so the definition refuses none of its clauses.
#[test]
fn a_try_over_an_open_clause_parameter_catches_what_a_use_raises() {
    check_scalar(
        indoc! {"
            def each(f: (Int => Int causes Raise(String), _), x: Int) => Int:
                try:
                    f(x)
                except String:
                    0
                except Int as e:
                    e + 100
            def boom(n: Int) => Int:
                raise n
            each(boom, 2)
        "},
        Value::int(102),
    );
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
    "does not list"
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

/// A `try` whose block raises on every path runs its clause, which feeds under a condition on the
/// caught value, and the feed after the `try` runs after the clause.
#[test]
fn a_clause_after_a_block_that_always_raises_feeds_under_a_condition() {
    check_sink(
        indoc! {"
            out = test_sink()
            try:
                if True:
                    raise 0
                raise 1
            except Int as e:
                if 3 > e:
                    out << 0
                else:
                    out << 1
            out << 0
        "},
        "[`out<<(()): 0, `out<<#2(()): 0]",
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
            ()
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
            ()
    await_final(pool)
"}, 89)]
#[case::a_raise_before_a_block(indoc! {"
    for r in [10, 20, 5]:
        try:
            check(r)
            with begin():
                pool := pool - r
        except Int:
            ()
    await_final(pool)
"}, 85)]
#[case::a_block_in_value_position(indoc! {"
    for r in [10, 20, 5]:
        try:
            d = with begin():
                pool := pool - r
                check(r)
            ()
        except Int:
            ()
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
            ()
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
            ()
    await_final(pool)
"}, 87)]
fn escaping_a_block(#[case] code: &str, #[case] expected: i64) {
    let defs = indoc! {"
        def check(v):
            if v > 15:
                raise v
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
            ()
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
        pool: Cell(Int) := 100
        out = test_sink()
    "};
    check_sink(&format!("{defs}{code}"), expected);
}

/// A clause inside a block feeds through the commit, as a feed on any path of the block does.
/// A clause at the top level that feeds and ends in a statement: an `if` that causes nothing, and
/// feeds that read one binding of the clause.
#[rstest]
#[case::ending_in_an_if_that_does_nothing(
    indoc! {"
        out = test_sink()
        try:
            if 2 == 2:
                raise 5
        except Int as e:
            out << 1
            if e > 2:
                v = e
        out << 0
    "},
    "[`out<<(()): 1, `out<<#1(()): 0]"
)]
#[case::two_feeds_reading_one_binding(
    indoc! {"
        out = test_sink()
        try:
            v = 6
            raise v
            out << v
        except Int as e:
            w = e + 1
            out << w
            out << e + w
    "},
    "[`out<<#1(()): 7, `out<<#2(()): 13]"
)]
fn a_clause_at_the_top_level_feeds(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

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
            {call}
        "},
        Value::int(expected),
    );
}

/// A `groupby` map the program returns, over a comprehension whose element or filter calls a
/// function with a `try` that no exception escapes. The map's type states its keys through a copy
/// of the comprehension, and elimination leaves that copy an expression
/// (`src/ccl/design/ir.md`, "Exceptions").
#[rstest]
#[case::caught_in_the_element(indoc! {"
    def g(x):
        try:
            if x > 0:
                x
            else:
                raise 1
        except Int:
            0
    lines = [(name=s, total=g(s)) for s in [150, 0]]
"}, &[0, 150], &[0, 150])]
#[case::caught_in_the_filter(indoc! {"
    def p(x):
        try:
            if x > 0:
                x > 100
            else:
                raise 1
        except Int:
            False
    lines = [(name=s, total=s) for s in [150, 0, 7] if p(s)]
"}, &[150], &[150])]
#[case::caught_by_two_trys(indoc! {r#"
    def g(x):
        try:
            if x > 0:
                x
            elif x == 0:
                raise 1
            else:
                raise "neg"
        except Int:
            0
    def h(x):
        try:
            g(x)
        except String:
            -1
    lines = [(name=s, total=h(s)) for s in [150, 0, -5]]
"#}, &[-5, 0, 150], &[-1, 0, 150])]
#[case::caught_in_a_two_generator_element(indoc! {"
    def g(x):
        try:
            if x > 0:
                x
            else:
                raise 1
        except Int:
            0
    lines = [(name=s * j, total=g(s * j)) for s in [150, 0] for j in [1, 2]]
"}, &[0, 150, 300], &[0, 150, 300])]
fn a_caught_value_grouped_into_a_returned_map(
    #[case] lines: &str,
    #[case] keys: &[i64],
    #[case] totals: &[i64],
) {
    check_tile(
        &format!(
            "{lines}\n[sum([l.total for l in grp]) for grp in groupby(lines, \\l -> l.name)]\n"
        ),
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(keys.to_vec())),
            Box::new(Tile::Scalar(ColumnValue::ints(totals.to_vec()))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A comprehension over several generators whose element calls a function with a `try` that no
/// exception escapes is a pure value: the nest it reads is not an outcome.
#[test]
fn a_caught_element_over_two_generators() {
    check_scalar(
        indoc! {"
            def g(x):
                try:
                    if x > 0:
                        x
                    else:
                        raise 1
                except Int:
                    0
            sum([g(x * j) for x in [1, 0, 2] for j in [1, 10]])
        "},
        Value::int(33),
    );
}

#[test]
fn each_nested_specialization_has_one_exception_per_use() {
    use cambra::ccl::capabilities::Effect;
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::names::SyntheticKind;
    use cambra::ccl::{Expr, Name, Type, TypedExprNode};

    let code = indoc! {"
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
    "};

    fn raises(e: &Expr, out: &mut Vec<(String, Vec<cambra::ccl::capabilities::Raised>)>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && let Name::Synthetic {
                kind: SyntheticKind::Mono(src),
                ..
            } = &binding.name
            && matches!(src.base(), "relay" | "fail")
            && let Type::Fun { capabilities, .. } = bound_expr.ty.peel_refinements()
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
        e.walk_children(|c| raises(c, out));
    }

    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let expr = compile_to(&loaded, Phase::Infer).expect("the program compiles");
    let mut instances = Vec::new();
    raises(&expr, &mut instances);
    assert_eq!(instances.len(), 4, "{instances:?}");
    assert!(instances.iter().all(|(_, r)| r.len() == 1), "{instances:?}");
    let keys = |name| -> std::collections::BTreeSet<_> {
        instances
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, r)| r[0].key())
            .collect()
    };
    assert_eq!(keys("relay").len(), 2);
    assert_eq!(keys("relay"), keys("fail"), "{instances:?}");
    check_scalar(code, Value::int(1));
}

/// A `try` around a sum of calls that may raise. Exception lowering filters each row by
/// ``variant_is(`__ok)`` and its negation, and each test runs inside its `Filter` as a scalar
/// program, so the program compiles to no `VariantIs` operator.
#[rstest]
#[case::none_raise("[1, 2, 3]", 6)]
#[case::one_raises("[1, 30, 3]", -30)]
fn a_try_around_raising_calls_tests_its_rows_inside_the_filters(
    #[case] items: &str,
    #[case] expected: i64,
) {
    let code = formatdoc! {r#"
        def exc_big(n):
            if n > 20:
                raise n
            n

        y = try:
                sum([exc_big(q) for q in {items}])
            except Int as e:
                0 - e
        y
    "#};
    let kinds = operator_kinds_over_source1(&code);
    assert!(!kinds.contains(&"VariantIs"), "{kinds:?}");
    check_scalar(&code, Value::int(expected));
}

/// A call in an `except` clause whose argument reads the caught value is checked against the
/// parameter's refinement by what the clause's type states about that value, at inference and
/// again where inlining substitutes the argument.
#[rstest]
#[case::by_the_caught_values_refinement(
    indoc! {"
        def g(n: {Int where _ > 0}) => Int:
            n
        def f(k: Int) => Int:
            try:
                if k > 3:
                    b: {Int where _ > 0} = 4
                    raise b
                k
            except {Int where _ > 0} as e:
                g(e + 1)
        f(7)
    "},
    Value::int(5),
)]
#[case::by_a_field_the_caught_records_type_refines(
    indoc! {"
        Bad = {{code: Int} where _.code > 0}
        def g(n: {Int where _ > 0}) => Int:
            n
        def f(k: Int) => Int:
            try:
                if k > 3:
                    b: Bad = (code=4)
                    raise b
                k
            except Bad as e:
                g(e.code)
        f(7)
    "},
    Value::int(4),
)]
fn a_call_in_a_clause_reads_the_caught_value(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The clause's type states nothing about the caught value, so the call is refused.
#[test]
fn a_call_in_a_clause_is_refused_by_an_unrefined_caught_value() {
    check_compile_error(
        indoc! {"
            def g(n: {Int where _ > 0}) => Int:
                n
            def f(k: Int) => Int:
                try:
                    if k > 3:
                        raise k
                    k
                except Int as e:
                    g(e + 1)
            f(7)
        "},
        "Type mismatch for this call: expected {Int where _ > 0}, found Int",
    );
}
