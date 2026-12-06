//! Nominal types: `type` declarations and their constructors (`docs/chl-spec.md`,
//! "6.8 Nominal types and methods").
//!
//! A nominal value is held as its constructor's name and argument, so a program whose
//! value is one observes the tagged value the constructor built.

use indoc::indoc;
use rstest::rstest;

use cambra::ccl::FieldKey;
use cambra::interpreter::Value;

use super::helpers::{
    check_compile_error, check_program_scalar, check_scalar, check_sink, make_record, make_tuple,
};
use super::modules::{compile_errors, program, report_count};

#[rstest]
#[case::whole_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter), n: Int):
            self := Counter::new(self.extract() + n)
    c: Mut(Counter) := Counter::new(1)
    &c.inc(2)
    c.extract()
"#}, 3)]
#[case::inferred_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self, n: Int):
            self := Counter::new(self.extract() + n)
    c: Mut(Counter) := Counter::new(1)
    &c.inc(2)
    c.extract()
"#}, 3)]
#[case::projected_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter), n: Int):
            self := Counter::new(self.extract() + n)
    r: Mut({c: Counter, tag: Int}) := (c=Counter::new(2), tag=7)
    &r.c.inc(3)
    r.c.extract() * 10 + r.tag
"#}, 57)]
#[case::forwarded_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter), n: Int):
            self := Counter::new(self.extract() + n)
        def twice(self):
            &self.inc(2)
            &self.inc(3)
    c: Mut(Counter) := Counter::new(1)
    &c.twice()
    c.extract()
"#}, 6)]
#[case::qualified_call(indoc! {r#"
    type Counter = Int
    def Counter::inc(self: Mut(Counter), n: Int):
        self := Counter::new(self.extract() + n)
    c: Mut(Counter) := Counter::new(2)
    Counter::inc(&c, 3)
    c.extract()
"#}, 5)]
#[case::generic_receiver(indoc! {r#"
    type Box(T):
        boxed(T)
    impl Box(T):
        def replace(self: Mut(Box(T)), v: T):
            self := Box::boxed(v)
    b: Mut(Box(Int)) := Box::boxed(2)
    &b.replace(9)
    match b:
        case Box::boxed(v):
            v
"#}, 9)]
#[case::borrowed_argument(indoc! {r#"
    type Counter = Int
    def Counter::add_to(self, total: Mut(Int)):
        total += self.extract()
    total := 1
    Counter::new(2).add_to(&total)
    Counter::add_to(Counter::new(4), &total)
    total
"#}, 7)]
#[case::disjoint_receiver_and_argument(indoc! {r#"
    type Counter = Int
    impl Counter:
        def transfer(self: Mut(Counter), total: Mut(Int)):
            total += self.extract()
            self := Counter::new(0)
    r: Mut({c: Counter, total: Int}) := (c=Counter::new(2), total=5)
    &r.c.transfer(&r.total)
    r.c.extract() * 10 + r.total
"#}, 7)]
#[case::inferred_forwarding_parameter(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter)):
            self := Counter::new(self.extract() + 1)
    def bump(x):
        before = Counter::extract(x)
        &x.inc()
        before
    c: Mut(Counter) := Counter::new(2)
    old = bump(&c)
    old * 10 + c.extract()
"#}, 23)]
#[case::indexed_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter)):
            self := Counter::new(self.extract() + 1)
    def pick(c: Mut(Int)) => {Int where _ == 0}:
        c += 1
        0
    calls: Mut(Int) := 0
    r: Mut(Array(2, Counter)) := [Counter::new(4), Counter::new(5)]
    &r[int_to_uint(pick(&calls))].inc()
    calls * 100 + r[int_to_uint(0)]!.extract() * 10 + r[int_to_uint(1)]!.extract()
"#}, 155)]
#[case::transaction(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter), n: Int):
            self := Counter::new(self.extract() + n)
    c: Cell(Counter) := Counter::new(2)
    with begin():
        &c.inc(3)
    await_final(c).extract()
"#}, 5)]
#[case::unannotated_transactional_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self, n: Int):
            self := Counter::new(self.extract() + n)
    c: Cell(Counter) := Counter::new(2)
    with begin():
        &c.inc(3)
    await_final(c).extract()
"#}, 5)]
#[case::feed_argument(indoc! {r#"
    type Counter = Int
    impl Counter:
        def emit(self, dst: Feed(Int)):
            dst << self.extract()
    dst: Feed(Int)
    Counter::new(2).emit(&dst)
    Counter::new(5).emit(&dst)
    sum(dst)
"#}, 7)]
fn borrowed_methods(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[rstest]
#[case::missing_marker(indoc! {r#"
    type Counter = Int
    def Counter::inc(self: Mut(Counter)):
        self := Counter::new(self.extract() + 1)
    c: Mut(Counter) := Counter::new(1)
    c.inc()
    c
"#}, "parameter that borrows")]
#[case::immutable_receiver(indoc! {r#"
    type Counter = Int
    def Counter::inc(self: Mut(Counter)):
        self := Counter::new(self.extract() + 1)
    c = Counter::new(1)
    &c.inc()
    c
"#}, "cannot borrow")]
#[case::overlapping_receiver_and_argument(indoc! {r#"
    type Counter = Int
    impl Counter:
        def combine(self: Mut(Counter), other: Mut(Counter)):
            self := Counter::new(self.extract() + other.extract())
            other := Counter::new(0)
    c: Mut(Counter) := Counter::new(2)
    &c.combine(&c)
    c
"#}, "reached twice")]
#[case::parameterised_receiver_borrowed(indoc! {r#"
    type Box(T) = T
    def Box::replace(T, self: Mut(Box(Int)), v: T):
        self := Box::new(v)
    1
"#}, "self: Mut(Box(T))")]
#[case::wrong_receiver_type(indoc! {r#"
    type Counter = Int
    type Price = Int
    def Counter::inc(self: Mut(Price)):
        self := Price::new(1)
    1
"#}, "self: Mut(Counter)")]
#[case::unspecified_nominal_receiver(indoc! {r#"
    type Counter = Int
    impl Counter:
        def inc(self: Mut(Counter)):
            self := Counter::new(self.extract() + 1)
    def bump(x):
        &x.inc()
    c: Mut(Counter) := Counter::new(2)
    bump(&c)
    c
"#}, "annotate the receiver with a nominal type")]
#[case::module_state_capture(indoc! {r#"
    type Counter = Int
    stock: Cell(Int) := 0
    def bump(v: Mut(Int)):
        v += 1
    def Counter::bad(self):
        with begin():
            bump(&stock)
    1
"#}, "mutable variable of its module")]
#[case::module_feed_capture(indoc! {r#"
    type Counter = Int
    dst: Feed(Int)
    def emit(f: Feed(Int)):
        f << 1
    def Counter::bad(self):
        emit(&dst)
    1
"#}, "feed of its module")]
fn borrowed_methods_refuse_invalid_calls(#[case] code: &str, #[case] expected: &str) {
    check_compile_error(code, expected);
}

/// A `Value::Union` at the constructor `tag` carrying `inner`.
fn ctor(tag: &str, inner: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(tag.into()),
        inner: Box::new(inner),
    }
}

#[test]
fn a_constructor_builds_a_value_named_by_its_constructor() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            Shape::circle(2)
        "#},
        ctor("circle", Value::int(2)),
    );
}

/// Several parameters are one argument, the tuple of them: `rect` has type
/// `{Int, Int} => Shape`.
#[test]
fn a_constructor_of_several_parameters_takes_their_tuple() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            Shape::rect(3, 4)
        "#},
        ctor("rect", make_tuple(&[Value::int(3), Value::int(4)])),
    );
}

#[test]
fn a_constructor_without_parameters_is_a_value() {
    check_scalar(
        indoc! {r#"
            type Light:
                on
                off

            Light::off
        "#},
        ctor("off", Value::Unit),
    );
}

/// The single-constructor form declares the one constructor `new`.
#[test]
fn the_single_constructor_form_declares_new() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            Price::new(250)
        "#},
        ctor("new", Value::int(250)),
    );
}

/// An annotation names the type, and a binding of it holds the constructed value.
#[test]
fn an_annotation_names_a_nominal_type() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            def unit_square(n: Int) => Shape:
                Shape::rect(n, n)

            s: Shape = unit_square(1)
            s
        "#},
        ctor("rect", make_tuple(&[Value::int(1), Value::int(1)])),
    );
}

/// A parameterised type's constructor takes its type arguments from its argument.
#[test]
fn a_parameterised_constructor_is_polymorphic() {
    check_scalar(
        indoc! {r#"
            type Box(T):
                boxed(T)

            a: Box(Int) = Box::boxed(1)
            b: Box(String) = Box::boxed("x")
            b
        "#},
        ctor("boxed", Value::String("x".into())),
    );
}

/// A constructor without parameters of a parameterised type takes its type argument from
/// the use, as a polymorphic value.
#[test]
fn a_parameterised_constructor_without_parameters_is_polymorphic() {
    check_scalar(
        indoc! {r#"
            type Maybe(T):
                just(T)
                empty

            a: Maybe(Int) = Maybe::empty
            b: Maybe(String) = Maybe::empty
            a
        "#},
        ctor("empty", Value::Unit),
    );
}

/// A polymorphic `def` builds a nominal value at each use's type argument.
#[test]
fn a_polymorphic_def_builds_a_nominal_value() {
    check_scalar(
        indoc! {r#"
            type Box(T):
                boxed(T)

            def wrap(T, x: T) => Box(T):
                Box::boxed(x)

            a: Box(Int) = wrap(1)
            b: Box(String) = wrap("s")
            b
        "#},
        ctor("boxed", Value::String("s".into())),
    );
}

/// A constructor is a function value, applied later.
#[test]
fn a_constructor_is_a_function_value() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)

            make = Shape::circle
            make(5)
        "#},
        ctor("circle", Value::int(5)),
    );
}

/// A nominal type is distinct from its representation: a structural variant with the
/// same arm is not a `Shape`, and a `Shape` is not an `Int`.
#[test]
fn a_nominal_type_relates_to_no_other_type() {
    check_compile_error(
        indoc! {r#"
            type Shape:
                circle(radius: Int)

            s: Shape = `circle(1)
            s
        "#},
        "annotated as Shape, but inferred as {`circle{Int where _ == 1}}",
    );
    check_compile_error(
        indoc! {r#"
            type Price = Int

            p: Int = Price::new(3)
            p
        "#},
        "annotated as Int, but inferred as Price",
    );
}

/// A declared nominal type satisfies no trait, not even one its representation does: no
/// arithmetic, no equality, and no grouping by it.
#[test]
fn a_nominal_type_satisfies_no_trait() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Price = Int

                Price::new(3) + 1
            "#},
            "No Addable instance for `+`: operand 1 is Price",
        ),
        (
            indoc! {r#"
                type Price = Int

                Price::new(3) == Price::new(3)
            "#},
            "No Equatable instance for `==`: operand 1 is Price",
        ),
        (
            indoc! {r#"
                type K = Int

                xs = [K::new(1), K::new(2)]
                groupby(xs, \k -> k)
            "#},
            "No Equatable instance for `==`: operand 1 is K",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// A nominal value has no fields, even where its representation is a record. The call's
/// parentheses build the record argument (`docs/chl-spec.md`, "3.8 Function calls").
#[test]
fn a_nominal_value_has_no_fields() {
    check_compile_error(
        indoc! {r#"
            type Price = {amount: Int}

            Price::new(amount=3).amount
        "#},
        "expected {amount: ‹?",
    );
}

/// Two nominal types of one shape are two types.
#[test]
fn two_nominal_types_of_one_shape_are_distinct() {
    check_compile_error(
        indoc! {r#"
            type UserId = Int
            type OrderId = Int

            u: UserId = OrderId::new(1)
            u
        "#},
        "annotated as UserId, but inferred as OrderId",
    );
}

/// A covariant parameter relates two applications as its arguments relate.
#[test]
fn a_covariant_parameter_follows_its_argument() {
    check_scalar(
        indoc! {r#"
            type Box(T):
                boxed(T)

            def widen(b: Box({a: Int})) => Box({a: Int}):
                b

            widen(Box::boxed((a=1, b=2)))
        "#},
        ctor(
            "boxed",
            make_record(&[("a", Value::int(1)), ("b", Value::int(2))]),
        ),
    );
}

/// A covariant parameter refuses the opposite direction: a `Box({a: Int})` is not a
/// `Box({a: Int, b: Int})`.
#[test]
fn a_covariant_parameter_refuses_a_narrower_argument() {
    check_compile_error(
        indoc! {r#"
            type Box(T):
                boxed(T)

            def narrow(b: Box({a: Int, b: Int})) => Int:
                1

            narrow(Box::boxed((a=1)))
        "#},
        "No field .b: {a: {Int where _ == 1}} has no such field",
    );
}

// The variance tests below pass a function payload to a `def` that discards it, so they
// check typing only. A function payload a program reads, `h = Handler::on(\r -> r + 1)`,
// fails operator conversion ("const requires an input operator"), as a tuple holding a
// lambda does; no test here runs one.

/// A parameter in a function's domain is contravariant: a handler of `{a: Int}` serves
/// where a handler of `{a: Int, b: Int}` is demanded, and not the other way.
#[test]
fn a_contravariant_parameter_reverses_its_argument() {
    check_scalar(
        indoc! {r#"
            type Handler(T):
                on(T => Int)

            def take(h: Handler({a: Int, b: Int})) => Int:
                1

            take(Handler::on(\r -> r.a))
        "#},
        Value::int(1),
    );
}

/// A contravariant parameter refuses the covariant direction: a handler that reads `b`
/// does not serve where a handler of `{a: Int}` is demanded.
#[test]
fn a_contravariant_parameter_refuses_a_wider_argument() {
    check_compile_error(
        indoc! {r#"
            type Handler(T):
                on(T => Int)

            def take(h: Handler({a: Int})) => Int:
                1

            take(Handler::on(\r -> r.a + r.b))
        "#},
        "No field .b: {a: Int} has no such field",
    );
}

/// A parameter inside another nominal type takes that type's variance: `Box`'s `T` is
/// covariant, so `Outer`'s is too.
#[test]
fn a_parameter_inside_another_nominal_type_takes_its_variance() {
    check_scalar(
        indoc! {r#"
            type Box(T):
                boxed(T)

            type Outer(T):
                wrapped(Box(T))

            def take(x: Outer({a: Int})) => Int:
                1

            take(Outer::wrapped(Box::boxed((a=1, b=2))))
        "#},
        Value::int(1),
    );
}

/// A parameter in both a domain and a codomain is invariant: equating `{a: Int}` with
/// `{a: Int, b: Int}` leaves the field `b` missing from one side.
#[test]
fn an_invariant_parameter_relates_only_equal_arguments() {
    check_compile_error(
        indoc! {r#"
            type Transform(T):
                cell(T, T => T)

            def take(c: Transform({a: Int})) => Int:
                1

            c: Transform({a: Int, b: Int}) = Transform::cell((a=1, b=2), \r -> r)
            take(c)
        "#},
        "has no such field",
    );
}

/// A join of two applications of an invariant type is typed at what both arms accept, or
/// refused with a diagnostic; it never reaches a compiler panic. `Transform`'s `T` occurs at both
/// polarities, so the join's argument has an input side and an output side
/// (`src/ccl/design/nominal-types.md`, "Variance").
#[rstest_log::rstest]
#[case::equal_after_widening(indoc! {r#"
    type Transform(T):
        cell(T, T => T)

    c = 1 > 0
    x = Transform::cell(1, \r -> r) if c else Transform::cell(2, \r -> r + 1)
    7
"#})]
#[case::no_common_argument(indoc! {r#"
    type Transform(T):
        cell(T, T => T)

    c = 1 > 0
    x = Transform::cell((a=1), \r -> r) if c else Transform::cell((a=1, b=2), \r -> r)
    7
"#})]
fn a_join_of_an_invariant_type_reaches_no_compiler_panic(#[case] src: &str) {
    if let Err(payload) = std::panic::catch_unwind(|| super::helpers::run_pipeline(src)) {
        let msg = payload
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            !msg.contains("produced an invalid tree") && !msg.contains("closure bridge"),
            "a compiler panic, not a diagnostic: {msg}"
        );
    }
}

/// An argument at an equality position, here a map's keys, is one type on both sides of a
/// relation, so a join whose arguments differ is refused, as two collections over different
/// domains are.
#[test]
fn a_join_at_different_arguments_of_an_equality_position_is_refused() {
    check_compile_error(
        indoc! {r#"
            type Index(K):
                index(FullMap(K, Int))

            c = 1 > 0
            x = Index::index(map([(1, 10)])) if c else Index::index(map([(2, 20)]))
            7
        "#},
        "have no common type",
    );
}

/// Two nominal types have no join, and neither has one with a structural type.
#[test]
fn a_nominal_type_joins_with_no_other_type() {
    check_compile_error(
        indoc! {r#"
            type UserId = Int
            type OrderId = Int

            def pick(c: Bool) => Int:
                x = UserId::new(1) if c else OrderId::new(2)
                1

            pick(True)
        "#},
        "Conflicting Types: UserId | OrderId",
    );
    check_compile_error(
        indoc! {r#"
            type UserId = Int

            def pick(c: Bool) => Int:
                x = UserId::new(1) if c else 2
                1

            pick(True)
        "#},
        "Conflicting Types: Int | UserId",
    );
}

/// Two values of one nominal type join to it.
#[test]
fn values_of_one_nominal_type_join_to_it() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            def pick(c: Bool) => Shape:
                Shape::circle(1) if c else Shape::rect(2, 3)

            pick(False)
        "#},
        ctor("rect", make_tuple(&[Value::int(2), Value::int(3)])),
    );
}

/// Two values built by one constructor join to a value known to be built by it, at the joined
/// payload type: a `match` over the join reads that, and so does an unwrap, which takes only a
/// value known to be `Option::some`. The joined payload type may read a name the constructor's
/// predicate does not: here `x`'s type reads the parameter `n`.
#[rstest]
#[case::literal_payloads_matched(
    indoc! {"
        out = test_sink()
        c = 1 > 0
        o = Option::some(1) if c else Option::some(2)
        t = match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        out << t
    "},
    "[(): 1]"
)]
#[case::computed_payloads_matched(
    indoc! {"
        out = test_sink()
        i = 2
        o = Option::some(i) if i > 1 else Option::some(i + 10)
        t = match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        out << t
    "},
    "[(): 2]"
)]
#[case::literal_payloads_unwrapped(
    indoc! {"
        out = test_sink()
        c = 1 > 0
        o = Option::some(1) if c else Option::some(2)
        out << o!
    "},
    "[(): 1]"
)]
#[case::payload_type_reading_a_parameter_matched(
    indoc! {"
        out = test_sink()
        def f(n: Int, x: {Int where _ > n}) => Int:
            o = Option::some((x, 1)) if n > 0 else Option::some((x, 2))
            match o:
                case Option::some(p):
                    p.1
                case Option::none:
                    0
        out << f(1, 5)
    "},
    "[(): 1]"
)]
#[case::payload_type_reading_a_parameter_unwrapped(
    indoc! {"
        out = test_sink()
        def f(n: Int, x: {Int where _ > n}) => Int:
            o = Option::some((x, 1)) if n > 0 else Option::some((x, 2))
            o!.1
        out << f(1, 5)
    "},
    "[(): 1]"
)]
fn a_join_of_one_constructor_is_known_to_be_built_by_it(
    #[case] code: &str,
    #[case] expected: &str,
) {
    check_sink(code, expected);
}

/// BUG: a call to a function whose result joins two values built by one constructor, where the
/// payload type reads the function's parameter, fails to compile. The refinement recording the
/// constructor reads the parameter through the function's binder. The run that types the
/// predicate at the joined base has no parameter for that reference, so coalescing drops the
/// refinement from the function's type (`src/ccl/design/type-inference.md`, "A predicate is typed
/// at its base"). The call's type still carries it, and the post-inference check refuses the
/// call. The expected result is `1`. Remove `should_panic` when fixed; the assertion then checks
/// the language result.
#[rstest]
#[case::matched(indoc! {"
    t = match f(1, 5):
            case Option::some(p):
                p.1
            case Option::none:
                0
    out << t
"})]
#[case::unwrapped("out << f(1, 5)!.1")]
#[should_panic(expected = "post-inference produced an invalid tree")]
fn bug_a_returned_join_whose_payload_reads_a_parameter(#[case] call: &str) {
    let program = indoc! {"
        out = test_sink()
        def f(n: Int, x: {Int where _ > n}):
            Option::some((x, 1)) if n > 0 else Option::some((x, 2))
    "};
    check_sink(&format!("{program}{call}"), "[(): 1]");
}

/// A nominal value inside a product joins component by component, in a tuple and in a
/// record, whichever arm holds the value.
#[rstest_log::rstest]
#[case::a_tuple_first_arm(
    "(Shape::circle(1), 2) if c else (Shape::dot, 3)",
    make_tuple(&[ctor("circle", Value::int(1)), Value::int(2)])
)]
#[case::a_tuple_second_arm(
    "(Shape::circle(1), 2) if not c else (Shape::dot, 3)",
    make_tuple(&[ctor("dot", Value::Unit), Value::int(3)])
)]
#[case::a_record(
    "(s=Shape::circle(1), n=2) if c else (s=Shape::dot, n=3)",
    make_record(&[("s", ctor("circle", Value::int(1))), ("n", Value::int(2))])
)]
fn a_product_of_nominal_values_joins(#[case] join: &str, #[case] expected: Value) {
    let program = indoc! {"
        type Shape:
            circle(Int)
            dot

        c = 1 > 0
    "};
    check_scalar(&format!("{program}{join}\n"), expected);
}

/// An alias may name a nominal type, and a constructor's parameter type may name an alias
/// declared above it.
#[test]
fn aliases_and_nominal_types_name_each_other() {
    check_scalar(
        indoc! {r#"
            Cents = Int

            type Order:
                placed(Cents)

            Placed = {Order, Cents}

            p: Placed = (Order::placed(5), 5)
            p.0
        "#},
        ctor("placed", Value::int(5)),
    );
}

/// A constructor's parameter type may name a refined alias. The constructor is bound
/// outside the alias's declaration, so its predicate names no binding (`src/ccl/design/ir.md`,
/// "Type aliases resolve where they are declared").
#[test]
fn a_constructor_parameter_may_name_a_refined_alias() {
    check_scalar(
        indoc! {r#"
            Count = {Int where _ >= 0}

            type Stock:
                held(Count)

            def restock(n: Count) => Stock:
                Stock::held(n)

            restock(2)
        "#},
        ctor("held", Value::int(2)),
    );
}

/// A refinement on a constructor's parameter is discharged where the constructor is
/// called.
#[test]
fn a_constructor_discharges_its_refinement() {
    check_scalar(
        indoc! {r#"
            type Price = {Int where _ >= 0}

            Price::new(3)
        "#},
        ctor("new", Value::int(3)),
    );
    check_compile_error(
        indoc! {r#"
            type Price = {Int where _ >= 0}

            Price::new(-3)
        "#},
        "expected {Int where _ >= 0}, found {Int where _ == -3}",
    );
}

#[test]
fn declaration_errors_name_what_is_wrong() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Tree:
                    leaf
                    node(Tree, Tree)

                Tree::leaf
            "#},
            "`Tree` reaches itself",
        ),
        (
            indoc! {r#"
                type A:
                    a(B)
                    stop
                type B:
                    b(A)

                A::stop
            "#},
            "`A` reaches itself through its constructors' parameter types (A → B → A)",
        ),
        (
            indoc! {r#"
                type Price = Int
                Price = Int

                1
            "#},
            "`Price` is declared by a `type` in this module",
        ),
        (
            indoc! {r#"
                type Box(Int):
                    boxed(Int)

                1
            "#},
            "`Int` is a built-in type and cannot name a type parameter",
        ),
        (
            indoc! {r#"
                type Pair(T, T):
                    pair(T)

                1
            "#},
            "type parameter `T` is declared twice",
        ),
        (
            indoc! {r#"
                type Box:
                    boxed(_)

                1
            "#},
            "a constructor's parameter type is written in full",
        ),
        (
            indoc! {r#"
                type Box(T):
                    empty

                Box::empty
            "#},
            "type parameter `T` of `Box` appears in no constructor",
        ),
        // An abstract type's representation is hidden from other modules, but its variance is
        // still read off its constructors.
        (
            indoc! {r#"
                pub abstract type Tag(T):
                    tag(Int)

                1
            "#},
            "type parameter `T` of `Tag` appears in no constructor",
        ),
        // A declaration naming one that failed reports the first failure alone.
        (
            indoc! {r#"
                type A(T) = Int
                type B = A(Int)

                1
            "#},
            "type parameter `T` of `A` appears in no constructor",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(Int)
                    circle(Int)

                Shape::circle(1)
            "#},
            "declares the constructor `circle` twice",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(Int)
                type Shape:
                    square(Int)

                Shape::circle(1)
            "#},
            "`Shape` is declared twice",
        ),
        (
            indoc! {r#"
                type Map = Int

                1
            "#},
            "`Map` is a built-in type",
        ),
        (
            indoc! {r#"
                def f(x):
                    type Inner = Int
                    x

                f(1)
            "#},
            "a `type` is declared at a module's top level",
        ),
        (
            indoc! {r#"
                def f(x: Int) => Int:
                    y = x
                    type Inner = Int

                f(1)
            "#},
            "a `type` is declared at a module's top level",
        ),
        (
            indoc! {r#"
                x = 1
                type Price = Int
            "#},
            "`type Price` binds no value, so it cannot end a module",
        ),
        (
            indoc! {r#"
                limit := 10
                type Rate = {Int where _ <= limit}

                Rate::new(3)
            "#},
            "`limit` is a mutable variable, so it is not a constant",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// A name declared twice is reported at the second declaration, with the first labelled.
#[test]
fn a_repeated_declaration_names_the_first() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Shape:
                    circle(Int)
                type Shape:
                    square(Int)

                Shape::circle(1)
            "#},
            "first declared here",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(Int)
                    circle(Int)

                Shape::circle(1)
            "#},
            "first declared here",
        ),
        (
            indoc! {r#"
                type Price = Int
                Price = Int

                1
            "#},
            "declared by the `type` here",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

#[test]
fn constructor_use_errors_name_what_is_wrong() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Light:
                    on
                    off

                Light::on()
            "#},
            "is a value and not a function",
        ),
        (
            indoc! {r#"
                type Shape:
                    rect(w: Int, h: Int)

                Shape::rect(1)
            "#},
            "`Shape::rect` takes 2 arguments, got 1",
        ),
        (
            indoc! {r#"
                type Shape:
                    rect(w: Int, h: Int)

                Shape::square(1)
            "#},
            "`Shape` declares no constructor or function `square`",
        ),
        (
            indoc! {r#"
                type Box(T):
                    boxed(T)

                b: Box = Box::boxed(1)
                b
            "#},
            "`Box` takes 1 type argument, got 0",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

// ---------------------------------------------------------------------------
// Taking a value apart: `match` arms and constructor patterns
// ---------------------------------------------------------------------------

#[test]
fn a_match_dispatches_on_the_constructor() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            def area(s: Shape) => Int:
                match s:
                    case Shape::circle(r):
                        r * r * 3
                    case Shape::rect(w, h):
                        w * h

            area(Shape::rect(3, 4)) + area(Shape::circle(2))
        "#},
        Value::int(24),
    );
}

/// The arms name the scrutinee's type, so the scrutinee needs no annotation.
#[test]
fn a_constructor_arm_determines_the_scrutinee_type() {
    check_scalar(
        indoc! {r#"
            type Light:
                on
                off

            def lit(l):
                match l:
                    case Light::on:
                        1
                    case Light::off:
                        0

            lit(Light::on)
        "#},
        Value::int(1),
    );
}

/// `case _:` covers the constructors no arm names, and `_` declines a parameter.
#[test]
fn a_default_arm_and_an_ignored_parameter() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)
                empty

            def width(s: Shape) => Int:
                match s:
                    case Shape::rect(w, _):
                        w
                    case _:
                        0

            width(Shape::rect(5, 9)) + width(Shape::empty)
        "#},
        Value::int(5),
    );
}

/// A parameterised type's arm binds its parameter at the scrutinee's argument.
#[test]
fn a_parameterised_arm_binds_at_the_argument() {
    check_scalar(
        indoc! {r#"
            type Maybe(T):
                just(T)
                empty

            def or_zero(m: Maybe(Int)) => Int:
                match m:
                    case Maybe::just(v):
                        v
                    case Maybe::empty:
                        0

            or_zero(Maybe::just(7)) + or_zero(Maybe::empty)
        "#},
        Value::int(7),
    );
}

/// A type with one constructor is taken apart by assignment, and the binder keeps the
/// constructor's refinement.
#[test]
fn a_single_constructor_type_destructures_by_assignment() {
    check_scalar(
        indoc! {r#"
            type Price = {Int where _ >= 0}

            def half(n: {Int where _ >= 0}) => Int:
                n // 2

            p = Price::new(10)
            Price::new(c) = p
            half(c)
        "#},
        Value::int(5),
    );
}

/// A constructor of several parameters destructures by assignment into one name per
/// parameter, `_` declining one, at the top level and in a `def`.
#[test]
fn a_constructor_of_several_parameters_destructures_by_assignment() {
    check_scalar(
        indoc! {r#"
            type Pair:
                pair(Int, Int)

            def diff(p: Pair) => Int:
                Pair::pair(a, b) = p
                a - b

            Pair::pair(x, y) = Pair::pair(3, 4)
            Pair::pair(_, z) = Pair::pair(5, 6)
            x * y + z + diff(Pair::pair(9, 4))
        "#},
        Value::int(23),
    );
}

/// A destructuring assignment in a loop body that writes a mutable variable binds its
/// A destructuring assignment inside a transaction block binds per-transaction locals, as
/// `x = 𝑣` does there.
#[test]
fn a_destructuring_assignment_in_a_transaction() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            c: Cell(Int) := 0
            with begin():
                Price::new(x) = Price::new(3)
                c := c + x
            await_final(c)
        "#},
        Value::int(3),
    );
}

/// names for the rest of the iteration, as `x = e` does.
#[test]
fn a_destructuring_assignment_in_a_loop_that_accumulates() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            type Pair:
                pair(Int, Int)

            total := 0
            for p in [Pair::pair(1, 2), Pair::pair(3, 4)]:
                Pair::pair(a, b) = p
                Price::new(c) = Price::new(a * b)
                total := total + c
            total
        "#},
        Value::int(14),
    );
}

#[test]
fn a_record_payload_destructures_and_projects() {
    check_scalar(
        indoc! {r#"
            type Price = {amount: Int}

            Price::new(r) = Price::new((amount=3))
            r.amount
        "#},
        Value::int(3),
    );
}

#[test]
fn match_errors_name_what_is_wrong() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Pair:
                    pair(Int, Int)

                match Pair::pair(1, 2):
                    case Pair::pair(a, a):
                        a
            "#},
            "`a` is bound twice in the pattern `Pair::pair(…)`",
        ),
        (
            indoc! {r#"
                type Pair:
                    pair(Int, Int)

                Pair::pair(a, a) = Pair::pair(1, 2)
                a
            "#},
            "`a` is bound twice in the pattern `Pair::pair(…)`",
        ),
        // A nominal value is not a variant, and a variant is not a nominal value, though
        // the one is represented as the other.
        (
            indoc! {r#"
                type Light:
                    on
                    off

                match Light::on:
                    case `on:
                        1
                    case `off:
                        0
            "#},
            "Type mismatch for the matched value: expected {`off{",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off

                match `on(()):
                    case Light::on:
                        1
                    case Light::off:
                        0
            "#},
            "expected Light, found {`on}",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(radius: Int)
                    rect(w: Int, h: Int)

                def area(s: Shape) => Int:
                    match s:
                        case Shape::circle(r):
                            r

                area(Shape::circle(1))
            "#},
            "`match` over `Shape` has no arm for `Shape::rect`",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(radius: Int)
                    rect(w: Int, h: Int)

                def area(s: Shape) => Int:
                    match s:
                        case Shape::rect(w):
                            w
                        case _:
                            0

                area(Shape::circle(1))
            "#},
            "declares 2 parameters, so its pattern binds 2; this one binds 1",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off

                def lit(l: Light) => Int:
                    match l:
                        case Light::on(x):
                            1
                        case _:
                            0

                lit(Light::on)
            "#},
            "`Light::on` declares no parameters, so its pattern takes no parentheses",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off

                def lit(l: Light) => Int:
                    match l:
                        case Light::on:
                            1
                        case `off:
                            0

                lit(Light::on)
            "#},
            "mixes variant tags and constructors",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off
                type Door:
                    open
                    shut

                def lit(l: Light) => Int:
                    match l:
                        case Light::on:
                            1
                        case Door::open:
                            0

                lit(Light::on)
            "#},
            "names constructors of `Light` and of `Door`",
        ),
        (
            indoc! {r#"
                type Shape:
                    circle(radius: Int)
                    rect(w: Int, h: Int)

                Shape::circle(r) = Shape::circle(1)
                r
            "#},
            "`Shape` declares 2 constructors, so a pattern naming one of them can fail",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off
                type Door:
                    open
                    shut

                def lit(l: Light) => Int:
                    match l:
                        case Door::open:
                            1
                        case _:
                            0

                lit(Light::on)
            "#},
            "Type mismatch for the matched value: expected Door, found Light",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off

                def lit(l: Light) => Int:
                    match l:
                        case Light::on:
                            1
                        case Light::on:
                            2
                        case _:
                            0

                lit(Light::on)
            "#},
            "`match` has two `case Light::on` arms",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off
                type Door:
                    on
                    shut

                def lit(l: Light) => Int:
                    match l:
                        case Light::on:
                            1
                        case Door::on:
                            2
                        case _:
                            0

                lit(Light::on)
            "#},
            "names constructors of `Light` and of `Door`",
        ),
        (
            indoc! {r#"
                def lit(l):
                    match l:
                        case Lamp::on:
                            1
                        case _:
                            0

                lit(1)
            "#},
            "`Lamp` is not a nominal type this module declares",
        ),
        (
            indoc! {r#"
                type Light:
                    on
                    off

                def lit(l: Light) => Int:
                    match l:
                        case Light::dim:
                            1
                        case _:
                            0

                lit(Light::on)
            "#},
            "`Light` declares no constructor `dim`",
        ),
        (
            indoc! {r#"
                def f(x):
                    match x:
                        case shop::Shape::circle(r):
                            r
                        case _:
                            0

                f(1)
            "#},
            "`shop` does not name a module here",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// The single-constructor form declares `extract`, which answers the constructor's
/// argument, and is a function value too.
#[test]
fn extract_answers_the_single_constructors_argument() {
    check_scalar(
        indoc! {r#"
            type Price = {amount: Int}

            p = Price::new((amount=3))
            get = Price::extract
            Price::extract(p).amount + get(p).amount
        "#},
        Value::int(6),
    );
    check_scalar(
        indoc! {r#"
            type Wrap(T) = T

            Wrap::extract(Wrap::new(4)) + 1
        "#},
        Value::int(5),
    );
}

/// `extract` answers a collection of collections whole: each group keeps its own domain, which
/// is a subset of the source list's positions, at every level below the extracted one. The
/// groups' type reads the key, which a family parameter names (`docs/chl-spec.md`, "Family
/// parameters").
#[rstest]
#[case::groups(
    indoc! {r#"
        type Box1(V) = V

        g = Box1::new(groupby([1, 2, 3], \x -> x > 1))
        h = g.extract()
        sum([sum(grp) for grp in h])
    "#},
    6
)]
#[case::groups_through_a_family_parameter(
    indoc! {r#"
        type Box1(K, V: K => Type) = (k: K) |=> V(k)

        g = Box1::new(groupby([1, 2, 3], \x -> x > 1))
        h = g.extract()
        sum([sum(grp) for grp in h])
    "#},
    6
)]
#[case::three_levels(
    indoc! {r#"
        type Box1(V) = V

        g = Box1::new([[[1, 2], [3, 4]], [[5, 6], [7, 8]]])
        h = g.extract()
        sum([sum([sum(c) for c in b]) for b in h])
    "#},
    36
)]
fn extract_answers_a_collection_of_groups(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A function's annotated result, a collection of groups taken out of a nominal value, is a
/// comprehension's source.
#[test]
fn an_annotated_functions_collection_of_groups_is_a_source() {
    check_scalar(
        indoc! {r#"
            type Box1(V) = V

            def ex(V, b: Box1(V)) => V:
                match b:
                    case Box1::new(g):
                        g
            b = Box1::new(groupby([1, 2, 3], \x -> x > 1))
            sum([sum(grp) for grp in ex(b)])
        "#},
        Value::int(6),
    );
}

/// Only the single-constructor form declares `extract`.
#[test]
fn a_constructor_list_declares_no_extract() {
    check_compile_error(
        indoc! {r#"
            type Shape:
                circle(radius: Int)

            Shape::extract(Shape::circle(1))
        "#},
        "`Shape` declares no constructor or function `extract`",
    );
}

/// An arm's binder shadows an outer binding of the same name, a root
/// cell included, whose read outside a `with begin():` block would otherwise be refused.
#[test]
fn a_constructor_arms_binder_shadows_an_outer_name() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)

            r: Cell(Int) := 0
            def radius(s: Shape) => Int:
                match s:
                    case Shape::circle(r):
                        r

            radius(Shape::circle(4))
        "#},
        Value::int(4),
    );
}

// ---------------------------------------------------------------------------
// Associated functions and methods
// ---------------------------------------------------------------------------

#[test]
fn an_associated_function_is_reached_through_its_type() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def Price::of_cents(c: Int) => Price:
                Price::new(c)

            make = Price::of_cents
            Price::extract(Price::of_cents(250)) + Price::extract(make(5))
        "#},
        Value::int(255),
    );
}

/// A method is an associated function whose first parameter is `self`, called on a
/// value of its type or through the type.
#[test]
fn a_method_is_called_on_its_receiver() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                Price::extract(self)

            def Price::discounted(self, pct: Int) => Price:
                Price::new(self.cents() - self.cents() * pct // 100)

            p = Price::new(200)
            p.discounted(10).cents() + Price::cents(p)
        "#},
        Value::int(380),
    );
}

/// A method's `self` may carry a refinement of the type it has: in an `impl` block, outside one,
/// and for a type without parameters. Each call proves it, here from `limit`'s value.
#[rstest]
#[case::in_a_block(indoc! {r#"
    limit = 3

    type Pair(T):
        pair(T, T)

    impl Pair(T):
        def first(self: {Pair(T) where limit > 0}) => T:
            match self:
                case Pair::pair(a, _):
                    a

    Pair::pair(4, 5).first()
"#})]
#[case::outside_a_block(indoc! {r#"
    limit = 3

    type Pair(T):
        pair(T, T)

    def Pair::first(T, self: {Pair(T) where limit > 0}) => T:
        match self:
            case Pair::pair(a, _):
                a

    Pair::first(Pair::pair(4, 5))
"#})]
#[case::without_parameters(indoc! {r#"
    limit = 3

    type Price = Int

    def Price::cents(self: {Price where limit > 0}) => Int:
        Price::extract(self)

    Price::new(4).cents()
"#})]
fn a_method_s_self_is_refined(#[case] code: &str) {
    check_scalar(code, Value::int(4));
}

/// A call whose receiver does not meet `self`'s refinement is refused at the call.
#[test]
fn a_receiver_outside_self_s_refinement_is_refused() {
    check_compile_error(
        indoc! {r#"
            limit = 3

            type Price = Int

            impl Price:
                def cents(self: {Price where limit < 0}) => Int:
                    Price::extract(self)

            Price::new(4).cents()
        "#},
        "Type mismatch for this call",
    );
}

/// A refinement of `self` refines the type `self` has: its base names no other type and no
/// other parameters.
#[rstest]
#[case::another_type_in_a_block(
    indoc! {r#"
        type A = Int
        type B = Int

        impl A:
            def f(self: {B where True}) => Int:
                1

        1
    "#},
    "`self` of `A::f` is the `A` the block declares functions of, and an annotation only \
     refines it: `self: {A where …}`"
)]
#[case::other_parameters_in_a_block(
    indoc! {r#"
        type Box(T) = T

        impl Box(T):
            def f(self: {Box(Int) where True}) => Int:
                1

        1
    "#},
    "`self` of `Box::f` is the `Box(T)` the block declares functions of, and an annotation \
     only refines it: `self: {Box(T) where …}`"
)]
#[case::other_parameters_outside_a_block(
    indoc! {r#"
        type Box(T) = T

        def Box::f(T, self: {Box(Int) where True}) => Int:
            1

        1
    "#},
    "`self` of `Box::f` is `Box` at type parameters of the function's own, each named once"
)]
fn a_refinement_of_self_keeps_its_base(#[case] code: &str, #[case] expected: &str) {
    check_compile_error(code, expected);
}

#[test]
fn extract_is_a_method() {
    check_scalar(
        indoc! {r#"
            type Price = {amount: Int}

            Price::new((amount=3)).extract().amount
        "#},
        Value::int(3),
    );
}

/// Two types may each declare a method of one name; the receiver's type picks.
#[test]
fn the_receiver_picks_among_same_named_methods() {
    check_scalar(
        indoc! {r#"
            type Shape:
                circle(radius: Int)
                rect(w: Int, h: Int)

            type Price = Int

            def Shape::size(self) => Int:
                match self:
                    case Shape::circle(r):
                        r
                    case Shape::rect(w, h):
                        w * h

            def Price::size(self) => Int:
                self.extract()

            Shape::rect(2, 3).size() + Price::new(10).size()
        "#},
        Value::int(16),
    );
}

/// An `impl` block declares a parameterised type's methods with its parameters bound once,
/// and one method calls another through `self`.
#[test]
fn an_impl_block_binds_the_types_parameters() {
    check_scalar(
        indoc! {r#"
            type Maybe(T):
                just(T)
                empty

            impl Maybe(T):
                def or_else(self, d: T) => T:
                    match self:
                        case Maybe::just(v):
                            v
                        case Maybe::empty:
                            d

                def unwrap_or(self, d: T) => T:
                    self.or_else(d)

            m: Maybe(Int) = Maybe::just(7)
            n: Maybe(Int) = Maybe::empty
            m.or_else(0) + n.unwrap_or(5)
        "#},
        Value::int(12),
    );
}

/// A receiver's type is known from what precedes the call: a loop variable's from its
/// source, a mutable variable's from its declaration, and a parameter's from the
/// annotation the method's `def` writes on `self` outside an `impl` block.
#[test]
fn a_receivers_type_comes_from_what_precedes_the_call() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            total := 0
            for p in [Price::new(1), Price::new(2)]:
                total := total + p.cents()
            total
        "#},
        Value::int(3),
    );
    check_scalar(
        indoc! {r#"
            type Price = Int

            s: Mut(Price) := Price::new(1)
            for i in [1, 2]:
                s := Price::new(i)
            s.extract()
        "#},
        Value::int(2),
    );
    check_scalar(
        indoc! {r#"
            type Box(T):
                boxed(T)

            def Box::get(T, self: Box(T)) => T:
                match self:
                    case Box::boxed(v):
                        v

            Box::boxed(5).get()
        "#},
        Value::int(5),
    );
}

/// A comprehension's clauses precede its element, so a generator's source gives the
/// element's receiver its type, in a guard and through a nested generator too.
#[test]
fn a_comprehensions_clauses_type_its_elements_receiver() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            ps = [Price::new(1), Price::new(2), Price::new(3)]
            a = sum([p.cents() for p in ps if p.cents() > 1])
            b = sum([p.cents() * q.cents() for p in ps for q in [Price::new(10)]])
            a + b
        "#},
        Value::int(65),
    );
}

/// A method call holds every type's same-named method as a candidate, and only the chosen
/// one is emitted: another type's method declared after the call is no error.
#[test]
fn an_unchosen_candidate_declared_later_is_no_error() {
    check_scalar(
        indoc! {r#"
            type A = Int
            type B = Int

            def A::m(self) => Int:
                1

            def f(a: A) => Int:
                a.m()

            def B::m(self) => Int:
                2

            f(A::new(1))
        "#},
        Value::int(1),
    );
}

#[test]
fn method_errors_name_what_is_wrong() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                def f(T, x: T) => Int:
                    x.cents()

                f(Price::new(1))
            "#},
            "`T` is not a nominal type, so it has no methods",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                Price::new(1).cents(2)
            "#},
            "`Price::cents` takes 0 arguments after `self`, got 1",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::plus(self, n: Int) => Int:
                    self.extract() + n

                Price::new(1).plus()
            "#},
            "`Price::plus` takes 1 argument after `self`, got 0",
        ),
        (
            indoc! {r#"
                type Price = Int

                Price::new(1).extract(2)
            "#},
            "`Price::extract` takes 0 arguments after `self`, got 1",
        ),
        (
            indoc! {r#"
                type A = Int

                def f(a: A) => Int:
                    a.m()

                def A::m(self) => Int:
                    1

                f(A::new(1))
            "#},
            "Unbound variable: 'A::m'",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                def total(p):
                    p.cents()

                total(Price::new(1))
            "#},
            "nothing but the uses of a definition polymorphic over that type determines it; \
             annotate the receiver",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                r = (cents=1)
                r.cents()
            "#},
            "is not a nominal type, so it has no methods",
        ),
        (
            indoc! {r#"
                type Price = Int
                type Cost = Int

                def Price::cents(self) => Int:
                    self.extract()

                Cost::new(1).cents()
            "#},
            "`Cost` has no method `cents`",
        ),
        (
            indoc! {r#"
                type Price = Int

                Price::new(1).cents()
            "#},
            "no type this module declares or reaches has a method `cents`",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::new(c: Int) => Price:
                    Price::new(c)

                1
            "#},
            "`Price::new` is already declared",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::a(self) => Int:
                    1

                impl Price:
                    def a(self) => Int:
                        2

                1
            "#},
            "first declared here",
        ),
        (
            indoc! {r#"
                type Box(T):
                    boxed(T)

                def Box::get(self) => Int:
                    1

                1
            "#},
            "`self` of `Box::get` needs its type",
        ),
        (
            indoc! {r#"
                def Lamp::on(self) => Int:
                    1

                1
            "#},
            "`Lamp` is not a nominal type this module declares",
        ),
        (
            indoc! {r#"
                type Price = Int

                def f(x):
                    def Price::g(self) => Int:
                        1
                    x

                f(1)
            "#},
            "an associated function is declared at a module's top level",
        ),
        (
            indoc! {r#"
                type A = Int
                type B = Int

                def A::size(self) => Int:
                    1
                def B::size(self) => Int:
                    2

                def pick(c: Bool):
                    if c:
                        A::new(1)
                    else:
                        B::new(1)

                pick(True).size()
            "#},
            "is called on a value stated to be both",
        ),
        (
            indoc! {r#"
                type Box(T):
                    boxed(T)

                impl Box:
                    def get(self) => Int:
                        1

                1
            "#},
            "`Box` takes 1 type parameter, and `impl Box` names 0",
        ),
        (
            indoc! {r#"
                type Price = Int
                type Cost = Int

                impl Price:
                    def Cost::f(self) => Int:
                        1

                1
            "#},
            "a `def` in `impl Price:` belongs to `Price`",
        ),
        (
            indoc! {r#"
                type Price = Int

                impl Price:
                    def a(self) => Int:
                        self.b()
                    def b(self) => Int:
                        self.a()

                1
            "#},
            "call each other in a cycle",
        ),
        (
            indoc! {r#"
                type Price = Int

                impl Price:
                    def a(self) => Int:
                        self.a()

                1
            "#},
            "`Price::a` calls itself; a function does not reach itself",
        ),
        (
            indoc! {r#"
                type A = Int
                type B = Int

                impl A:
                    def f(self: B) => Int:
                        1

                1
            "#},
            "`self` of `A::f` is the `A` the block declares functions of, and an annotation \
             only refines it: `self: {A where …}`",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::f(self: Price) => Int:
                    1

                1
            "#},
            "`self` of `Price::f` is a `Price`, and an annotation only refines it: \
             `self: {Price where …}`",
        ),
        (
            indoc! {r#"
                type Box(T) = T

                def Box::f(T, self: Box(Int)) => Int:
                    1

                1
            "#},
            "`self` of `Box::f` is `Box` at type parameters of the function's own, each named \
             once: `self: Box(T)`",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::f(x: Int, self) => Int:
                    1

                1
            "#},
            "`self` of `Price::f` is not its first parameter",
        ),
        (
            indoc! {r#"
                t = (\x -> x + 1, 2)
                t.0(1)
            "#},
            "`.0(…)` calls a method, and `0` is a position, which names no method; the function \
             element 0 holds is called as `(t.0)(…)`",
        ),
        (
            indoc! {r#"
                r = (f=\x -> x + 1)
                r.f(1)
            "#},
            "no type this module declares or reaches has a method `f`; the function a field \
             holds is called as `(r.f)(…)`",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// The functions of an `impl` block reach each other in any order.
#[test]
fn an_impl_blocks_functions_reach_each_other() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            impl Price:
                def doubled(self) => Int:
                    self.cents() * 2
                def cents(self) => Int:
                    self.extract()

            Price::new(21).doubled()
        "#},
        Value::int(42),
    );
}

/// What states a receiver's type before its call, which resolves the call where it stands
/// (`src/ccl/design/nominal-types.md`, "Method calls"): the receiver's own expression, a
/// binding's definition, a parameter's annotation, a function's declared result, a
/// comprehension's source, and an earlier call of the chain.
#[test]
fn what_states_a_receivers_type_before_its_call() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            impl Price:
                def cents(self) => Int:
                    self.extract()
                def plus(self, n: Int) => Price:
                    Price::new(self.cents() + n)

            def of(c: Int) => Price:
                Price::new(c)

            def cents_of(p: Price) => Int:
                p.cents()

            p = Price::new(1)
            each = sum([q.cents() for q in [Price::new(10), Price::new(20)]])
            chained = Price::new(0).plus(5000).cents()
            Price::new(100).cents() + p.cents() + cents_of(p) + of(1000).cents() + each + chained
        "#},
        Value::int(6132),
    );
}

/// A call whose receiver's type nothing before it states waits for it: a lambda's parameter
/// typed by the call it is passed to, a parameter a later statement of its definition passes
/// where a nominal type is declared, from the call's own statement or from one a `let` binds,
/// and a monomorphic binding's lambda typed by a later definition's call
/// (`src/ccl/design/nominal-types.md`, "Method calls").
#[test]
fn a_method_call_waits_for_its_receivers_type() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            impl Price:
                def cents(self) => Int:
                    self.extract()

            def apply_to(f: Price => Int, x: Price) => Int:
                f(x)

            def takes(p: Price) => Int:
                p.extract()

            def twice(p) => Int:
                p.cents() + takes(p)

            def held(p) => Int:
                c = p.cents()
                c + takes(p)

            def id(x):
                x

            f = id(\p -> p.cents())

            def later(u) => Int:
                f(Price::new(100))

            apply_to(\p -> p.cents(), Price::new(1)) + twice(Price::new(10)) + held(Price::new(1000)) + later(0)
        "#},
        Value::int(2121),
    );
}

/// A waiting call instantiates the method its receiver's type selects as a call where it
/// stands would: the method's own type parameters at the call's types, and its requirements
/// at those.
#[test]
fn a_waiting_call_instantiates_the_selected_method() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def Price::larger(T, self, a: T, b: T) => T requires Orderable(T, T):
                a if a > b else b

            def apply_to(f: Price => Int, x: Price) => Int:
                f(x)

            def takes(p: Price) => Int:
                p.extract()

            def pick(p) => Int:
                p.larger(3, 9) + takes(p)

            apply_to(\p -> p.larger(30, 20), Price::new(1)) + pick(Price::new(1))
        "#},
        Value::int(40),
    );
    check_compile_error(
        indoc! {r#"
            type Price = Int

            def Price::larger(T, self, a: T, b: T) => T requires Orderable(T, T):
                a if a > b else b

            def apply_to(f: Price => Int, x: Price) => Int:
                f(x)

            apply_to(\p -> p.larger(\x -> x, \y -> y), Price::new(1))
        "#},
        "No Orderable instance",
    );
}

/// A method call's receiver is the first of its arguments whatever the others' types are: with
/// `a`'s unknown at `p.plus(a)`, a later statement selects the waiting call's method, and an
/// earlier one resolves the call where it stands.
#[test]
fn a_receiver_is_found_beside_an_argument_of_unknown_type() {
    for pick in [
        indoc! {r#"
            def pick(p, a):
                p.plus(a) + takes(p)
        "#},
        indoc! {r#"
            def pick(p, a):
                t = takes(p)
                p.plus(a) + t
        "#},
    ] {
        check_scalar(
            &format!(
                "{}{pick}\npick(Price::new(1), 4)\n",
                indoc! {r#"
                    type Price = Int

                    def Price::plus(self, n: Int) => Int:
                        self.extract() + n

                    def takes(p: Price) => Int:
                        p.extract()

                "#}
            ),
            Value::int(6),
        );
    }
}

/// A call whose receiver's type is unknown where it stands reaches a function of the block
/// it stands in that the block declares after it.
#[test]
fn a_waiting_call_reaches_a_later_function_of_its_block() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            def apply_to(f: Price => Int, x: Price) => Int:
                f(x)

            impl Price:
                def doubled(self) => Int:
                    apply_to(\p -> p.seven(), self) * 2
                def seven(self) => Int:
                    7

            Price::new(21).doubled()
        "#},
        Value::int(14),
    );
}

/// A waiting call emits only the function of its block that its receiver's type selects. In
/// each program the receiver is a `B`, so the call reaches neither `A::y`, which calls the
/// function the call stands in, nor `A::m`, which is that function.
#[test]
fn a_waiting_call_emits_only_the_function_it_selects() {
    for src in [
        indoc! {r#"
            type A = Int
            type B = Int

            def apply_b(f: B => Int, x: B) => Int:
                f(x)

            def B::y(self) => Int:
                2

            impl A:
                def x(self) => Int:
                    apply_b(\p -> p.y(), B::new(1))
                def y(self) => Int:
                    self.x()

            A::new(1).x()
        "#},
        indoc! {r#"
            type A = Int
            type B = Int

            def apply_b(f: B => Int, x: B) => Int:
                f(x)

            def B::m(self) => Int:
                2

            impl A:
                def m(self) => Int:
                    apply_b(\p -> p.m(), B::new(1))

            A::new(1).m()
        "#},
    ] {
        check_scalar(src, Value::int(2));
    }
}

/// A waiting call whose receiver's type the scheme of the definition it stands in does not
/// quantify waits with the enclosing definition's calls: here `p` is `outer`'s parameter,
/// which `inner`'s type does not mention, so `takes(p)` after `inner`'s use selects the
/// method, whether the call reads `p` itself or a lambda's parameter `p` is passed to.
#[test]
fn a_waiting_call_leaves_a_definition_not_polymorphic_over_its_receiver() {
    for src in [
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def takes(p: Price) => Int:
                p.extract()

            def outer(p) => Int:
                def inner(u) => Int:
                    p.cents()
                inner(0) + takes(p)

            outer(Price::new(5))
        "#},
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def takes(p: Price) => Int:
                p.extract()

            def outer(p) => Int:
                def inner(u):
                    p.cents()
                inner(0) + takes(p)

            outer(Price::new(5))
        "#},
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def takes(p: Price) => Int:
                p.extract()

            def apply(f, x):
                f(x)

            def outer(p) => Int:
                def inner(u):
                    apply(\q -> q.cents(), p)
                inner(0) + takes(p)

            outer(Price::new(5))
        "#},
    ] {
        check_scalar(src, Value::int(10));
    }
}

/// A call whose receiver's type arrives after it reports what it would have reported had the
/// type been known where it stands.
#[test]
fn a_waiting_call_reports_what_its_receivers_type_lacks() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                def apply_to(f, x):
                    f(x)

                apply_to(\p -> p.cents(), 3)
            "#},
            "is not a nominal type, so it has no methods",
        ),
        (
            indoc! {r#"
                type Price = Int
                type Cost = Int

                def Price::cents(self) => Int:
                    self.extract()

                def apply_to(f, x):
                    f(x)

                apply_to(\p -> p.cents(), Cost::new(1))
            "#},
            "`Cost` has no method `cents`",
        ),
        (
            indoc! {r#"
                type Price = Int

                def Price::cents(self) => Int:
                    self.extract()

                def apply_to(f, x):
                    f(x)

                apply_to(\p -> p.cents(1), Price::new(1))
            "#},
            "`Price::cents` takes 0 arguments after `self`, got 1",
        ),
        (
            indoc! {r#"
                type A = Int

                def apply_to(f, x):
                    f(x)

                r = apply_to(\p -> p.m(), A::new(1))

                def A::m(self) => Int:
                    1

                r
            "#},
            "Unbound variable: 'A::m'",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// A second nominal type reaching a waiting call's receiver after the first selected its
/// method states the receiver to be two types, as a join where the call stands does: through a
/// function both types are passed to, in either order of its uses, and through a definition
/// whose scheme keeps the selected call.
#[test]
fn a_second_type_reaching_a_selected_call_is_ambiguous() {
    let with_types = |body: &str| {
        format!(
            "{}{body}",
            indoc! {r#"
                type Price = Int
                type Cost = Int

                def Price::cents(self) => Int:
                    self.extract()

                def Cost::cents(self) => Int:
                    self.extract()

                def takes(p: Price) => Int:
                    p.extract()

            "#}
        )
    };
    for body in [
        indoc! {r#"
            def both(f, x, y):
                f(x) + f(y)

            both(\p -> p.cents(), Price::new(1), Cost::new(2))
        "#},
        indoc! {r#"
            def both(f, x, y):
                f(y) + f(x)

            both(\p -> p.cents(), Price::new(1), Cost::new(2))
        "#},
        indoc! {r#"
            def g(p) => Int:
                p.cents() + takes(p)

            g(Cost::new(3))
        "#},
    ] {
        check_compile_error(
            &with_types(body),
            "`.cents(…)` is called on a value stated to be both `Price` and `Cost`",
        );
    }
}

/// A waiting call a type reaching its receiver has failed reports that failure alone, not
/// also that nothing determined the receiver's type: a type with no such method, in a statement
/// after the call's, and a second type after the first selected the call's method.
#[test]
fn a_failed_waiting_call_reports_once() {
    for (src, needle) in [
        (
            indoc! {r#"
                type Price = Int
                type Cost = Int

                def Price::cents(self) => Int:
                    self.extract()

                def id(x):
                    x

                def apply_c(f: Cost => Int, x: Cost) => Int:
                    f(x)

                g = id(\p -> p.cents())
                c = apply_c(g, Cost::new(4))
                c
            "#},
            "`Cost` has no method `cents`",
        ),
        (
            indoc! {r#"
                type Price = Int
                type Cost = Int

                def Price::cents(self) => Int:
                    self.extract()

                def Cost::cents(self) => Int:
                    self.extract()

                def id(x):
                    x

                def apply_p(f: Price => Int, x: Price) => Int:
                    f(x)

                def apply_c(f: Cost => Int, x: Cost) => Int:
                    f(x)

                g = id(\p -> p.cents())
                apply_p(g, Price::new(4)) + apply_c(g, Cost::new(4))
            "#},
            "both `Price` and `Cost`",
        ),
    ] {
        let errors = compile_errors(&program(src, &[]));
        assert!(errors.contains(needle), "expected {needle:?} in:\n{errors}");
        assert_eq!(report_count(&errors), 1, "{errors}");
    }
}

/// A waiting call's obligation is of a trait of the method's own, which no assumption of a
/// declared trait answers, whatever its name: `Cents(T)` is assumed here, and `T`, the type
/// reaching the receiver of `.Cents()`, still has no methods.
#[test]
fn a_method_named_as_a_trait_is_no_requirement_of_it() {
    check_compile_error(
        indoc! {r#"
            type Price = Int
            type Box = Int

            def Price::Cents(self) => Int:
                self.extract()

            trait Cents(T):
                def get(x: T) => Int

            instance Cents(Box):
                def get(x: Box) => Int:
                    x.extract()

            def apply_to(f, x):
                f(x)

            def f(T, x: T) => Int requires Cents(T):
                apply_to(\p -> p.Cents(), x)

            f(Box::new(7))
        "#},
        "`T` is not a nominal type, so it has no methods",
    );
}

/// A rule that fails drops the calls it selected a function of its block for, which report
/// nothing, as a failed statement's waiting calls do: `"s"` fails the application, and `y`'s
/// `String` result is not checked against the lambda's.
#[test]
fn a_failed_rule_reports_nothing_of_the_methods_it_selected() {
    let errors = compile_errors(&program(
        indoc! {r#"
            type A = Int

            def apply_a(f: A => Int, x: A) => Int:
                f(x)

            impl A:
                def x(self) => Int:
                    apply_a(\p -> p.y(), "s")
                def y(self) => String:
                    "t"

            A::new(1).x()
        "#},
        &[],
    ));
    assert_eq!(report_count(&errors), 1, "{errors}");
    assert!(errors.contains("expected A, found String"), "{errors}");
}

/// A generalized definition's method call that nothing in the definition resolves, on a
/// receiver whose type the definition is polymorphic over, is an error: each use instantiating
/// its own would make the definition polymorphic over every type declaring the method, which a
/// trait states instead (`docs/chl-spec.md`, "Associated functions and methods"). `inner`
/// passes its call to `outer`, which is polymorphic over `p`. A call nothing in the program
/// resolves is an error at the program's end.
#[test]
fn a_generalized_definition_resolves_its_own_method_calls() {
    for src in [
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            f = \x -> x.cents()
            f(Price::new(1))
        "#},
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def g(p) => Int:
                p.cents()

            g(Price::new(1))
        "#},
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def outer(p) => Int:
                def inner(u) => Int:
                    p.cents()
                inner(0)

            outer(Price::new(1))
        "#},
        indoc! {r#"
            type Price = Int

            def Price::cents(self) => Int:
                self.extract()

            def id(x):
                x

            f = id(\p -> p.cents())
            1
        "#},
    ] {
        check_compile_error(
            src,
            "nothing but the uses of a definition polymorphic over that type determines it",
        );
    }
}

/// A call that only its receiver's type resolves reaches a function the block declares
/// after the caller, whichever order the block declares them in.
#[test]
fn a_call_its_receiver_resolves_reaches_a_later_function() {
    for a_block in [
        indoc! {r#"
            impl A:
                def y(self, b: B) => Int:
                    b.x()
                def x(self, b: B) => Int:
                    self.y(b) + 10
        "#},
        indoc! {r#"
            impl A:
                def x(self, b: B) => Int:
                    self.y(b) + 10
                def y(self, b: B) => Int:
                    b.x()
        "#},
    ] {
        let src = format!(
            "{}{a_block}\nA::new(1).x(B::new(2))\n",
            indoc! {r#"
                type A = Int
                type B = Int

                impl B:
                    def x(self) => Int:
                        1
                    def y(self) => Int:
                        2

            "#}
        );
        check_scalar(&src, Value::int(11));
    }
}

/// A function of a block with type parameters is polymorphic to the block's other functions,
/// each call at its own types.
#[test]
fn a_blocks_generic_function_is_polymorphic_to_its_siblings() {
    check_scalar(
        indoc! {r#"
            type Price = Int

            impl Price:
                def both(self) => Int:
                    self.pick(self.cents(), 0) if self.pick(True, False) else 0
                def pick(T, self, a: T, b: T) => T:
                    a
                def cents(self) => Int:
                    self.extract()

            Price::new(7).both()
        "#},
        Value::int(7),
    );
}

/// Two functions of a block that each call the other's name on another type's value do not
/// call each other: each call resolves by its receiver, here to `B`'s methods.
#[test]
fn same_named_calls_on_another_type_are_no_cycle() {
    check_scalar(
        indoc! {r#"
            type A = Int
            type B = Int

            impl B:
                def x(self) => Int:
                    1
                def y(self) => Int:
                    2

            impl A:
                def x(self, b: B) => Int:
                    b.y()
                def y(self, b: B) => Int:
                    b.x()

            A::new(1).x(B::new(2)) * 10 + A::new(1).y(B::new(2))
        "#},
        Value::int(21),
    );
}

/// A method may call the same-named method of another type.
#[test]
fn a_method_delegates_to_another_types_same_named_method() {
    check_scalar(
        indoc! {r#"
            type Price = Int
            type Order = Price

            def Price::size(self) => Int:
                self.extract()

            impl Order:
                def size(self) => Int:
                    self.extract().size() + 1

            Order::new(Price::new(4)).size()
        "#},
        Value::int(5),
    );
}

// ---------------------------------------------------------------------------
// `Option`, which `std` declares and the prelude imports
// ---------------------------------------------------------------------------

/// `Option(T)` is the nominal type `std` declares, built by `Option::some` and
/// `Option::none` and taken apart by arms naming them.
#[test]
fn option_is_built_and_matched_by_its_constructors() {
    check_scalar(
        indoc! {r#"
            def or_zero(o: Option(Int)) => Int:
                match o:
                    case Option::some(v):
                        v
                    case Option::none:
                        0

            wrap = Option::some
            or_zero(Option::some(4)) + or_zero(Option::none) + or_zero(wrap(3))
        "#},
        Value::int(7),
    );
}

/// A checked lookup answers an `Option` of the value type.
#[test]
fn a_checked_lookup_answers_an_option() {
    check_scalar(
        indoc! {r#"
            m = map([(1, 10), (2, 20)])
            a: Option(Int) = m[1]
            match a:
                case Option::some(v):
                    v
                case Option::none:
                    0
        "#},
        Value::int(10),
    );
}

/// `Option::is_none` is a method `std` declares with `Option`.
#[test]
fn option_declares_is_none() {
    check_scalar(
        indoc! {r#"
            m = map([(1, 10)])
            (m[2].is_none(), Option::is_none(m[1]))
        "#},
        make_tuple(&[Value::Bool(true), Value::Bool(false)]),
    );
}

/// `.is_none()` as an `if` condition: the `match` it is puts a value-selecting `Case`'s form in
/// the gate predicate of each of the `if`'s arms.
#[rstest_log::rstest]
#[case::absent("1 if m[2].is_none() else 0", Value::int(1))]
#[case::present("1 if m[1].is_none() else 0", Value::int(0))]
#[case::elif("5 if m[1].is_none() else (7 if m[4].is_none() else 9)", Value::int(7))]
#[case::conjunction("1 if m[2].is_none() and 2 > 1 else 0", Value::int(1))]
#[case::per_element(
    "sum([100 if m[k].is_none() else k for k in [1, 2, 3]])",
    Value::int(104)
)]
fn is_none_as_a_condition(#[case] tail: &str, #[case] expected: Value) {
    check_scalar(
        &indoc::formatdoc!(
            r#"
        m = map([(1, 10), (3, 30)])
        {tail}"#
        ),
        expected,
    );
}

/// `Option`s compare by value where their payloads do, through the instance of `Equatable`
/// that `std` declares (`docs/chl-spec.md`, "Equality and order").
#[test]
fn options_compare_by_value() {
    check_scalar(
        indoc! {r#"
            m = map([(1, 10)])
            (m[1] == Option::some(10), m[2] == Option::none, m[1] == m[2])
        "#},
        make_tuple(&[Value::Bool(true), Value::Bool(true), Value::Bool(false)]),
    );
}

/// An `Option` built in a collection literal's element. Inlining moves the payload's binding into
/// the element and discharges it in every type that names it, where a type may state the payload
/// (`box` of a list literal), and drops what those types state of it where a type may not (an
/// aggregate, a comprehension), as the check after inlining derives
/// (`src/ccl/design/nominal-types.md`, "A constructed value states its constructor and payload").
#[rstest]
#[case::boxed_list("sum([1 for x in [Option::some(box([1]))]])")]
#[case::aggregate("sum([1 for x in [Option::some(sum([1, 2]))]])")]
#[case::boxed_comprehension("sum([1 for x in [Option::some(box([y * 2 for y in [1, 2]]))]])")]
#[case::map_value("sum([1 for k in map([1: Option::some(box([1]))])])")]
#[case::bound_payload(indoc! {r#"
    b = box([1])
    sum([1 for x in [Option::some(b)]])
"#})]
#[case::bound_aggregate(indoc! {r#"
    t = sum([1, 2])
    sum([1 for x in [Option::some(t)]])
"#})]
#[case::aggregate_read_outside_the_list(indoc! {r#"
    t = sum([1, 2])
    sum([1 for x in [Option::some(t)] if t > 0])
"#})]
#[case::payload_also_iterated(indoc! {r#"
    b = box([1])
    sum([1 for x in [Option::some(b)]]) * sum([1 for y in b])
"#})]
fn an_option_built_in_a_collection_literal(#[case] code: &str) {
    check_scalar(code, Value::int(1));
}

/// An `Option` of a boxed list reads through an annotation on a second binding. The declaration of
/// `Option(T)` requires nothing of `T` (`stdlib/src/std.cambra`).
#[rstest]
#[case::unwrap(indoc! {r#"
    y = Option::some(box([1, 2]))
    z: Option(List(Int)) = y
    sum(y!)
"#})]
#[case::matched(indoc! {r#"
    def first(o):
        match o:
            case Option::some(v): v
            case Option::none: box([7])
    y = Option::some(box([1, 2]))
    z: Option(List(Int)) = y
    sum(first(y))
"#})]
fn an_option_of_a_boxed_list_read_through_an_annotation(#[case] code: &str) {
    check_scalar(code, Value::int(3));
}

/// A module's own `Option` shadows the prelude's name, and a checked lookup still answers
/// `std`'s (`docs/chl-spec.md`, "9.16 The std root").
#[test]
fn a_module_s_own_option_shadows_the_prelude_s() {
    check_scalar(
        indoc! {r#"
            type Option:
                yes
                no

            def flag(o: Option) => Int:
                match o:
                    case Option::yes:
                        1
                    case Option::no:
                        0

            m = map([(1, 10)])
            flag(Option::yes) + (10 if m[2].is_none() else 0)
        "#},
        Value::int(11),
    );
}

/// In a program where a module declares its own `Option`, a diagnostic writes `std`'s by its
/// path, so the two read apart (`docs/chl-spec.md`, "9.16 The std root").
#[test]
fn a_diagnostic_writes_std_s_option_by_its_path_where_a_module_declares_its_own() {
    check_compile_error(
        indoc! {"
            type Option(T):
                none
                some(T)

            m = map([(1, 10)])
            def f(o: Option(Int)) => Int:
                0
            f(m[1])
        "},
        "expected Option(Int), found std::Option(",
    );
}

/// In a module that declares its own `Option`, `x!` still unwraps `std`'s, reached through an
/// import that reaches it (`docs/chl-spec.md`, "9.16 The std root").
#[test]
fn an_unwrap_in_a_module_with_its_own_option_reaches_std_s_through_an_import() {
    let root = indoc! {"
        import lib
        type Option:
            yes
        lib::s!
    "};
    check_program_scalar(
        &program(root, &[("lib", "pub s = Option::some(3)\n")]),
        Value::int(3),
    );
}

/// An import of `std` binds `std` and its `use` names beside the prelude's, and both name one
/// type.
#[test]
fn an_explicit_import_of_std_names_the_prelude_s_type() {
    check_scalar(
        indoc! {r#"
            import std use Option as Opt

            def or_zero(o: Opt(Int)) => Int:
                match o:
                    case std::Option::some(v):
                        v
                    case Option::none:
                        0

            m = map([(1, 10)])
            or_zero(m[1]) + or_zero(Option::some(5))
        "#},
        Value::int(15),
    );
}

/// A type declaring its own `is_none` keeps it beside `Option`'s: each `.is_none()` call
/// resolves by its receiver's type.
#[test]
fn a_type_s_own_is_none_beside_option_s() {
    check_scalar(
        indoc! {r#"
            type Light:
                on
                off

            def Light::is_none(self) => Bool:
                match self:
                    case Light::on:
                        False
                    case Light::off:
                        True

            m = map([(1, 10)])
            (Light::off.is_none(), m[1].is_none(), Light::on.is_none(), m[2].is_none())
        "#},
        make_tuple(&[
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
            Value::Bool(true),
        ]),
    );
}

#[test]
fn option_errors_name_what_is_wrong() {
    for (src, needle) in [
        (
            indoc! {r#"
                x: Option(Int) = `some(1)
                x
            "#},
            "annotated as Option(Int), but inferred as {`some{Int where _ == 1}}",
        ),
        (
            indoc! {r#"
                x: Option(Int) = `some(1)
                x
            "#},
            "hint: `Option` is a nominal type, not a variant: build one with `Option::some(v)`",
        ),
        (
            indoc! {r#"
                m = map([(1, 10)])
                match m[1]:
                    case `some(v):
                        v
                    case `none:
                        0
            "#},
            "and match one with `case Option::some(v):` and `case Option::none:`",
        ),
        (
            indoc! {r#"
                def Option::get(T, self: Option(T), d: T) => T:
                    d

                1
            "#},
            "`Option` is not a nominal type this module declares, so `Option::get` has no type \
             to belong to",
        ),
        (
            indoc! {r#"
                x: Option = Option::none
                x
            "#},
            "`Option` takes 1 type argument, got 0",
        ),
    ] {
        check_compile_error(src, needle);
    }
}

/// A nullary constructor's type argument is determined by the use, and a join with a
/// sibling of the same type is one: `Opt::none` joined with `Opt::some(1)` is an `Opt(Int)`,
/// whichever arm it is (`docs/chl-spec.md`, "6.8 Nominal types and methods").
#[rstest_log::rstest]
#[case::the_value_arm_first("Opt::some(1) if c else Opt::none", ctor("some", Value::int(1)))]
#[case::the_nullary_arm_first("Opt::none if c else Opt::some(1)", ctor("none", Value::Unit))]
fn a_join_determines_a_nullary_constructors_argument(#[case] join: &str, #[case] expected: Value) {
    let program = indoc! {"
        type Opt(T):
            some(value: T)
            none

        c = 1 > 0
    "};
    check_scalar(&format!("{program}{join}\n"), expected);
}

/// With nothing to determine it, a nullary constructor's argument is an unresolved type at
/// the use.
#[test]
fn a_nullary_constructor_nothing_determines_is_unresolved() {
    check_compile_error(
        indoc! {r#"
            type Opt(T):
                some(value: T)
                none

            Opt::none
        "#},
        "Nothing determines the type of this expression",
    );
}

/// A collection given to a constructor is compiled as a component of the value: a literal,
/// and a `box` entering the described sum the declaration states.
#[test]
fn a_collection_payload_compiles() {
    check_scalar(
        indoc! {"
            type Arr = Array(3, Int)
            type Bag(T) = List(T)
            a = Arr::new([1, 2, 3])
            b = Bag::new(box([1, 2, 3]))
            7
        "},
        Value::int(7),
    );
}

/// A boxed payload is the collection it boxes when it is taken back out.
#[test]
fn a_boxed_payload_reads_back_as_its_collection() {
    check_scalar(
        indoc! {"
            type Bag(T) = List(T)
            sum(Bag::extract(Bag::new(box([1, 2, 3]))))
        "},
        Value::int(6),
    );
}

/// An instance function that recurses through a value nested six deep, reading its argument's
/// `.extract()` twice at each level. Each call's result is read through every bound its
/// variable has gathered, and constraining one variable below another copies the lower one's
/// bounds onto it, so compaction reaches one variable along many paths: it reads each once per
/// walk. And inlining binds a computed argument the body reads twice rather than copying it to
/// each read. Either one per path doubled the cost at each level beyond the value's own
/// doubling.
#[test]
fn an_instance_function_recursing_through_a_deeply_nested_value() {
    let start = std::time::Instant::now();
    check_scalar(
        indoc! {"
            type Circle = Int
            type Two(T) = {T, T}
            trait Area(S):
                def area(s: S) => Int
            instance Area(Circle):
                def area(s):
                    s.extract()
            instance forall (T) Area(Two(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::area(s.extract().0) + summon(Area(_))::area(s.extract().1)
            c0 = Circle::new(1)
            c1 = Two::new((c0, c0))
            c2 = Two::new((c1, c1))
            c3 = Two::new((c2, c2))
            c4 = Two::new((c3, c3))
            c5 = Two::new((c4, c4))
            c6 = Two::new((c5, c5))
            summon(Area(_))::area(c6)
        "},
        Value::int(64),
    );
    assert!(
        start.elapsed() < std::time::Duration::from_secs(10),
        "compiling took {:?}",
        start.elapsed()
    );
}

/// A chain of `.extract()` calls on a value nested ten deep, each call specializing `extract`
/// at the next type down.
///
/// Each specialization's pin crosses into the clones earlier ones pinned, so extrusion copies
/// them, once per walk rather than once per edge. And a specialization's key is read once per
/// variable under any substitution that acts on none of the names below it, not only under
/// the identity. Either one per edge or per path took several times as long at each call as at
/// the one before.
#[test]
fn a_chain_of_extracts_on_a_deeply_nested_value() {
    let start = std::time::Instant::now();
    check_scalar(
        indoc! {"
            type One(T) = T
            c0 = 1
            c1 = One::new(c0)
            c2 = One::new(c1)
            c3 = One::new(c2)
            c4 = One::new(c3)
            c5 = One::new(c4)
            c6 = One::new(c5)
            c7 = One::new(c6)
            c8 = One::new(c7)
            c9 = One::new(c8)
            c10 = One::new(c9)
            c10.extract().extract().extract().extract().extract().extract().extract().extract().extract().extract()
        "},
        Value::int(1),
    );
    // A debug build compiles this in a few seconds, and CI's runner in about ten; per path,
    // it took over a minute.
    assert!(
        start.elapsed() < std::time::Duration::from_secs(30),
        "compiling took {:?}",
        start.elapsed()
    );
}

/// The declaration can hold a value without an equality instance.
#[test]
fn option_identity_without_equality() {
    check_scalar(
        indoc! {r#"
            type Opaque = Int
            o = Option::some(Opaque::new(4))
            Opaque::extract(o!)
        "#},
        Value::int(4),
    );
}

/// An actual comparison still owes the instance's requirement.
#[test]
fn option_identity_does_not_supply_equality() {
    check_compile_error(
        indoc! {r#"
            type Opaque = Int
            o = Option::some(Opaque::new(4))
            o == o
        "#},
        "No Equatable instance",
    );
}

#[test]
fn option_identity_lookup_with_opaque_payload() {
    check_scalar(
        indoc! {r#"
            type Opaque = Int
            xs = [Opaque::new(4)]
            o = xs[int_to_uint(0)]
            Opaque::extract(o!)
        "#},
        Value::int(4),
    );
}

#[test]
fn option_identity_unwrap_or_without_equality() {
    check_scalar(
        indoc! {r#"
            type Opaque = Int
            def get(o: Option(Opaque)) => Int:
                Opaque::extract(o.unwrap_or(Opaque::new(9)))
            (get(Option::none), get(Option::some(Opaque::new(4))))
        "#},
        make_tuple(&[Value::int(9), Value::int(4)]),
    );
}

#[test]
fn option_identity_checked_result_comparison_requires_equality() {
    check_compile_error(
        indoc! {r#"
            type Opaque = Int
            xs = [Opaque::new(4)]
            o = xs[int_to_uint(0)]
            o == o
        "#},
        "No Equatable instance",
    );
}
