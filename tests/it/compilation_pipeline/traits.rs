//! The traits and instances a module declares, and their functions, read from an instance
//! (`docs/chl-spec.md`, "Summoning an instance", "Declaring a trait", "Declaring an
//! instance"), and the operators' traits on a module's types ("Equality and order").

use std::time::Duration;

use indoc::{formatdoc, indoc};
use rstest::rstest;

use cambra::interpreter::Value;

use super::helpers::{check_compile_error, check_scalar, make_tuple};

#[test]
fn repeated_instance_parameters_bind_consistently() {
    let decl = indoc! {"
        type Duo(A, B) = {A, B}
        trait Tag(C):
            def tag(c: C) => Int
        instance forall (T) Tag(Duo(T, T)):
            def tag(c):
                1
    "};
    let concrete = indoc! {"
        instance Tag(Duo(Int, String)):
            def tag(c):
                2
    "};
    let call = r#"summon(Tag(_))::tag(Duo::new((1, "a")))"#;
    check_scalar(&format!("{decl}{concrete}{call}"), Value::int(2));
    check_compile_error(&format!("{decl}{call}"), "No Tag instance for Tag::tag");
    check_scalar(
        &format!("{decl}summon(Tag(_))::tag(Duo::new((1, 2)))"),
        Value::int(1),
    );
}

/// The declarations the declared-trait cases share: a shape with two nominal types, and a
/// container over a list.
const SHAPES: &str = indoc! {"
    type Circle = Int
    type Square = Int
    trait Area(S):
        def area(s: S) => Int
        def scaled(s: S, k: Int) => S
    instance Area(Circle):
        def area(s) => Int:
            3 * s.extract() * s.extract()
        def scaled(s, k):
            Circle::new(s.extract() * k)
    instance Area(Square):
        def area(s):
            s.extract() * s.extract()
        def scaled(s, k: Int) => Square:
            Square::new(s.extract() * k)
"};

/// A declared trait's functions, read from the instance a summon names, on each type with an
/// instance.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::summoned("summon(Area(_))::area(Circle::new(2))", 12)]
#[case::at_a_stated_type("summon(Area(Circle))::area(Circle::new(2))", 12)]
#[case::other_instance("summon(Area(_))::area(Square::new(3))", 9)]
#[case::qualified_with_an_argument(
    "summon(Area(_))::area(summon(Area(_))::scaled(Square::new(1), 4))",
    16
)]
#[case::function_value(
    indoc! {"
        f = summon(Area(_))::area
        f(Square::new(5))
    "},
    25
)]
#[case::function_value_at_two_types(
    indoc! {"
        f = summon(Area(_))::area
        f(Circle::new(1)) + f(Square::new(2))
    "},
    7
)]
#[case::both_instances_in_one_expression(
    "summon(Area(_))::area(Circle::new(1)) + summon(Area(_))::area(Square::new(2))",
    7
)]
fn a_declared_trait_dispatches_by_type(#[case] call: &str, #[case] expected: i64) {
    check_scalar(&format!("{SHAPES}\n{call}"), Value::int(expected));
}

/// A definition generic over a declared trait, with its requirement stated, named or
/// inferred, is specialized per use, and each use's call runs that use's instance.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::stated(indoc! {"
    def double_area(S, s: S) => Int requires Area(S):
        2 * summon(Area(_))::area(s)
    (double_area(Circle::new(1)), double_area(Square::new(2)))
"})]
#[case::named(indoc! {"
    def double_area(S, s: S) => Int requires a: Area(S):
        2 * a::area(s)
    (double_area(Circle::new(1)), double_area(Square::new(2)))
"})]
#[case::inferred(indoc! {"
    def double_area(s):
        2 * summon(Area(_))::area(s)
    (double_area(Circle::new(1)), double_area(Square::new(2)))
"})]
fn a_generic_definition_uses_each_instance(#[case] code: &str) {
    check_scalar(
        &format!("{SHAPES}\n{code}"),
        make_tuple(&[Value::int(6), Value::int(8)]),
    );
}

/// What reading a trait's function refuses.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::through_the_trait_s_name(
    "Area::area(Circle::new(1))",
    "a trait's functions are read from an instance, not from the trait: write \
     `summon(Area(_))::area`"
)]
#[case::through_the_trait_s_name_as_a_value(
    indoc! {"
        f = Area::area
        f(Circle::new(1))
    "},
    "a trait's functions are read from an instance"
)]
#[case::a_summon_alone(
    "summon(Area(_))",
    "`summon(T)` is an instance, which stands only before `::`"
)]
#[case::a_function_the_trait_does_not_declare(
    "summon(Area(_))::perimeter(Circle::new(1))",
    "`Area` declares no function `perimeter`"
)]
#[case::a_summon_at_a_type_without_an_instance(
    "summon(Area(Int))::area(1)",
    "No Area instance for Area::area: operand 1 is Int"
)]
#[case::an_argument_the_stated_type_refuses("summon(Area(Circle))::area(Square::new(1))", "Square")]
#[case::a_capitalized_requirement_name(
    indoc! {"
        def double(S, s: S) => Int requires A: Area(S):
            2
        1
    "},
    "`A` is capitalized, so it names a type; a requirement's instance is named in lowercase"
)]
#[case::one_name_for_two_requirements(
    indoc! {"
        def double(S, s: S) => Int requires a: Area(S), a: Area(S):
            2
        1
    "},
    "`a` names two requirements of this clause"
)]
#[case::as_a_method(
    "Circle::new(1).area()",
    "no type this module declares or reaches has a method `area`"
)]
#[case::by_a_type_s_name(
    "Circle::area(Circle::new(1))",
    "`Circle` declares no constructor or function `area`"
)]
#[case::qualified_arity(
    "summon(Area(_))::area(Circle::new(1), Circle::new(2))",
    "`Area::area` takes 1 argument, got 2"
)]
#[case::a_parameter_without_its_requirement(
    indoc! {"
        def double(S, s: S) => Int:
            summon(Area(_))::area(s)
        double(Circle::new(1))
    "},
    "No requirement states that `S` is Area"
)]
fn a_trait_function_call_refuses(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(&format!("{SHAPES}\n{code}"), needle);
}

/// A type and a type parameter named after a trait the prelude imports shadow its name, and the
/// operators still require `std`'s traits (`docs/chl-spec.md`, "9.16 The std root").
#[test]
fn a_module_s_own_name_shadows_a_prelude_trait() {
    check_scalar(
        indoc! {"
            type Addable = Int
            def f(Orderable, x: Orderable) => Orderable:
                x
            f(1) + Addable::new(2).extract()
        "},
        Value::int(3),
    );
}

/// A module's own trait named after a prelude trait, with its own instance, leaves the
/// operator on `std`'s: `+` adds (`docs/chl-spec.md`, "9.16 The std root").
#[test]
fn an_operator_requires_std_s_trait_beside_a_module_s_own_of_its_name() {
    check_scalar(
        indoc! {"
            trait Addable(A, B):
                Output
                def add(a: A, b: B) => Output
            instance Addable(Int, Int):
                Output = Int
                def add(a, b):
                    a * b
            1 + 2
        "},
        Value::int(3),
    );
}

/// Under a module's own trait of the prelude trait's name, a missing requirement names `std`'s
/// by its path, apart from the one the `requires` clause states.
#[test]
fn a_missing_requirement_names_std_s_trait_by_its_path_where_a_module_shadows_it() {
    check_compile_error(
        indoc! {"
            trait Addable(A, B):
                Output
                def add(a: A, b: B) => Output
            instance Addable(Int, Int):
                Output = Int
                def add(a, b):
                    a * b
            def twice(T, x: T) => T requires Addable(T, T):
                x + x
            twice(3)
        "},
        "No requirement states that `T` is std::Addable",
    );
}

/// A trait with no block declares nothing, and its instances state only that their types
/// satisfy it (`docs/chl-spec.md`, "Declaring a trait").
#[test]
fn a_trait_with_no_block_is_satisfied_by_its_instances() {
    check_scalar(
        indoc! {"
            type Circle = Int
            trait Round(S)
            instance Round(Circle)
            def radius(S, s: S) => Int requires Round(S):
                1
            radius(Circle::new(3))
        "},
        Value::int(1),
    );
}

/// In its trait's own module, an instance may be for a base type alone (`docs/chl-spec.md`,
/// "Declaring an instance").
#[test]
fn an_instance_in_its_trait_s_module_may_be_for_a_base_type() {
    check_scalar(
        indoc! {"
            trait Area(S):
                def area(s: S) => Int
            instance Area(Int):
                def area(s):
                    s * s
            summon(Area(Int))::area(5)
        "},
        Value::int(25),
    );
}

/// An instance of a nominal type with parameters, at two element types.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::associated_type(
    indoc! {"
        type Two(T) = {T, T}
        trait Pair(C):
            Elem
            def left(c: C) => Elem
            def swap(c: C) => C
        instance forall (T) Pair(Two(T)):
            Elem = T
            def left(c):
                c.extract().0
            def swap(c):
                Two::new((c.extract().1, c.extract().0))
        (
            summon(Pair(_))::left(Two::new((7, 8))),
            summon(Pair(_))::left(summon(Pair(_))::swap(Two::new((1, 5))))
        )
    "},
    &[7, 5]
)]
fn an_instance_is_generic_over_its_head(#[case] code: &str, #[case] expected: &[i64]) {
    let expected: Vec<Value> = expected.iter().map(|v| Value::int(*v)).collect();
    check_scalar(code, make_tuple(&expected));
}

/// A trait with an associated type, and an instance fixing it to a head variable and one
/// fixing it to a base type.
const PAIRS: &str = indoc! {"
    type Two(T) = {T, T}
    type Named = {String, Int}
    trait Pair(C):
        Elem
        def left(c: C) => Elem
    instance forall (T) Pair(Two(T)):
        Elem = T
        def left(c):
            c.extract().0
    instance Pair(Named):
        Elem = String
        def left(c):
            c.extract().0
"};

/// An associated type an instance fixes is what a call's result type is, and what a
/// requirement naming it binds.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_result_is_the_associated_type(
    "summon(Pair(_))::left(Two::new((3, 4))) + 1",
    Value::int(4)
)]
#[case::a_closed_associated_type(
    "summon(Pair(_))::left(Named::new((\"a\", 1)))",
    Value::String("a".into())
)]
#[case::a_requirement_names_it(
    indoc! {"
        def first_of(C, c: C) => r::Elem requires r: Pair(C):
            summon(Pair(_))::left(c)
        first_of(Two::new((6, 0))) + 1
    "},
    Value::int(7)
)]
#[case::a_named_requirement_reads_it(
    indoc! {"
        def first_of(C, c: C) => p::Elem requires p: Pair(C):
            p::left(c)
        first_of(Two::new((6, 0))) + 1
    "},
    Value::int(7)
)]
#[case::inferred_through_it(
    indoc! {"
        def first_of(c):
            summon(Pair(_))::left(c)
        first_of(Two::new((6, 0))) + 1
    "},
    Value::int(7)
)]
#[case::a_summon("summon(Pair(_))::left(Two::new((3, 4))) + 1", Value::int(4))]
fn an_associated_type_is_the_instances(#[case] code: &str, #[case] expected: Value) {
    check_scalar(&format!("{PAIRS}\n{code}"), expected);
}

/// Instance heads a requirement's associated type is read through at a definition's use: a
/// head naming one variable twice, which binds it once, and a head nested in another.
const HEADS: &str = indoc! {"
    type Two(T) = {T, T}
    type Duo(A, B) = {A, B}
    trait Pair(C):
        Elem
        def left(c: C) => Elem
    instance forall (T) Pair(Duo(T, T)):
        Elem = T
        def left(c):
            c.extract().0
    instance forall (T) Pair(Two(Two(T))):
        Elem = Two(T)
        def left(c):
            c.extract().0
    instance Pair(Two(Int)):
        Elem = Int
        def left(c):
            c.extract().0
    def first_of(C, c: C) => r::Elem requires r: Pair(C):
        summon(Pair(_))::left(c)
"};

/// The associated type a use's operands select is the one the definition's result reads.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_variable_named_twice("first_of(Duo::new((6, 0))) + 1", 7)]
#[case::a_nested_head(
    "first_of(Two::new((Two::new((1, 2)), Two::new((3, 4))))).extract().1 + 10",
    12
)]
#[case::a_closed_head_beside_a_nested_one("first_of(Two::new((5, 6))) + 1", 6)]
fn an_associated_type_is_read_through_the_head_its_operands_match(
    #[case] call: &str,
    #[case] expected: i64,
) {
    check_scalar(&format!("{HEADS}\n{call}"), Value::int(expected));
}

/// A conditional instance answers only where what it requires holds, and its functions may
/// use that.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::through_the_condition(
    indoc! {"
        type Circle = Int
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                3 * s.extract() * s.extract()
        instance forall (T) Area(Two(T)) requires a: Area(T):
            def area(s):
                a::area(s.extract().0) + a::area(s.extract().1)
        summon(Area(_))::area(Two::new((Circle::new(1), Circle::new(2))))
    "},
    15
)]
#[case::at_a_smaller_type_of_its_own(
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
        c = Circle::new(1)
        t = Two::new((c, Circle::new(2)))
        (
            summon(Area(_))::area(Two::new((t, Two::new((t, t)).extract().0)))
            + summon(Area(_))::area(Two::new((Two::new((t, t)), Two::new((t, t)))))
        )
    "},
    18
)]
#[case::summoned_in_a_generic_def(
    indoc! {"
        type Circle = Int
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                3 * s.extract() * s.extract()
        instance forall (T) Area(Two(T)) requires a: Area(T):
            def area(s):
                a::area(s.extract().0) + a::area(s.extract().1)
        def big(s):
            summon(Area(_))::area(Two::new((s, s)))
        big(Circle::new(1))
    "},
    6
)]
#[case::summoned_under_a_def_s_requirement(
    indoc! {"
        type Circle = Int
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                3 * s.extract() * s.extract()
        instance forall (T) Area(Two(T)) requires a: Area(T):
            def area(s):
                a::area(s.extract().0) + a::area(s.extract().1)
        def big(S, s: S) => Int requires Area(Two(S)):
            summon(Area(_))::area(Two::new((s, s)))
        big(Circle::new(1))
    "},
    6
)]
fn a_conditional_instance_uses_its_condition(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A condition on a trait declared before the instance's may be as deep as the head, and one
/// may name a variable more often than the head does, so long as it sits no deeper
/// (`docs/chl-spec.md`, "Declaring an instance").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_earlier_trait_at_the_head_s_depth(
    indoc! {"
        type Two(T) = {T, T}
        trait Size(S):
            def size(s: S) => Int
        trait Area(S):
            def area(s: S) => Int
        instance Size(Two(Int)):
            def size(s):
                2
        instance forall (T) Area(Two(T)) requires Size(Two(T)):
            def area(s):
                10 * summon(Size(_))::size(s)
        summon(Area(_))::area(Two::new((1, 2)))
    "},
    20
)]
#[case::a_variable_named_twice(
    indoc! {"
        type Two(T) = {T, T}
        trait Same(S):
            def same(s: S) => Int
        instance forall (T) Same(Two(T)) requires Equatable(T, T):
            def same(s):
                1 if s.extract().0 == s.extract().1 else 0
        summon(Same(_))::same(Two::new((3, 3))) + summon(Same(_))::same(Two::new((3, 4)))
    "},
    1
)]
fn a_condition_keeps_to_its_head_s_depth(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A condition whose resolution need not end is refused at its instance: one deeper than the
/// head, and one on the instance's own trait or a trait declared after it that is not
/// shallower than the head.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::its_own_trait_at_its_own_types(
    indoc! {"
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance forall (T) Area(Two(T)) requires Area(Two(T)):
            def area(s):
                1
        1
    "},
    "`instance Area(Two(T))` requires `Area(Two(T))`, which is not shallower than the head; a \
     condition on `Area` itself is shallower than the instance's head"
)]
#[case::its_own_trait_deeper(
    indoc! {"
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance forall (T) Area(Two(T)) requires Area(Two(Two(T))):
            def area(s):
                1
        1
    "},
    "requires `Area(Two(Two(T)))`, which is deeper than the head"
)]
#[case::an_earlier_trait_deeper(
    indoc! {"
        type Two(T) = {T, T}
        trait Size(S):
            def size(s: S) => Int
        trait Area(S):
            def area(s: S) => Int
        instance forall (T) Area(Two(T)) requires Size(Two(Two(T))):
            def area(s):
                1
        1
    "},
    "requires `Size(Two(Two(T)))`, which is deeper than the head"
)]
#[case::a_later_trait_at_the_head_s_depth(
    indoc! {"
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        trait Size(S):
            def size(s: S) => Int
        instance forall (T) Area(Two(T)) requires Size(Two(T)):
            def area(s):
                1
        1
    "},
    "a condition on `Size`, which is not declared above `Area`, is shallower than the instance's \
     head"
)]
#[case::two_instances_requiring_each_other(
    indoc! {"
        trait P(A):
            def p(a: A) => Int
        trait Q(A):
            def q(a: A) => Int
        type Pair(X, Y) = {X, Y}
        type Wa(T) = T
        type Wb(T) = T
        instance forall (X, Y) P(Pair(Wa(X), Y)) requires Q(Pair(Y, Wa(X))):
            def p(a):
                1
        instance forall (U, V) Q(Pair(Wb(U), V)) requires P(Pair(V, Wb(U))):
            def q(a):
                1
        1
    "},
    "a condition on `Q`, which is not declared above `P`, is shallower than the instance's head"
)]
fn an_instance_s_conditions_end(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A trait function with its own type parameters opens them at each call, and one with its
/// own requirement is checked at each call's types.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::own_type_parameter(
    indoc! {"
        type Circle = Int
        trait Tagged(C):
            def tag(R, c: C, label: R) => {R, Int}
        instance Tagged(Circle):
            def tag(R, c, label: R) => {R, Int}:
                (label, c.extract())
        c = Circle::new(4)
        (summon(Tagged(_))::tag(c, 1).0 + summon(Tagged(_))::tag(c, \"x\").1)
    "},
    5
)]
#[case::own_type_parameter_left_out(
    indoc! {"
        type Circle = Int
        trait Tagged(C):
            def tag(R, c: C, label: R) => {R, Int}
        instance Tagged(Circle):
            def tag(c, label):
                (label, c.extract())
        p = summon(Tagged(_))::tag(Circle::new(4), True)
        p.1 if p.0 else 0
    "},
    4
)]
#[case::own_requirement(
    indoc! {"
        type Two(T) = {T, T}
        trait Summable(C):
            Elem
            def total(c: C) => r::Output requires r: Addable(Elem, Elem)
        instance forall (T) Summable(Two(T)):
            Elem = T
            def total(c):
                c.extract().0 + c.extract().1
        summon(Summable(_))::total(Two::new((20, 22)))
    "},
    42
)]
fn a_trait_function_has_its_own_parameters(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A trait over two types: each argument fixes the operand its parameter's type names.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::by_the_argument(
    indoc! {"
        type Meters = Int
        type Feet = Int
        trait AddTo(A, B):
            def add_to(a: A, other: B) => A
        instance AddTo(Meters, Meters):
            def add_to(a, other):
                Meters::new(a.extract() + other.extract())
        instance AddTo(Meters, Feet):
            def add_to(a, other):
                Meters::new(a.extract() + other.extract() // 3)
        m = summon(AddTo(_, _))::add_to(Meters::new(1), Meters::new(2))
        summon(AddTo(_, _))::add_to(m, Feet::new(9)).extract()
    "},
    6
)]
#[case::the_first_parameter_on_the_second_operand(
    indoc! {"
        type Vec = {Int, Int}
        trait Scales(V, F):
            def scale(v: V, f: F) => V
            def scale_vec(f: F, v: V) => V
        instance Scales(Vec, Int):
            def scale(v, f):
                Vec::new((v.extract().0 * f, v.extract().1 * f))
            def scale_vec(f, v):
                summon(Scales(_, _))::scale(v, f)
        v = summon(Scales(_, _))::scale_vec(3, Vec::new((1, 2)))
        v.extract().0 + v.extract().1
    "},
    9
)]
fn a_trait_over_two_types(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// What a declared trait or instance refuses, and where.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_instance_calling_itself_at_its_own_type(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                summon(Area(_))::area(s)
        summon(Area(_))::area(Circle::new(1))
    "},
    "`Area::area` calls itself; a function does not reach itself"
)]
#[case::a_generic_instance_calling_itself_at_its_own_type(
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
                summon(Area(_))::area(s)
        summon(Area(_))::area(Two::new((Circle::new(1), Circle::new(2))))
    "},
    "`Area::area` calls itself; a function does not reach itself"
)]
#[case::an_instance_calling_itself_at_growing_types(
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
                summon(Area(_))::area(Two::new((s, s)))
        summon(Area(_))::area(Two::new((Circle::new(1), Circle::new(2))))
    "},
    "this call of `Area::area` is at `T = Two(Circle)`, inside its function's specialization \
     at `T = Circle`, whose types the call's contain"
)]
// The specialization's types are read off the function's signature at the instance's
// associated types, so a signature naming one still binds the head's variable.
#[case::an_instance_with_an_associated_type_calling_itself_at_growing_types(
    indoc! {"
        type Circle = Int
        type Two(T) = {T, T}
        trait Unwrap(S):
            Inner
            def inner(s: S) => Inner
        instance Unwrap(Circle):
            Inner = Int
            def inner(s):
                s.extract()
        instance forall (T) Unwrap(Two(T)) requires Unwrap(T):
            Inner = Int
            def inner(s):
                summon(Unwrap(_))::inner(Two::new((s, s)))
        summon(Unwrap(_))::inner(Two::new((Circle::new(1), Circle::new(2))))
    "},
    "this call of `Unwrap::inner` is at `T = Two(Circle)`, inside its function's specialization \
     at `T = Circle`, whose types the call's contain"
)]
#[case::an_instance_below_its_use(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        x = summon(Area(_))::area(Circle::new(2))
        instance Area(Circle):
            def area(s):
                s.extract()
        x
    "},
    "is answered by `instance Area(Circle)`, which is declared below it"
)]
#[case::an_instance_below_a_generic_use(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        def twice(S, s: S) => Int requires Area(S):
            2 * summon(Area(_))::area(s)
        instance Area(Circle):
            def area(s):
                s.extract()
        twice(Circle::new(2))
    "},
    "or above the definition the call is in"
)]
#[case::no_instance(
    indoc! {"
        type Circle = Int
        type Square = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                s.extract()
        summon(Area(_))::area(Square::new(2))
    "},
    "No Area instance"
)]
#[case::a_trait_with_no_instance(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        summon(Area(_))::area(Circle::new(1))
    "},
    "no instance of `Area` accepts (_), so no use could satisfy this requirement"
)]
#[case::overlapping_instances(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                1
        instance Area(Circle):
            def area(s):
                2
        1
    "},
    "`instance Area(Circle)` overlaps another instance of `Area`"
)]
#[case::an_instance_of_a_structural_type(
    indoc! {"
        trait Area(S):
            def area(s: S) => Int
        instance forall (T) Area(List(T)):
            def area(s):
                1
        1
    "},
    "names a type that is not a type variable, a base type or a nominal type"
)]
#[case::a_builtin_trait_outside_std(
    indoc! {"
        @Builtin
        trait Sized(S)
        1
    "},
    "`@Builtin` marks a declaration whose behaviour the compiler supplies, and only `std` \
     declares one"
)]
#[case::a_builtin_instance_outside_std(
    indoc! {"
        type Circle = Int
        trait Sized(S)
        @Builtin
        instance Sized(Circle)
        1
    "},
    "`@Builtin` marks a declaration whose behaviour the compiler supplies, and only `std` \
     declares one"
)]
#[case::an_instance_of_another_modules_trait_for_a_base_type(
    indoc! {"
        instance Addable(Bool, Bool):
            Output = Bool
            def add(a, b):
                a or b
        1
    "},
    "`instance Addable(Bool, Bool)` names no type this module declares"
)]
#[case::a_missing_function(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
            def perimeter(s: S) => Int
        instance Area(Circle):
            def area(s):
                1
        1
    "},
    "`instance Area(Circle)` does not define `perimeter`, which `Area` declares"
)]
#[case::an_extra_function(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s):
                1
            def perimeter(s):
                2
        1
    "},
    "`Area` declares no function `perimeter`"
)]
#[case::a_mismatched_parameter(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def scaled(s: S, k: Int) => S
        instance Area(Circle):
            def scaled(s, k: String):
                s
        1
    "},
    "parameter `k` of `scaled` is annotated `String`, and `Area::scaled` declares it `Int`"
)]
#[case::a_mismatched_result(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(s) => String:
                \"a\"
        1
    "},
    "`area` returns `String`, and `Area::area` declares `Int`"
)]
#[case::a_missing_associated_type(
    indoc! {"
        type Two(T) = {T, T}
        trait Pair(C):
            Elem
            def left(c: C) => Elem
        instance forall (T) Pair(Two(T)):
            def left(c):
                c.extract().0
        1
    "},
    "does not define `Elem`"
)]
#[case::self_in_a_trait(
    indoc! {"
        trait Area(S):
            def area(self: S) => Int
        1
    "},
    "a trait's function is no method, so no parameter of `Area::area` is `self`"
)]
#[case::self_in_an_instance(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle):
            def area(self):
                1
        1
    "},
    "`Area::area` is no method, so no parameter of `area` is `self`"
)]
#[case::a_trait_with_no_function(
    indoc! {"
        type Bag = List(Int)
        trait Container(C):
            Elem
        instance Container(Bag):
            Elem = Int
            def first(x):
                1
        1
    "},
    "`Container` declares no function `first`"
)]
#[case::a_trait_named_like_a_type(
    indoc! {"
        type Area = Int
        trait Area(S):
            def area(s: S) => Int
        1
    "},
    "`Area` is a nominal type this module declares"
)]
#[case::an_unsatisfiable_requirement_of_a_trait(
    indoc! {"
        trait Area(S) requires Addable(Bool, Bool):
            def area(s: S) => Int
        1
    "},
    "no instance of `Addable` accepts (Bool, Bool)"
)]
#[case::an_unsatisfiable_requirement_of_a_signature(
    indoc! {"
        trait Area(S):
            def area(s: S) => Int requires Orderable(Bool, String)
        1
    "},
    "no instance of `Orderable` accepts (Bool, String)"
)]
#[case::an_unsatisfiable_condition_of_an_instance(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle) requires Addable(Bool, Bool):
            def area(s):
                3
        summon(Area(_))::area(Circle::new(1))
    "},
    "no instance of `Addable` accepts (Bool, Bool)"
)]
#[case::a_condition_no_instance_of_the_module_satisfies(
    indoc! {"
        type Circle = Int
        type Square = Int
        trait Area(S):
            def area(s: S) => Int
        instance Area(Circle) requires Area(Square):
            def area(s):
                3
        summon(Area(_))::area(Circle::new(1))
    "},
    "no instance of `Area` accepts (Square)"
)]
fn a_declared_trait_refuses(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// The declarations `docs/chl-spec.md`'s "Declaring a trait" and "Declaring an instance"
/// write, together.
#[test]
fn the_specs_trait_and_instances() {
    check_scalar(
        indoc! {"
            trait Area(S):
                def area(s: S) => Int
                def scaled(s: S, k: Int) => S

            trait Container(C):
                Elem
                def first(c: C, otherwise: Elem) => Elem
                def tag(R, c: C, label: R) => {R, Elem}

            trait Scales(V, F):
                def scale(v: V, f: F) => V
                def scale_vec(f: F, v: V) => V

            type Circle = Int
            type Two(T) = {T, T}

            instance Area(Circle):
                def area(s) => Int:
                    3 * s.extract() * s.extract()
                def scaled(s, k):
                    Circle::new(s.extract() * k)

            instance forall (T) Container(Two(T)):
                Elem = T
                def first(c, otherwise):
                    c.extract().0
                def tag(c, label):
                    (label, c.extract().0)

            instance forall (T) Area(Two(T)) requires a: Area(T):
                def area(s):
                    a::area(s.extract().0) + a::area(s.extract().1)
                def scaled(s, k):
                    Two::new((a::scaled(s.extract().0, k), a::scaled(s.extract().1, k)))

            two = Two::new((Circle::new(1), Circle::new(2)))
            (
                summon(Area(_))::area(two),
                summon(Area(_))::area(summon(Area(_))::scaled(two, 2)),
                summon(Container(_))::first(Two::new((4, 5)), 0),
                summon(Area(_))::area(summon(Container(_))::tag(two, \"t\").1)
            )
        "},
        make_tuple(&[Value::int(15), Value::int(60), Value::int(4), Value::int(3)]),
    );
}

/// A trait's function is read only from an instance of its trait, so a type's own method and
/// the functions of two traits may share a name.
#[test]
fn a_trait_function_shares_no_namespace() {
    check_scalar(
        indoc! {"
            type Circle = Int
            def Circle::area(self) => Int:
                1
            trait Area(S):
                def area(s: S) => Int
            trait Surface(S):
                def area(s: S) => Int
            instance Area(Circle):
                def area(s):
                    20
            instance Surface(Circle):
                def area(s):
                    300
            c = Circle::new(0)
            c.area() + summon(Area(_))::area(c) + summon(Surface(_))::area(c)
        "},
        Value::int(321),
    );
}

/// Instances over one nominal type at different arguments, which a call's argument types
/// tell apart.
const CODES: &str = indoc! {"
    type Two(T) = {T, T}
    type Duo(A, B) = {A, B}
    trait Describe(C):
        def code(c: C) => Int
    instance Describe(Two(Int)):
        def code(c):
            c.extract().0
    instance Describe(Two(String)):
        def code(c):
            100
    instance Describe(Two(Two(Int))):
        def code(c):
            summon(Describe(_))::code(c.extract().0) + 1000
    instance forall (B) Describe(Duo(Int, B)):
        def code(c):
            1
    instance forall (B) Describe(Duo(String, B)):
        def code(c):
            2
"};

/// A head's arguments may be types, and the instance a call runs is the one whose head its
/// argument types match.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::by_the_argument("summon(Describe(_))::code(Two::new((7, 8)))", 7)]
#[case::by_another_argument("summon(Describe(_))::code(Two::new((\"a\", \"b\")))", 100)]
#[case::nested(
    "summon(Describe(_))::code(Two::new((Two::new((1, 2)), Two::new((3, 4)))))",
    1001
)]
#[case::qualified("summon(Describe(_))::code(Two::new((\"a\", \"b\")))", 100)]
#[case::beside_a_variable(
    indoc! {"
        n = summon(Describe(_))::code(Duo::new((5, True)))
        n + summon(Describe(_))::code(Duo::new((\"s\", 0)))
    "},
    3
)]
#[case::through_a_binding(
    indoc! {"
        t = Two::new((4, 4))
        summon(Describe(_))::code(t)
    "},
    4
)]
#[case::a_generic_definition_at_each(
    indoc! {"
        def code_of(t):
            summon(Describe(_))::code(t)
        code_of(Two::new((9, 9))) + code_of(Two::new((\"x\", \"y\")))
    "},
    109
)]
#[case::a_requirement_on_an_application(
    indoc! {"
        def code_of(T, t: Two(T)) => Int requires Describe(Two(T)):
            summon(Describe(_))::code(t)
        code_of(Two::new((9, 9))) + code_of(Two::new((\"x\", \"y\")))
    "},
    109
)]
fn an_instance_is_picked_by_its_arguments(#[case] call: &str, #[case] expected: i64) {
    check_scalar(&format!("{CODES}\n{call}"), Value::int(expected));
}

/// What an instance at particular arguments associates is what the call's result is.
#[test]
fn an_associated_type_differs_by_argument() {
    check_scalar(
        indoc! {"
            type Two(T) = {T, T}
            trait Label(C):
                Out
                def label(c: C) => Out
            instance Label(Two(Int)):
                Out = String
                def label(c):
                    \"int\"
            instance Label(Two(String)):
                Out = Int
                def label(c):
                    7
            (
                summon(Label(_))::label(Two::new((1, 1))),
                summon(Label(_))::label(Two::new((\"a\", \"a\"))) + 1
            )
        "},
        make_tuple(&[Value::String("int".into()), Value::int(8)]),
    );
}

/// A variable a head names twice stands for one type.
#[test]
fn a_repeated_variable_is_one_type() {
    check_scalar(
        indoc! {"
            type Duo(A, B) = {A, B}
            trait Same(C):
                def same(c: C) => Bool
            instance forall (T) Same(Duo(T, T)) requires Equatable(T, T):
                def same(c):
                    c.extract().0 == c.extract().1
            1 if summon(Same(_))::same(Duo::new((3, 3))) else 0
        "},
        Value::int(1),
    );
}

/// What a head with arguments refuses.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::no_instance_at_the_argument(
    indoc! {"
        summon(Describe(_))::code(Two::new((True, False)))
    "},
    "No Describe instance"
)]
#[case::a_generic_definition_without_the_requirement(
    indoc! {"
        def code_of(T, t: Two(T)) => Int:
            summon(Describe(_))::code(t)
        1
    "},
    "No Describe instance"
)]
fn a_head_with_arguments_refuses(#[case] call: &str, #[case] needle: &str) {
    check_compile_error(&format!("{CODES}\n{call}"), needle);
}

/// Two instances whose heads some type matches both overlap.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_variable_and_a_type(
    indoc! {"
        type Two(T) = {T, T}
        trait Describe(C):
            def code(c: C) => Int
        instance forall (T) Describe(Two(T)):
            def code(c):
                1
        instance Describe(Two(Int)):
            def code(c):
                2
        1
    "}
)]
#[case::crossed_variables(
    indoc! {"
        type Duo(A, B) = {A, B}
        trait Describe(C):
            def code(c: C) => Int
        instance forall (B) Describe(Duo(Int, B)):
            def code(c):
                1
        instance forall (A) Describe(Duo(A, String)):
            def code(c):
                2
        1
    "}
)]
fn overlapping_heads_are_refused(#[case] code: &str) {
    check_compile_error(code, "overlaps another instance of `Describe`");
}

/// An instance's type variables are declared with `forall`; a capitalized name in a head that
/// is no type and is not declared is an error, as is a declared variable no operand names.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_undeclared_variable(
    indoc! {"
        type Two(T) = {T, T}
        trait Describe(C):
            def code(c: C) => Int
        instance Describe(Two(Strng)):
            def code(c):
                1
        1
    "},
    "`Strng` is no type; a type variable of an instance is declared before its head, \
     `instance forall (Strng) Describe(…)`"
)]
#[case::a_variable_no_operand_names(
    indoc! {"
        type Circle = Int
        trait Area(S):
            def area(s: S) => Int
        instance forall (T) Area(Circle):
            def area(s):
                1
        1
    "},
    "type variable `T` appears in no operand of `instance Area(Circle)`"
)]
#[case::forall_on_a_type_s_own_block(
    indoc! {"
        type Box(T) = T
        impl forall (T) Box(T):
            def get(self) => T:
                self.extract()
        1
    "},
    "`forall` declares the type variables of an `instance` of a trait"
)]
#[case::a_variable_named_after_a_type(
    indoc! {"
        type Circle = Int
        type Two(T) = {T, T}
        trait Area(S):
            def area(s: S) => Int
        instance forall (Circle) Area(Two(Circle)):
            def area(s):
                1
        1
    "},
    "`Circle` is a nominal type this module declares"
)]
fn an_instance_declares_its_variables(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A type variable may stand as a whole operand, so the instance takes any type there.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_variable_operand_first(
    "summon(Scales(_, _))::times(3, Vec2::new((1, 2))).extract().1",
    6
)]
#[case::the_variable_operand_by_name(
    "summon(Scales(_, _))::scale(Vec2::new((1, 2)), 4).extract().0",
    4
)]
fn a_variable_operand(#[case] call: &str, #[case] expected: i64) {
    check_scalar(
        &format!(
            "{}\n{call}",
            indoc! {"
                type Vec2 = {Int, Int}
                trait Scales(V, F):
                    def scale(v: V, f: F) => V
                    def times(f: F, v: V) => V
                instance forall (F) Scales(Vec2, F) requires r: Multipliable(Int, F), r::Output <: Int:
                    def scale(v, f):
                        Vec2::new((v.extract().0 * f, v.extract().1 * f))
                    def times(f, v):
                        summon(Scales(_, _))::scale(v, f)
            "}
        ),
        Value::int(expected),
    );
}

/// A trait's `requires` clause states what every instance requires: an instance is an error
/// where it does not hold. Each instance's functions read the instance the clause names, at
/// the instance's types.
const RANKED: &str = indoc! {"
    type M = Int
    type Two(T) = {T, T}
    trait Same(A, B):
        def same(a: A, other: B) => Bool
    trait Ranked(A, B) requires s: Same(A, B):
        def rank(a: A, other: B) => Int
"};

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_instance_reads_its_trait_s_requirement(
    indoc! {"
        instance Same(M, M):
            def same(a, other):
                a.extract() == other.extract()
        instance Ranked(M, M):
            def rank(a, other):
                1 if s::same(a, other) else 0
        summon(Ranked(_, _))::rank(M::new(2), M::new(2))
    "},
    1
)]
#[case::a_conditional_instance_holds_by_its_condition(
    indoc! {"
        instance Same(M, M):
            def same(a, other):
                a.extract() == other.extract()
        instance Ranked(M, M):
            def rank(a, other):
                1
        instance forall (T) Same(Two(T), Two(T)) requires e: Same(T, T):
            def same(a, other):
                e::same(a.extract().0, other.extract().0)
        instance forall (T) Ranked(Two(T), Two(T)) requires r: Ranked(T, T), Same(T, T):
            def rank(a, other):
                r::rank(a.extract().0, other.extract().0) + (1 if s::same(a, other) else 0)
        p = Two::new((M::new(1), M::new(2)))
        summon(Ranked(_, _))::rank(p, p)
    "},
    2
)]
fn a_trait_requires_traits(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{RANKED}\n{code}"), Value::int(expected));
}

/// A trait's requirement may name its associated types, and holds at the type each instance
/// chooses: `Boxed`'s `Same(Elem, Elem)` is `Same(M, M)` at an instance whose `Elem` is `M`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::holds_at_the_choice(
    indoc! {"
        instance Same(M, M):
            def same(a, other):
                a.extract() == other.extract()
    "},
    None
)]
#[case::refuses_without_it("", Some("`instance Boxed(Two(M))` needs `Same(M, M)`"))]
fn a_trait_requirement_reads_an_associated_type(#[case] same: &str, #[case] needle: Option<&str>) {
    let code = formatdoc! {"
        {RANKED}
        trait Boxed(C) requires s: Same(Elem, Elem):
            Elem
            def first(c: C) => Elem
        {same}
        instance Boxed(Two(M)):
            Elem = M
            def first(c):
                c.extract().0
        summon(Boxed(_))::first(Two::new((M::new(4), M::new(5)))).extract()
    "};
    match needle {
        None => check_scalar(&code, Value::int(4)),
        Some(needle) => check_compile_error(&code, needle),
    }
}

/// A requirement states nothing of what its trait requires of every instance: under
/// `requires r: Ranked(T, T)`, neither a summon of `Same(T, T)` nor `r::s` reaches `Same`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_summon_of_the_trait_s_requirement(
    "summon(Same(_, _))::same(x, y)",
    "No requirement states that `T` is Same"
)]
#[case::the_instance_s_requirement_by_its_name(
    "r::s::same(x, y)",
    "`r` is an instance of `Ranked`, which shows only the functions `Ranked` declares, so \
     `r::s` names nothing"
)]
fn a_requirement_is_not_transitive(#[case] body: &str, #[case] needle: &str) {
    check_compile_error(
        &formatdoc! {"
            {RANKED}
            instance Same(M, M):
                def same(a, other):
                    a.extract() == other.extract()
            instance Ranked(M, M):
                def rank(a, other):
                    1
            def check(T, x: T, y: T) => Bool requires r: Ranked(T, T):
                {body}
            1 if check(M::new(2), M::new(2)) else 0
        "},
        needle,
    );
}

/// Two traits a trait requires may declare functions of one name: each instance shows only
/// its own trait's. A definition's named requirement gives its function as a value.
#[test]
fn two_required_traits_share_a_function_name() {
    check_scalar(
        indoc! {"
            type M = Int
            trait Left(A):
                def name(a: A) => Int
            trait Right(A):
                def name(a: A) => Int
            trait Both(A) requires l: Left(A), r: Right(A):
                def sum(a: A) => Int
            instance Left(M):
                def name(a):
                    1
            instance Right(M):
                def name(a):
                    2
            instance Both(M):
                def sum(a):
                    10 * l::name(a) + r::name(a)
            def twice(A, a: A) => Int requires b: Both(A):
                f = b::sum
                b::sum(a) + f(a)
            twice(M::new(0))
        "},
        Value::int(24),
    );
}

#[test]
fn an_instance_without_its_trait_s_requirement_is_refused() {
    check_compile_error(
        &format!(
            "{RANKED}\n{}",
            indoc! {"
                instance Ranked(M, M):
                    def rank(a, other):
                        1
                1
            "}
        ),
        "`instance Ranked(M, M)` needs `Same(M, M)`, which `Ranked` requires of every instance",
    );
}

/// A function of an instance calls another of the block declared after it, at the instance's
/// own types, in a monomorphic and in a generic instance.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::monomorphic("summon(Area(_))::area(Circle::new(1))", 3)]
#[case::generic("summon(Area(_))::area(One::new(Circle::new(1)))", 3)]
fn a_function_calls_one_declared_after_it(#[case] call: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {"
            type Circle = Int
            type One(T) = T
            trait Area(S):
                def area(s: S) => Int
                def twice(s: S) => Int
            instance Area(Circle):
                def area(s):
                    summon(Area(_))::twice(s) + 1
                def twice(s):
                    2 * s.extract()
            instance forall (T) Area(One(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::twice(s) + 1
                def twice(s):
                    summon(Area(_))::twice(s.extract())
            {call}
        "},
        Value::int(expected),
    );
}

/// Two functions of an instance that call each other at its own types never end.
#[test]
fn functions_calling_each_other_at_the_instance_s_types() {
    check_compile_error(
        indoc! {"
            type Circle = Int
            trait Area(S):
                def area(s: S) => Int
                def twice(s: S) => Int
            instance Area(Circle):
                def area(s):
                    summon(Area(_))::twice(s) + 1
                def twice(s):
                    summon(Area(_))::area(s)
            summon(Area(_))::area(Circle::new(1))
        "},
        "a function does not reach itself",
    );
}

/// An instance's functions may call each other's at other types in either direction: only a
/// call this same instance answers orders them.
#[test]
fn functions_calling_each_other_at_other_types() {
    check_scalar(
        indoc! {"
            type Circle = Int
            type Two(T) = {T, T}
            trait Shape(S):
                def area(s: S) => Int
                def scaled(s: S, k: Int) => S
            instance Shape(Circle):
                def area(s):
                    s.extract()
                def scaled(s, k):
                    Circle::new(s.extract() * k)
            instance forall (T) Shape(Two(T)) requires h: Shape(T):
                def area(s):
                    h::area(h::scaled(s.extract().0, 2)) + h::area(s.extract().1)
                def scaled(s, k):
                    Two::new((h::scaled(s.extract().0, k + h::area(s.extract().1)), s.extract().1))
            summon(Shape(_))::area(Two::new((Circle::new(1), Circle::new(2))))
        "},
        Value::int(4),
    );
}

/// A function whose trait's operand stands only in its result: the call's expected type
/// picks the instance, a conditional one included.
#[test]
fn an_operand_determined_by_the_result() {
    check_scalar(
        indoc! {"
            type Two(T) = {T, T}
            type Circle = Int
            trait Make(T):
                def make(n: Int) => T
            instance Make(Circle):
                def make(n):
                    Circle::new(n)
            instance forall (T) Make(Two(T)) requires Make(T):
                def make(n):
                    Two::new((summon(Make(_))::make(n), summon(Make(_))::make(n + 1)))
            x: Two(Circle) = summon(Make(_))::make(1)
            x.extract().1.extract()
        "},
        Value::int(2),
    );
}

/// A chain through one instance's function whose types never contain an earlier call's runs
/// to its end, though one of them grows: here the first argument shrinks while the function's
/// own `R` doubles at each call.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::its_own_parameter_kept("label", 7)]
#[case::its_own_parameter_growing("(label, label)", 7)]
fn a_chain_whose_types_contain_no_earlier_call_s(#[case] label: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {"
            type Circle = Int
            type One(T) = T
            trait Tag(S):
                def tag(R, s: S, label: R) => Int
            instance Tag(Circle):
                def tag(s, label):
                    s.extract()
            instance forall (T) Tag(One(T)) requires Tag(T):
                def tag(s, label):
                    summon(Tag(_))::tag(s.extract(), {label}) + 1
            summon(Tag(_))::tag(One::new(One::new(Circle::new(5))), 1)
        "},
        Value::int(expected),
    );
}

/// A shrinking chain through one instance's function runs to its end.
#[test]
fn a_shrinking_chain_of_any_depth() {
    check_scalar(
        indoc! {"
            type Circle = Int
            type One(T) = T
            trait Area(S):
                def area(s: S) => Int
            instance Area(Circle):
                def area(s):
                    s.extract()
            instance forall (T) Area(One(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::area(s.extract()) + 1
            summon(Area(_))::area(One::new(One::new(One::new(One::new(Circle::new(1))))))
        "},
        Value::int(5),
    );
}

/// A gap the compiler refuses as its own: a refinement in an instance's associated type.
#[test]
fn a_refined_associated_type_is_an_internal_gap() {
    check_compile_error(
        indoc! {"
            type Bag = Int
            trait Container(C):
                Elem
                def first(c: C) => Elem
            instance Container(Bag):
                Elem = {Int where _ >= 0}
                def first(c):
                    3
            summon(Container(_))::first(Bag::new(1))
        "},
        "internal compiler error in lowering",
    );
}

/// A nominal type with an instance of every operator's trait: `+` and unary `-` call the
/// functions the instances define, and `==` and the orderings compare by value.
const MONEY: &str = indoc! {"
    type Money = Int
    instance Addable(Money, Money):
        Output = Money
        def add(x, other):
            Money::new(x.extract() + other.extract())
    instance Negatable(Money):
        Output = Money
        def neg(x):
            Money::new(0 - x.extract())
    instance Equatable(Money, Money)
    instance Orderable(Money, Money)
"};

fn with_money(code: &str) -> String {
    format!("{MONEY}\n{code}")
}

/// An arithmetic operator on a nominal type calls the function its instance defines, at
/// every use: in a loop's accumulation, in each use of a generic definition, and through a
/// conditional instance at the types of its arguments.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::addition("(Money::new(1) + Money::new(2)).extract()", 3)]
#[case::negation("(-Money::new(4)).extract()", -4)]
#[case::accumulation(
    indoc! {"
        total := Money::new(0)
        for x in [1, 2, 3]:
            total += Money::new(x)
        total.extract()
    "},
    6
)]
#[case::each_use_of_a_generic_definition(
    indoc! {"
        def twice(a):
            a + a
        twice(Money::new(3)).extract() + twice(4)
    "},
    14
)]
#[case::a_conditional_instance(
    indoc! {"
        type Two(T) = {T, T}
        instance forall (T) Addable(Two(T), Two(T)) requires r: Addable(T, T), r::Output <: T:
            Output = Two(T)
            def add(x, other):
                Two::new((x.extract().0 + other.extract().0, x.extract().1 + other.extract().1))
        s = Two::new((Money::new(1), Money::new(2))) + Two::new((Money::new(10), Money::new(20)))
        t = Two::new((1, 2)) + Two::new((3, 4))
        s.extract().1.extract() + t.extract().0
    "},
    26
)]
fn an_arithmetic_operator_calls_its_instance(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&with_money(code), Value::int(expected));
}

/// The operator's exponent refinement is also the instance's parameter contract.
#[test]
fn an_arithmetic_instance_over_two_types() {
    check_scalar(
        indoc! {"
            type M = Int
            instance Addable(M, Int):
                Output = M
                def add(x, other):
                    M::new(x.extract() + other)
            instance Exponentiable(M, Int):
                Output = M
                def pow(x, other):
                    M::new(x.extract() ** other)
            ((M::new(3) + 4) ** 2).extract()
        "},
        Value::int(49),
    );
}

/// What an instance of an operator's trait refuses: the compiler's traits belong to no
/// module, so an instance of one names a type the module declares and no whole-operand
/// variable, and `**`'s exponent is an `Int` at every instance.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::only_option(
    indoc! {"
        instance Addable(Option(Int), Option(Int)):
            Output = Option(Int)
            def add(x, other):
                x
        1
    "},
    "names no type this module declares"
)]
#[case::a_whole_operand_variable(
    indoc! {"
        type Money = Int
        instance forall (F) Multipliable(Money, F) requires r: Multipliable(Int, F), r::Output <: Int:
            Output = Money
            def mul(x, k):
                Money::new(x.extract() * k)
        1
    "},
    "has a type variable as a whole operand"
)]
#[case::an_exponent_not_int(
    indoc! {"
        type M = Int
        instance Exponentiable(M, M):
            Output = M
            def pow(x, e):
                x
        1
    "},
    "takes an exponent that is not `Int`"
)]
fn an_arithmetic_instance_refuses(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// An operator's trait function is read from an instance, a compiler instance as a module's:
/// `summon(Addable(_, _))::add(a, b)` is `a + b`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::summoned("summon(Addable(_, _))::add(1, 2)", 3)]
#[case::at_a_declared_instance(
    "summon(Addable(_, _))::add(Money::new(1), Money::new(2)).extract()",
    3
)]
#[case::concatenation(
    "sum([1 for c in [\"a\", \"ab\"] if c == summon(Addable(_, _))::add(\"a\", \"b\")])",
    1
)]
#[case::a_named_requirement(
    indoc! {"
        def plus(T, a: T, b: T) => T requires p: Addable(T, T), p::Output <: T:
            p::add(a, b)
        plus(Money::new(1), Money::new(2)).extract() + plus(1, 2)
    "},
    6
)]
fn an_operator_trait_function_by_name(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&with_money(code), Value::int(expected));
}

/// A comparison on a nominal type compares by value, wherever it stands: an operator, a
/// comprehension's guard, the keys of a `map` and a `groupby`, which `set` lowers through, a
/// join's condition, and `max` and `min`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::equal("Money::new(1) == Money::new(1)", true)]
#[case::not_equal("Money::new(1) != Money::new(2)", true)]
#[case::equal_after_addition("Money::new(1) + Money::new(2) == Money::new(3)", true)]
#[case::ordered(
    "Money::new(1) < Money::new(2) and Money::new(3) >= Money::new(3)",
    true
)]
#[case::a_tuple_holding_one("(Money::new(1), 5) < (Money::new(1), 7)", true)]
#[case::a_guard(
    "sum([1 for x in [Money::new(1), Money::new(2)] if x == Money::new(2)]) == 1",
    true
)]
#[case::groupby_keys(
    "sum([max(g) for g in groupby([1, 2, 3], \\x -> Money::new(x // 2))]) == 4",
    true
)]
#[case::a_join(
    indoc! {"
        xs = [Money::new(1), Money::new(2), Money::new(3)]
        ys = [Money::new(2), Money::new(3), Money::new(4)]
        sum([a.extract() for a in xs for b in ys if a == b]) == 5
    "},
    true
)]
#[case::a_lookup(
    indoc! {"
        m = map([(Money::new(1), 10), (Money::new(2), 20)])
        a: Option(Int) = m[Money::new(2)]
        match a:
            case Option::some(v):
                v == 20
            case Option::none:
                False
    "},
    true
)]
#[case::max("max([Money::new(1), Money::new(3)]) == Money::new(3)", true)]
#[case::min("min([Money::new(5), Money::new(3)]) == Money::new(3)", true)]
#[case::each_group_s_max(
    indoc! {"
        g = groupby([1, 2, 3, 4, 5], \\x -> x // 2)
        sum([Money::extract(max([Money::new(v) for v in grp])) for grp in g]) == 9
    "},
    true
)]
#[case::a_generic_definition_s_max(
    indoc! {"
        def biggest(T, xs: List(T)) => T requires Orderable(T, T):
            max(xs)
        biggest(box([Money::new(4), Money::new(8)])).extract() + biggest(box([1, 2])) == 10
    "},
    true
)]
fn a_nominal_type_compares_by_value(#[case] code: &str, #[case] expected: bool) {
    check_scalar(&with_money(code), Value::Bool(expected));
}

/// A nominal type's order is its declaration's: a constructor's parameters as written, and
/// a record the declaration writes by its fields as written, nested ones too. A conditional
/// instance compares its arguments' types by theirs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_written_record(
    indoc! {"
        type P = {age: Int, name: String}
        instance Equatable(P, P)
        instance Orderable(P, P)
        a = P::new((age=3, name=\"b\"))
        b = P::new((age=3, name=\"c\"))
        a < b and a != b and max([a, b]) == b
    "}
)]
#[case::a_nested_written_record(
    indoc! {"
        type P = {b: {y: Int, x: Int}, a: Int}
        instance Equatable(P, P)
        instance Orderable(P, P)
        p = P::new((b=(y=1, x=9), a=0))
        q = P::new((b=(y=1, x=2), a=5))
        max([p, q]).extract().b.x == 9
    "}
)]
#[case::constructor_parameters(
    indoc! {"
        type V:
            new(major: Int, minor: Int)
        instance Equatable(V, V)
        instance Orderable(V, V)
        V::new(1, 9) < V::new(2, 0) and V::new(1, 2) == V::new(1, 2)
    "}
)]
#[case::a_conditional_instance(
    indoc! {"
        type Money = Int
        instance Equatable(Money, Money)
        instance Orderable(Money, Money)
        type Two(T) = {T, T}
        instance forall (T) Equatable(Two(T), Two(T)) requires Equatable(T, T)
        instance forall (T) Orderable(Two(T), Two(T)) requires Orderable(T, T), Equatable(T, T)
        a = Two::new((Money::new(1), Money::new(9)))
        b = Two::new((Money::new(2), Money::new(0)))
        a < b and a != b and max([a, b]) == b
    "}
)]
#[case::option("Option::some(1) == Option::some(1) and Option::some(1) != Option::none")]
#[case::option_inside_a_type(
    indoc! {"
        type W = Option(Int)
        instance Equatable(W, W)
        W::new(Option::some(1)) == W::new(Option::some(1))
    "}
)]
#[case::min_of_a_written_record_with_a_string(
    indoc! {"
        type Person = {age: Int, name: String}
        instance Equatable(Person, Person)
        instance Orderable(Person, Person)
        min([Person::new((age=3, name=\"b\")), Person::new((age=3, name=\"a\"))]).extract().name == \"a\"
    "}
)]
fn a_nominal_type_orders_as_declared(#[case] code: &str) {
    check_scalar(code, Value::Bool(true));
}

/// A tuple orders lexicographically by position, and `max` and `min` read it so.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::ordered("(1, 2) < (1, 3) and (2, 0) > (1, 9)")]
#[case::max("max([(1, 2), (2, 0), (1, 9)]) == (2, 0)")]
#[case::min("min([(1, 2), (2, 0), (1, 9)]) == (1, 2)")]
#[case::min_with_a_string("min([(2, \"a\"), (1, \"b\"), (1, \"a\")]) == (1, \"a\")")]
#[case::max_with_a_string("max([(2, \"a\"), (1, \"b\"), (2, \"b\")]) == (2, \"b\")")]
#[case::min_of_strings("min([\"b\", \"a\", \"c\"]) == \"a\"")]
#[case::each_group_s_min_with_a_string(
    indoc! {"
        g = groupby([1, 2, 3, 4], \\x -> x // 2)
        sum([min([(v, \"a\") for v in grp]).0 for grp in g]) == 7
    "}
)]
#[case::each_group_s_max(
    indoc! {"
        g = groupby([1, 2, 3, 4], \\x -> x // 2)
        sum([max([(v, 0) for v in grp]).0 for grp in g]) == 8
    "}
)]
fn a_tuple_orders_lexicographically(#[case] code: &str) {
    check_scalar(code, Value::Bool(true));
}

/// A record's fields have no order, so a record does not order.
#[test]
fn a_record_does_not_order() {
    check_compile_error("(a=1, b=2) < (a=3, b=4)", "No Orderable instance");
}

/// `instance` declares an instance of a trait and `impl` a type's own block, so each is refused
/// on the other's head, and an instance, belonging to the whole program, takes no `pub`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::impl_naming_a_trait(
    indoc! {"
        trait Area(S):
            def area(s: S) => Int
        type Circle = Int
        impl Area(Circle):
            def area(s):
                1
        1
    "},
    "`impl Area` names a trait; an instance of a trait is written `instance Area(…)`"
)]
#[case::instance_naming_a_type(
    indoc! {"
        type Circle = Int
        instance Circle:
            def area(s):
                1
        1
    "},
    "`instance Circle` names no trait"
)]
#[case::a_public_instance(
    indoc! {"
        type Money = Int
        pub instance Equatable(Money, Money)
        1
    "},
    "`pub` is refused on an `instance`"
)]
fn a_block_s_keyword_matches_its_head(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// What an instance of `Equatable` or `Orderable` refuses, and a comparison no instance
/// answers.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::two_different_types(
    indoc! {"
        type M = Int
        instance Equatable(M, Int)
        1
    "},
    "relates two different types"
)]
#[case::a_function_argument(
    indoc! {"
        type F = Int => Int
        instance Equatable(F, F)
        1
    "},
    "`F::new`'s argument is `Int => Int`, which is not `Equatable`"
)]
#[case::several_constructors(
    indoc! {"
        type S:
            a(Int)
            b(Int)
        instance Orderable(S, S)
        1
    "},
    "`S` has 2 constructors, which have no order"
)]
#[case::a_record_through_an_alias(
    indoc! {"
        R = {a: Int, b: Int}
        type P = R
        instance Orderable(P, P)
        1
    "},
    "holds a record its declaration does not write"
)]
#[case::a_record_through_a_type_argument(
    indoc! {"
        type Two(T) = {T, T}
        instance forall (T) Equatable(Two(T), Two(T)) requires Equatable(T, T)
        instance forall (T) Orderable(Two(T), Two(T)) requires Orderable(T, T), Equatable(T, T)
        type P = Two({b: Int, a: Int})
        instance Equatable(P, P)
        instance Orderable(P, P)
        1
    "},
    "which is not `Orderable`"
)]
#[case::an_argument_without_the_requirement(
    indoc! {"
        type Two(T) = {T, T}
        instance forall (T) Orderable(Two(T), Two(T))
        1
    "},
    "`Two::new`'s argument is `{T, T}`, which is not `Orderable`"
)]
#[case::a_function_in_the_block(
    indoc! {"
        type M = Int
        instance Equatable(M, M):
            def eq(m, other):
                True
        1
    "},
    "`Equatable` declares no function `eq`"
)]
#[case::no_instance(
    indoc! {"
        type M = Int
        M::new(1) == M::new(1)
    "},
    "No Equatable instance"
)]
#[case::option_s_own(
    indoc! {"
        instance forall (T) Equatable(Option(T), Option(T)) requires Equatable(T, T)
        1
    "},
    "names no type this module declares"
)]
#[case::an_empty_type_block(
    indoc! {"
        type M = Int
        impl M
        1
    "},
    "defines no function"
)]
fn a_comparison_instance_refuses(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// `Orderable` requires `Equatable`: an instance needs one of `Equatable` above it. A
/// requirement of `Orderable` states nothing of `Equatable`, so a definition that uses `==`
/// requires both.
#[test]
fn orderable_requires_equatable() {
    check_compile_error(
        indoc! {"
            type M = Int
            instance Orderable(M, M)
            1
        "},
        "`instance Orderable(M, M)` needs `Equatable(M, M)`, which `Orderable` requires of every \
         instance",
    );
    let same_and_least = |requires: &str| {
        formatdoc! {"
            type M = Int
            instance Equatable(M, M)
            instance Orderable(M, M)
            def same_and_least(T, a: T, b: T) => Bool requires {requires}:
                a == b and a <= b
            same_and_least(M::new(2), M::new(2))
        "}
    };
    check_scalar(
        &same_and_least("Orderable(T, T), Equatable(T, T)"),
        Value::Bool(true),
    );
    check_compile_error(
        &same_and_least("Orderable(T, T)"),
        "No requirement states that `T` is Equatable",
    );
}

/// A nominal type a module makes `Iterable`, whose `Elements` is the list it wraps.
const BAG: &str = indoc! {"
    type Bag = List(Int)
    instance Iterable(Bag):
        Elements = List(Int)
        def elements(b):
            b.extract()
"};

/// A loop walks its source's `Elements`: an instance's `elements` for a nominal type, and the
/// collection itself for a structural one, which the instance in scope does not answer for
/// (`docs/chl-spec.md`, "Trait requirements").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_comprehension_over_the_type("sum([x + 1 for x in Bag::new(box([1, 2, 3]))])", 9)]
#[case::a_called_elements(
    "sum([x for x in summon(Iterable(_))::elements(Bag::new(box([1, 2])))])",
    3
)]
#[case::a_structural_collection_beside_the_instance("sum([x for x in [4, 5]])", 9)]
#[case::a_structural_elements_is_the_identity("sum(summon(Iterable(_))::elements([4, 5]))", 9)]
#[case::a_definition_over_either(
    indoc! {"
        def total(c):
            sum([x for x in c])
        total(Bag::new(box([1, 2, 3]))) + total([4, 5])
    "},
    15
)]
// A loop over a sum, the collection itself or the one an instance returns, types its chain
// by the sum's own binders.
#[case::a_feed_loop_over_a_box(
    indoc! {"
        out: Feed(_)
        for x in box([1, 2]):
            out << x
        sum(out)
    "},
    3
)]
#[case::a_feed_loop_over_a_type_whose_elements_is_a_box(
    indoc! {"
        out: Feed(_)
        for x in Bag::new(box([1, 2])):
            out << x
        sum(out)
    "},
    3
)]
#[case::a_generator_over_a_box(
    indoc! {"
        def g(b):
            for x in b:
                yield x * 2
        sum(g(box([1, 2])))
    "},
    6
)]
#[case::a_generator_over_the_type(
    indoc! {"
        def g(b):
            for x in b:
                yield x * 2
        sum(g(Bag::new(box([1, 2]))))
    "},
    6
)]
#[case::a_mutation_loop_over_a_type_whose_elements_is_a_plain_collection(
    indoc! {"
        type Row(D) = D |=> Int
        instance forall (D) Iterable(Row(D)):
            Elements = D |=> Int
            def elements(r):
                r.extract()
        total := 0
        for x in Row::new([1, 2, 3]):
            total += x
        total
    "},
    6
)]
#[case::a_mutation_loop_over_the_type_around_another(
    indoc! {"
        type Row(D) = D |=> Int
        instance forall (D) Iterable(Row(D)):
            Elements = D |=> Int
            def elements(r):
                r.extract()
        total := 0
        for x in Row::new([1, 2, 3]):
            for y in [10, 20, 30]:
                total += x * y
        total
    "},
    360
)]
fn a_loop_walks_its_sources_elements(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{BAG}\n{code}"), Value::int(expected));
}

/// A loop over a type no instance of `Iterable` accepts is refused at its source, as the call of
/// `Iterable::elements` the loop makes.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_scalar(indoc! {"
    total := 0
    for x in 3:
        total += x
    total
"})]
#[case::a_nominal_type_without_an_instance(indoc::indoc! {r#"
    type Box = Int
    sum([x for x in Box::new(3)])"#})]
fn a_loop_over_a_type_without_an_iterable_instance(#[case] code: &str) {
    check_compile_error(
        code,
        "No Iterable instance for Iterable::elements: operand 1 is",
    );
}

/// An instance's associated type is one type at every use, so a `_ |=> V` there is a plain
/// collection, and an `elements` returning a sum is refused against it, as against
/// `FullMap(_, V)`.
#[rstest]
#[case::a_data_function_type("_ |=> Int")]
#[case::a_full_map("FullMap(_, Int)")]
fn an_associated_data_function_type_admits_no_sum(#[case] elements: &str) {
    check_compile_error(
        &formatdoc! {"
            type Bag = Int
            instance Iterable(Bag):
                Elements = {elements}
                def elements(b):
                    n = b.extract()
                    box([n, n])
            total := 0
            for x in Bag::new(3):
                total += x
            total
        "},
        "but inferred as Box(Array(2, Int))",
    );
}

/// An instance's `Elements` is a structural collection: a nominal one would need its own
/// instance's `elements` after the loop's, and is refused at the instance.
#[test]
fn a_nominal_elements_is_refused_at_the_instance() {
    check_compile_error(
        indoc! {"
            type Bag = List(Int)
            instance Iterable(Bag):
                Elements = List(Int)
                def elements(b):
                    b.extract()
            type Wrap = Bag
            instance Iterable(Wrap):
                Elements = Bag
                def elements(w):
                    w.extract()
            sum([x for x in Wrap::new(Bag::new(box([1, 2])))])
        "},
        "`Elements = Bag` in `instance Iterable(Wrap)` is a nominal type",
    );
}

/// A requirement of `Iterable` reads its bounded `Elements` through the definition's type
/// parameters: a hole in it, or `Elements` left unnamed, is a parameter of the definition, so a
/// loop over the operand types inside the body (`docs/chl-spec.md`, "Trait requirements").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::named_by_its_values(
    indoc! {"
        def largest(C, T, c: C) => T requires r: Iterable(C), r::Elements <: _ |=> T, Orderable(T, T):
            max([x for x in c])
        largest(Bag::new(box([1, 2, 3]))) + largest([4, 5])
    "},
    8
)]
#[case::named_by_a_value_type(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        total(Bag::new(box([1, 2, 3]))) + total([4, 5])
    "},
    15
)]
#[case::named_by_a_collection_type(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: List(Int):
            sum([x for x in c])
        total(Bag::new(box([1, 2, 3])))
    "},
    6
)]
#[case::named_with_the_traits_bound(
    indoc! {"
        def count(C, c: C) => Int requires r: Iterable(C):
            sum([1 for x in c])
        count([4, 5]) + count(box([1, 2, 3]))
    "},
    5
)]
#[case::unnamed(
    indoc! {"
        def count(C, c: C) => Int requires Iterable(C):
            sum([1 for x in c])
        count([4, 5]) + count(box([1, 2, 3]))
    "},
    5
)]
#[case::returned_boxed(
    indoc! {"
        def doubled(C, T, c: C) => Collection(T) requires r: Iterable(C), r::Elements <: _ |=> T, s: Addable(T, T), s::Output <: T:
            box([x + x for x in c])
        sum([y for y in doubled([1, 2])])
    "},
    6
)]
#[case::a_hole_in_a_forall_annotation(
    indoc! {"
        total: forall (C) C => Int requires r: Iterable(C), r::Elements <: _ |=> Int = \\c -> sum([x for x in c])
        total(Bag::new(box([1, 2, 3]))) + total([4, 5])
    "},
    15
)]
// The operand reaches the loop through a second generic, so the sum meets two consumers whose
// kinds were related before either's arity was known.
#[case::passed_on_by_another_generic(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        def passed(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            total(c)
        passed(box([1, 2]))
    "},
    3
)]
// The operand is keyed by a source bound just ahead of the call, so the definition's clone
// stands inside that binding rather than at the definition.
#[case::a_comprehension_over_a_box(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        total([x + 1 for x in box([1, 2])])
    "},
    5
)]
#[case::a_comprehension_over_a_let_bound_box(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        b = box([1, 2])
        total([x + 1 for x in b])
    "},
    5
)]
#[case::a_comprehension_over_a_parameter(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        def h(xs: List(Int)) => Int:
            total([x + 1 for x in xs])
        h(box([1, 2]))
    "},
    5
)]
#[case::a_product_of_boxes_passed_on(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        def passed(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            total(c)
        passed([x + y for x in box([1, 2]) for y in box([3, 4, 5])])
    "},
    33
)]
#[case::a_boxed_product_of_boxes_passed_on(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x for x in c])
        def passed(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            total(c)
        passed(box([x + y for x in box([1, 2]) for y in box([3, 4, 5])]))
    "},
    33
)]
#[case::read_twice(
    indoc! {"
        def pairs(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            sum([x * y for x in c for y in c])
        pairs(box([1, 2, 3]))
    "},
    36
)]
// A closure in the definition reads the operand, so the closure's scheme is instantiated inside
// the definition, over the bound on `Elements` the definition owns.
#[case::read_in_a_lambda(
    indoc! {r"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            (\y -> sum([x for x in c]) + y)(1)
        total(Bag::new(box([1, 2]))) + total(Bag::new(box([5])))
    "},
    10
)]
#[case::read_in_a_let_bound_lambda(
    indoc! {r"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            h = \y -> sum([x for x in c]) + y
            h(1)
        total(Bag::new(box([1, 2])))
    "},
    4
)]
#[case::read_in_a_nested_definition(
    indoc! {"
        def total(C, c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            def plus(y: Int) => Int:
                sum([x for x in c]) + y
            plus(1)
        total(Bag::new(box([1, 2])))
    "},
    4
)]
fn a_requirement_reads_iterables_elements(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{BAG}\n{code}"), Value::int(expected));
}

/// A trait whose associated type is bounded, and an instance of it.
const MEASURED: &str = indoc! {"
    trait Measured(T):
        Size <: Int
        def size(t: T) => Size
    type Box2 = Int
    instance Measured(Box2):
        Size = Int
        def size(t):
            t.extract()
"};

/// A trait's associated type may be bounded, and a requirement leaving it unnamed gets a
/// parameter with the bound (`docs/chl-spec.md`, "Declaring a trait").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::through_the_instance("summon(Measured(_))::size(Box2::new(4)) + 1", 5)]
#[case::through_an_unnamed_bounded_type(
    indoc! {"
        def grown(T, t: T) => Int requires Measured(T):
            summon(Measured(_))::size(t) + 1
        grown(Box2::new(4))
    "},
    5
)]
#[case::through_a_named_requirement(
    indoc! {"
        def grown(T, t: T) => Int requires m: Measured(T):
            m::size(t) + 1
        grown(Box2::new(4))
    "},
    5
)]
fn a_bounded_associated_type_is_its_bound_where_unnamed(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{MEASURED}\n{code}"), Value::int(expected));
}

/// What a bounded associated type refuses, and where.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_instance_of_another_form(
    indoc! {"
        type Bad = Int
        instance Iterable(Bad):
            Elements = Int
            def elements(b):
                b.extract()
        1
    "},
    "`Elements` is declared `Elements <: _ |=> _` in `trait Iterable`, and `Int` is not below"
)]
#[case::an_instance_of_another_base(
    indoc! {"
        trait Measured(T):
            Size <: Int
            def size(t: T) => Size
        type Box2 = Int
        instance Measured(Box2):
            Size = String
            def size(t):
                \"a\"
        1
    "},
    "`Size` is declared `Size <: Int` in `trait Measured`, and `String` is not below `Int`"
)]
// An instance's choice states no refinement, so it is below no refined bound.
#[case::an_unrefined_instance_of_a_refined_bound(
    indoc! {"
        trait Measured(T):
            Size <: {Int where _ > 0}
            def size(t: T) => Size
        type Box2 = Int
        instance Measured(Box2):
            Size = Int
            def size(t):
                t.extract()
        1
    "},
    "`Size` is declared `Size <: {Int where _ > 0}` in `trait Measured`, and `Int` is not below"
)]
#[case::a_bound_in_a_trait_signature(
    indoc! {"
        trait Summed(C):
            def total(c: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int
        1
    "},
    "a trait function's type parameters take no bound yet"
)]
#[case::a_loop_needing_more_than_stated(
    indoc! {"
        def largest(C, T, c: C) => T requires r: Iterable(C), r::Elements <: _ |=> T:
            max([x for x in c])
        largest([1])
    "},
    "No requirement states that `T` is Orderable"
)]
#[case::a_bound_naming_an_operand(
    indoc! {"
        trait Conv(T):
            Out <: T
            def conv(t: T) => Out
        type W = Int
        instance Conv(W):
            Out = String
            def conv(w):
                \"x\"
        1
    "},
    "`Out` is declared `Out <: T` in `trait Conv`, which is `Out <: W` in `instance Conv(W)`, and \
     `String` is not below `W`"
)]
#[case::a_bound_naming_a_sibling(
    indoc! {"
        trait Two(T):
            A
            B <: A
            def b(t: T) => B
        type Box2 = Int
        instance Two(Box2):
            A = Int
            B = String
            def b(t):
                \"x\"
        summon(Two(_))::b(Box2::new(1))
    "},
    "`B` is declared `B <: A` in `trait Two`, which is `B <: Int` in `instance Two(Box2)`, and \
     `String` is not below `Int`"
)]
// The missing choice is reported, not the bound that names it by the trait's own parameter.
#[case::a_bound_naming_a_sibling_the_instance_leaves_out(
    indoc! {"
        trait Two(T):
            A <: List(B)
            B
            def a(t: T) => A
        type Box2 = Int
        instance Two(Box2):
            A = List(Int)
            def a(t):
                [t.extract()]
        1
    "},
    "`instance Two(Box2)` does not define `B`"
)]
// A data function's domain is invariant.
#[case::a_data_domain_wider_than_its_bound(
    indoc! {"
        trait Keyed(T):
            Rows <: {Int where _ > 0} |=> Int
            def rows(t: T) => Rows
        type Box2 = Int
        instance Keyed(Box2):
            Rows = Int |=> Int
            def rows(t):
                [t.extract()]
        1
    "},
    "and `Int |=> Int` is not below `{Int where _ > 0} |=> Int`"
)]
#[case::a_bound_naming_its_own_type(
    indoc! {"
        trait Sized(T):
            Size <: List(Size)
            def size(t: T) => Size
        1
    "},
    "the bound on `Size` names `Size` itself"
)]
fn a_bounded_associated_type_refuses(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A compute function's domain is contravariant, so a choice accepting more than its bound's
/// domain is below the bound.
#[test]
fn a_compute_choice_may_accept_more_than_its_bound() {
    check_scalar(
        indoc! {"
            trait Applied(T):
                F <: {Int where _ > 0} => Int
                def f(t: T) => F
            type Box2 = Int
            instance Applied(Box2):
                F = Int => Int
                def f(t):
                    \\x -> x + t.extract()
            g = summon(Applied(_))::f(Box2::new(1))
            g(2)
        "},
        Value::int(3),
    );
}

/// A named requirement's member is bounded at the requirement's operands and its other
/// members: `c::Out <: U` under `c: Conv(U)`, and `m::B <: m::A` under `m: Two(T)`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_bound_naming_an_operand(
    indoc! {"
        trait Conv(T):
            Out <: T
            def conv(t: T) => Out
        type W = Int
        instance Conv(W):
            Out = W
            def conv(w):
                w
        def same(U, u: U) => U requires c: Conv(U):
            c::conv(u)
        same(W::new(3)).extract()
    "},
    3
)]
#[case::a_bound_naming_a_sibling(
    indoc! {"
        trait Two(T):
            A
            B <: A
            def b(t: T) => B
        type Box2 = Int
        instance Two(Box2):
            A = Int
            B = Int
            def b(t):
                t.extract()
        def g(T, t: T) => m::A requires m: Two(T):
            m::b(t)
        g(Box2::new(1))
    "},
    1
)]
fn a_named_requirement_bounds_its_member_at_the_requirement(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// An unnamed requirement gives a member parameter to an unbounded associated type a sibling's
/// bound names, so the bound reads the definition's parameter, not the trait's.
#[test]
fn an_unnamed_requirement_reads_a_sibling_its_bound_names() {
    check_scalar(
        indoc! {"
            trait Two(T):
                A
                B <: A
                def b(t: T) => B
            type Box2 = Int
            instance Two(Box2):
                A = Int
                B = Int
                def b(t):
                    t.extract()
            def g(T, t: T) => Int requires Two(T):
                1
            g(Box2::new(1))
        "},
        Value::int(1),
    );
}

/// A parameter standing for a hole in an associated type's bound is spelled by the member it
/// bounds, so a diagnostic about it names where it comes from.
#[test]
fn a_hole_in_a_bound_is_spelled_by_its_member() {
    check_compile_error(
        indoc! {"
            def first(C, c: C) => String requires Iterable(C):
                sum([x for x in c])
            1
        "},
        "of _::Elements",
    );
}

/// A trait's signature states a borrowed parameter as a `def` does, `Mut(V)` or
/// `Feed(V)`: the caller lends its place as the argument, and an instance's function
/// writes it, called directly, through a requirement, or through a requirement that lends
/// the module's own variable (`docs/chl-spec.md`, "Declaring a trait").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_direct_call(
    indoc! {"
        stock: Cell(Int) := 10
        type Box = Int
        trait Take(T):
            def take(t: T, s: Mut(Int), n: Int) => Int
        instance Take(Box):
            def take(t, s, n):
                s := s - n
                n
        with begin():
            summon(Take(Box))::take(Box::new(1), &stock, 3)
        await_final(stock)
    "},
    7
)]
#[case::through_a_requirement(
    indoc! {"
        stock: Cell(Int) := 10
        type Box = Int
        trait Take(T):
            def take(t: T, s: Mut(Int), n: Int) => Int
        instance Take(Box):
            def take(t, s, n):
                s := s - n
                n
        def generic(T, a: T, st: Mut(Int), n: Int) requires t: Take(T):
            t::take(a, &st, n)
        with begin():
            generic(Box::new(1), &stock, 3)
        await_final(stock)
    "},
    7
)]
#[case::a_requirement_passing_the_module_s_variable(
    indoc! {"
        stock: Cell(Int) := 10
        type Box = Int
        trait Take(T):
            def take(t: T, s: Mut(Int), n: Int) => Int
        instance Take(Box):
            def take(t, s, n):
                s := s - n
                n
        def generic(T, a: T, n: Int) requires t: Take(T):
            t::take(a, &stock, n)
        with begin():
            generic(Box::new(1), 3)
        await_final(stock)
    "},
    7
)]
#[case::a_feed(
    indoc! {"
        type Box = Int
        trait Put(T):
            def put(t: T, o: Feed(Int), n: Int) => Int
        instance Put(Box):
            def put(t, o, n):
                o << n
                n
        out: Feed(Int)
        summon(Put(Box))::put(Box::new(1), &out, 3)
        sum(out)
    "},
    3
)]
#[case::a_single_transactional_parameter(
    indoc! {"
        type Amount = Int
        stock: Cell(Amount) := Amount::new(10)
        trait Bump(T):
            def bump(s: Mut(T)) => Int
        instance Bump(Amount):
            def bump(s):
                s := Amount::new(s.extract() + 1)
                0
        with begin():
            summon(Bump(Amount))::bump(&stock)
        await_final(stock).extract()
    "},
    11
)]
#[case::an_instance_restating_the_parameter(
    indoc! {"
        stock: Cell(Int) := 10
        type Box = Int
        trait Take(T):
            def take(t: T, s: Mut(Int), n: Int) => Int
        instance Take(Box):
            def take(t, s: Mut(Int), n):
                s := s - n
                n
        with begin():
            summon(Take(Box))::take(Box::new(1), &stock, 3)
        await_final(stock)
    "},
    7
)]
#[case::an_induction_variable(
    indoc! {"
        type Box = Int
        trait Add(T):
            def add(t: T, c: Mut(Int), n: Int) => Int
        instance Add(Box):
            def add(t, c, n):
                c += n
                n
        t := 0
        x = summon(Add(Box))::add(Box::new(0), &t, 4)
        for y in [1, 2]:
            summon(Add(Box))::add(Box::new(0), &t, y)
        t + x
    "},
    11
)]
fn a_trait_function_takes_a_history_parameter(#[case] code: &str, #[case] expected: i64) {
    super::helpers::check_program_scalar(&super::modules::program(code, &[]), Value::int(expected));
}

/// `Mut` and `Feed` state a parameter, not a type: nested in another type or as a result they
/// are refused, in a trait's signature as anywhere.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::nested_in_a_parameter(
    indoc! {"
        trait Take(T):
            def take(t: T, xs: List(Mut(Int))) => Int
        1
    "}
)]
#[case::as_the_result(
    indoc! {"
        trait Take(T):
            def take(t: T) => Mut(Int)
        1
    "}
)]
fn a_trait_signature_refuses_history_types_beyond_parameters(#[case] code: &str) {
    check_compile_error(
        code,
        "a `Mut(…)` type is written only as the whole type of a declaration or a parameter",
    );
}

/// An instance restating a borrowed parameter states the signature's history type, so
/// one of another kind is refused.
#[test]
fn an_instance_restating_a_parameter_states_its_history() {
    check_compile_error(
        indoc! {"
            type Box = Int
            trait Take(T):
                def take(t: T, s: Mut(Int), n: Int) => Int
            instance Take(Box):
                def take(t, s: Mut(String), n):
                    n
            1
        "},
        "parameter `s` of `take` is annotated",
    );
}

#[test]
fn an_instance_meets_its_refined_trait_result() {
    check_scalar(
        indoc! {"
            type Bag = Int
            trait Container(C):
                def first(c: C) => {Int where _ >= 0}
            instance Container(Bag):
                def first(c):
                    3
            summon(Container(_))::first(Bag::new(1))
        "},
        Value::int(3),
    );
}

#[test]
fn refined_trait_inputs_are_instantiated_for_each_type_and_call() {
    check_scalar(
        indoc! {r#"
            trait Same(T):
                def same(value: {T where _ == _}) => T
            instance Same(Int):
                def same(value):
                    value
            instance Same(Bool):
                def same(value):
                    value
            first = summon(Same(Int))::same(3)
            flag = summon(Same(Bool))::same(True)
            first + summon(Same(Int))::same(4) + (1 if flag else 0)
        "#},
        Value::int(8),
    );
}

#[test]
fn a_trait_call_must_meet_its_refined_input() {
    check_compile_error(
        indoc! {r#"
            trait Positive(T):
                def value(t: T, n: {Int where _ >= 0}) => Int
            instance Positive(Bool):
                def value(t, n):
                    n
            summon(Positive(Bool))::value(True, -1)
        "#},
        "Type mismatch for Positive::value: expected {Int where _ >= 0}",
    );
}

#[test]
fn an_instance_must_meet_its_refined_trait_result() {
    check_compile_error(
        indoc! {r#"
            type Bag = Int
            trait Container(C):
                def first(c: C) => {Int where _ >= 0}
            instance Container(Bag):
                def first(c):
                    -1
            summon(Container(_))::first(Bag::new(1))
        "#},
        "Annotation mismatch: annotated as {Int where _ >= 0}",
    );
}

#[rstest]
#[case::array("sum(summon(Indexable(_))::values([1, 2, 3]))", 6)]
#[case::sum("sum(summon(Indexable(_))::values(box([4, 5])))", 9)]
#[case::map("sum(summon(Indexable(_))::values(map([1: 10, 2: 20])))", 30)]
#[case::set("sum([1 for x in summon(Indexable(_))::values(set([1, 2]))])", 2)]
#[case::comprehension("sum(summon(Indexable(_))::values([i + 1 for i in [1, 2, 3]]))", 9)]
#[case::generic(indoc! {r#"
    def total(c):
        sum(summon(Indexable(_))::values(c))
    total([1, 2, 3])
"#}, 6)]
#[case::written_requirement(indoc! {r#"
    def total(C, c: C) => Int requires r: Indexable(C), r::Values <: _ |=> Int:
        sum(summon(Indexable(C))::values(c))
    total([1, 2, 3])
"#}, 6)]
#[case::nominal(indoc! {r#"
    type Wrapped = List(Int)
    instance Indexable(Wrapped):
        Values = List(Int)
        def values(c):
            c.extract()
    sum(summon(Indexable(_))::values(Wrapped::new(box([4, 5]))))
"#}, 9)]
#[case::generic_at_both_routes(indoc! {r#"
    type Wrapped = List(Int)
    instance Indexable(Wrapped):
        Values = List(Int)
        def values(c):
            c.extract()
    def total(c):
        sum(summon(Indexable(_))::values(c))
    total([1, 2, 3]) + total(Wrapped::new(box([4, 5])))
"#}, 15)]
#[case::feed(indoc! {r#"
    out: Feed(Int)
    out << 1
    out << 2
    sum(summon(Indexable(_))::values(out))
"#}, 3)]
fn structural_indexable_values(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// `std`'s `values(c)` is the key-to-value function of `c`, and `keys(c)` the collection of its
/// keys, each at itself.
#[rstest]
#[case::list_values("sum(values([1, 2, 3]))", 6)]
#[case::map_values("sum(values(map([1: 10, 2: 20])))", 30)]
#[case::list_keys("sum([1 for k in keys([10, 20, 30])])", 3)]
#[case::box_keys("sum([1 for k in keys(box([4, 5, 6]))])", 3)]
#[case::map_keys("sum(keys(map([1: 10, 2: 20])))", 3)]
#[case::set_keys("sum(keys(set([3, 4])))", 7)]
#[case::generic(indoc! {r#"
    def total(C, c: C) => Int requires r: Indexable(C), r::Values <: _ |=> Int:
        sum(values(c))
    total(map([1: 10, 2: 20])) + total([1, 2])
"#}, 33)]
#[case::keys_in_a_definition(indoc! {r#"
    def count(xs: List(Int)):
        sum([1 for k in keys(xs)])
    count(box([4, 5, 6]))
"#}, 3)]
// A key `keys(m)` yields is a key of `m`, so the lookup at it is present.
#[case::lookup_at_a_key(indoc! {r#"
    m = map([1: 10, 2: 20])
    total := 0
    for k in keys(m):
        total += m[k]!
    total
"#}, 30)]
fn std_keys_and_values(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// Whether `std`'s `keys` and `values` reach an instance the root module declares depends on which
/// instances of an importing module a use may pass, which is not decided (`docs/chl-spec.md`,
/// "Traits and instances across modules [Decided]"), so the call is refused.
#[rstest]
#[case::keys("sum([1 for k in keys(Wrapped::new(box([4, 5])))])")]
#[case::values("sum(values(Wrapped::new(box([4, 5]))))")]
fn std_keys_and_values_of_a_nominal_type_are_open(#[case] call: &str) {
    let declarations = indoc! {"
        type Wrapped = List(Int)
        instance Indexable(Wrapped):
            Values = List(Int)
            def values(c):
                c.extract()
    "};
    check_compile_error(
        &format!("{declarations}{call}"),
        "which instances of a module importing it a use may pass is not decided yet",
    );
}

/// Inside a definition over a map, the key's type names `m` and the lookup's domain names
/// `values(m)`. The lookup is checked at the key: both project the parameter's sum.
#[test]
fn std_keys_lookup_in_a_definition() {
    check_scalar(
        indoc! {r#"
            def total(m: Map(Int, Int)):
                sum([m[k]! for k in keys(m)])
            total(box(map([1: 10, 2: 20])))
        "#},
        Value::int(30),
    );
}

#[test]
fn std_keys_lookup_in_a_definition_still_requires_a_boxed_argument() {
    check_compile_error(
        indoc! {r#"
            def total(m: Map(Int, Int)):
                sum([m[k]! for k in keys(m)])
            total(map([1: 10, 2: 20]))
        "#},
        "a plain collection reached a sum",
    );
}

// Gaps in proving a lookup at a key `keys(c)` yields. Each program below answers the value it
// states; each fails as its `expected` text says.

/// A list literal's keys and a lookup in it meet at two key domains, the list's and `UInt`.
#[test]
#[should_panic(expected = "Collection domains have no common answer")]
fn std_keys_lookup_gap_over_a_list() {
    check_scalar(
        indoc! {r#"
            xs = [5, 6, 7]
            sum([xs[k]! for k in keys(xs)])
        "#},
        Value::int(18),
    );
}

/// The witness a box's keys carry leaves the A-normalization temporary that names the box.
#[test]
#[should_panic(expected = "the bound left its binder's scope without a mediating discharge")]
fn std_keys_lookup_gap_over_a_box() {
    check_scalar(
        indoc! {r#"
            xs = box([5, 6, 7])
            sum([xs[k]! for k in keys(xs)])
        "#},
        Value::int(18),
    );
}

#[rstest]
#[case::summoned(indoc! {r#"
    f = \x -> x + 1
    summon(Indexable(_))::values(f)
"#}, "No Indexable instance")]
#[case::required(indoc! {r#"
    def f(x: Int) => Int requires Indexable(Int => Int):
        x
    f(1)
"#}, "no instance of `Indexable` accepts (Int => Int)")]
fn indexable_is_not_a_compute_function(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A diagnostic prints a `values` call the program wrote, which a nominal argument would need.
#[test]
fn a_diagnostic_prints_a_written_values_call() {
    check_compile_error(
        indoc! {r#"
            def pick(c):
                ys = [x for x in summon(Indexable(_))::values(c) if x > 4]
                ys[9]!
            pick([4, 5, 6])
        "#},
        "expected {{Int where _ == 9} where values(c)[_]! > 4}",
    );
}

#[test]
fn structural_iterable_is_summonable_without_any_rows() {
    check_scalar("sum(summon(Iterable(_))::elements([1, 2]))", Value::int(3));
}

#[rstest]
#[case::mutable(indoc! {r#"
    xs := [1, 2, 3]
    out = test_sink()
    out << summon(Indexable(_))::values(xs)[1]!
"#}, "[(): 2]")]
#[case::nested(indoc! {r#"
    xs = [[1, 2], [3, 4]]
    row = summon(Indexable(_))::values(xs)[1]!
    out = test_sink()
    out << summon(Indexable(_))::values(row)[0]!
"#}, "[(): 3]")]
#[case::row(indoc! {r#"
    xs = [[1, 2], [3, 4]]
    row = summon(Indexable(_))::values(xs)[1]!
    out = test_sink()
    out << sum(row)
"#}, "[(): 7]")]
#[case::lambda(indoc! {r#"
    xs = [1, 2, 3]
    f = \i -> summon(Indexable(_))::values(xs)[i]!
    out = test_sink()
    out << f(1)
"#}, "[(): 2]")]
#[case::later_scalar_write(indoc! {r#"
    xs := [1]
    old = summon(Indexable(_))::values(xs)[0]!
    xs := [2]
    out = test_sink()
    out << old + summon(Indexable(_))::values(xs)[0]!
"#}, "[(): 3]")]
#[case::later_record_write(indoc! {r#"
    xs := [(a=1, b=2), (a=2, b=3)]
    old = summon(Indexable(_))::values(xs)[0]!.a
    xs := [(a=3), (a=4)]
    out = test_sink()
    out << old + summon(Indexable(_))::values(xs)[0]!.a
"#}, "[(): 4]")]
fn indexable_values_wait_for_the_collection(#[case] code: &str, #[case] expected: &str) {
    super::helpers::check_sink(code, expected);
}

/// `==` on two parameters compares every field of the records a call passes, including a
/// field the function never reads (`src/ccl/design/type-inference.md`, "An operand nothing
/// reaches is judged by its resolution").
#[rstest]
#[case::equal("(version=3, owner=1)", 3)]
#[case::differing_in_a_field_the_function_does_not_read("(version=3, owner=2)", 0)]
fn equality_on_parameters_compares_whole_records(#[case] b: &str, #[case] expected: i64) {
    let program = formatdoc! {"
        def version_if_equal(a, b):
            a.version if a == b else 0
        version_if_equal((version=3, owner=1), {b})
    "};
    check_scalar(&program, Value::int(expected));
}

/// The comparison reads the whole record wherever the function stands and however it is called.
#[rstest]
#[case::a_record_nested_in_a_record(indoc! {"
    def same(d, s):
        x = d.inner.port + s.inner.port
        x if d == s else 0
    same((inner=defaults, k=1), (inner=other, k=1))
"})]
#[case::the_function_passed_as_a_value(indoc! {"
    def same(d, s):
        x = d.port + s.port
        x if d == s else 0
    def apply(f, a, b):
        f(a, b)
    apply(same, defaults, other)
"})]
#[case::a_nested_definition(indoc! {"
    def outer(a, b):
        def inner(d, s):
            d.port if d == s else 0
        inner(a, b)
    outer(defaults, other)
"})]
#[case::an_applied_lambda(r"(\d, s -> (d.port if d == s else 0))(defaults, other)")]
fn equality_on_parameters_differing_in_an_unread_field(#[case] body: &str) {
    let records = indoc! {"
        defaults = (port=80, host=7)
        other = (port=80, host=9)
    "};
    check_scalar(&format!("{records}{body}"), Value::int(0));
}

#[rstest]
#[case::ordering("1 if d < s else 0", "No Orderable instance for this call")]
#[case::adding("d + s", "No Addable instance for this call")]
fn a_record_argument_is_refused_at_the_call(#[case] body: &str, #[case] message: &str) {
    let definition = formatdoc! {"
        def f(d, s):
            x = d.port
            {body}
    "};
    check_scalar(&format!("{definition}1"), Value::int(1));
    check_compile_error(&format!("{definition}f((port=80), (port=90))"), message);
}

/// A copy of `outer` holds a copy of `inner` that is still generic: no call decides its
/// parameters, so `d < s` is not judged at the record type `d.port` requires
/// (`src/ccl/design/type-inference.md`, "An operand nothing reaches is judged by its resolution").
#[rstest]
#[case::called(indoc! {"
    def outer(a, b):
        def inner(d, s):
            x = d.port
            1 if d < s else 0
        a.port + b.port
    outer(defaults, other)
"}, 160)]
#[case::called_from_a_generalized_definition(indoc! {"
    def outer(a, b):
        def inner(d, s):
            x = d.port
            1 if d < s else 0
        a.port + b.port
    def twice(p, q):
        outer(p, q) + outer(q, p)
    twice(defaults, other)
"}, 320)]
#[case::passed_as_a_value(indoc! {"
    def outer(a, b):
        def inner(d, s):
            x = d.port
            1 if d < s else 0
        a.port + b.port
    def apply(f, a, b):
        f(a, b)
    apply(outer, defaults, other)
"}, 160)]
#[case::nested_twice(indoc! {"
    def outer(a, b):
        def middle(m, n):
            def inner(d, s):
                x = d.port
                1 if d < s else 0
            m.port + n.port
        middle(a, b)
    outer(defaults, other)
"}, 160)]
#[case::in_a_method(indoc! {"
    type Counter = Int
    def Counter::total(self, a, b):
        def inner(d, s):
            x = d.port
            1 if d < s else 0
        a.port + b.port + self.extract()
    Counter::new(1).total(defaults, other)
"}, 161)]
fn a_nested_definition_nothing_calls_waits_for_a_call(#[case] body: &str, #[case] expected: i64) {
    let records = indoc! {"
        defaults = (port=80, host=7)
        other = (port=80, host=9)
    "};
    check_scalar(&format!("{records}{body}"), Value::int(expected));
}

/// A call to the nested definition decides its parameters, and a record there has no order.
#[test]
fn a_record_argument_to_a_nested_definition_is_refused_at_its_call() {
    check_compile_error(
        indoc! {"
            def outer(a, b):
                def inner(d, s):
                    x = d.port
                    1 if d < s else 0
                inner(a, b)
            outer((port=80), (port=90))
        "},
        "No Orderable instance for this call",
    );
}

#[test]
fn each_call_compares_its_own_record_fields() {
    check_scalar(
        indoc! {"
            def same(d, s):
                d.port if d == s else 0
            a = same((port=80), (port=80))
            b = same((port=80, host=7), (port=80, host=9))
            (a, b)
        "},
        make_tuple(&[Value::int(80), Value::int(0)]),
    );
}

#[test]
fn a_call_determines_the_record_type_of_a_comprehension_element() {
    check_scalar(
        indoc! {"
            xs = [(port=80, host=7), (port=80, host=9)]
            def count(d):
                sum([r.port if r == r else 0 for r in d])
            count(xs)
        "},
        Value::int(160),
    );
}

#[test]
fn equality_on_options_compares_fields_the_sum_does_not_read() {
    let program = indoc! {"
        defaults = (port=80, host=7)
        other = (port=80, host=9)
        def port(o):
            match o:
                case Option::some(r):
                    r.port
                case Option::none:
                    0
        def same(d, s):
            x = port(d) + port(s)
            x if d == s else 0
        same(Option::some(defaults), Option::some(other))
    "};
    check_scalar(program, Value::int(0));
}
