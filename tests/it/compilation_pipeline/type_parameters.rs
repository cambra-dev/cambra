//! Type parameters, bounds and polymorphic type annotations (`docs/chl-spec.md`,
//! "6.10 Polymorphic types"; `src/ccl/design/type-parameters.md`).
//!
//! A type parameter is opaque in the definition that declares it, and each use
//! instantiates it at its own types. It supports what its bound and its definition's
//! `requires` clause state, and each use satisfies both at its own types.

use std::time::Duration;

use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

use cambra::ccl::context::{GlobalContext, check_program};

use super::helpers::{check_compile_error, check_scalar};
use super::modules::program;

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::used_at_two_types(
    indoc! {r#"
        def first(T, a: T, b: T) => T:
            a
        first(1, 2) == 1 and first("x", "y") == "x"
    "#},
    Value::Bool(true),
)]
#[case::bound_gives_the_body_its_fields(
    indoc! {"
        def at(T <: {at: Int}, a: T) => Int:
            a.at
        at((at=1, sku=2)) + at((at=5))
    "},
    Value::Int(6),
)]
// `T: Type` is `T`, and `T: SubtypesOf(B)` is `T <: B` (`docs/chl-spec.md`, "Kinds and
// bounds").
#[case::kinds_written_out(
    indoc! {r#"
        def first(T: Type, a: T, b: T) => T:
            a
        def at(T: SubtypesOf({at: Int}), a: T) => Int:
            a.at
        first("x", "y") == "x" and at((at=1, sku=2)) == 1
    "#},
    Value::Bool(true),
)]
// `B` is in no value parameter's annotation, but in the bound of `T`, which is, so each call
// determines it (`docs/chl-spec.md`, "Type parameters").
#[case::parameter_determined_through_a_bound(
    indoc! {"
        def stamp(B, T <: {at: B}, a: T) => {B, T}:
            (a.at, a)
        p = stamp((at=2, sku=3))
        p.0 + p.1.sku
    "},
    Value::Int(5),
)]
// `U <: T` relates the two, so their join is `T` rather than a collision.
#[case::bound_naming_an_earlier_parameter(
    indoc! {"
        def pick(T, U <: T, c: Bool, a: T, b: U) => T:
            a if c else b
        pick(False, 1, 2)
    "},
    Value::Int(2),
)]
// A value of a bounded parameter's type is a value of its bound's type, so a join with
// another record is their join through the bound. Checked alone: a call reaches the
// interpreter's panic on a conditional over records, as on `main`
// (`tile_operators/mod.rs:453`).
#[case::join_through_a_bound(
    indoc! {"
        def at(T <: {at: Int}, c: Bool, a: T) => Int:
            (a if c else (at=1)).at
        1
    "},
    Value::Int(1),
)]
// Two parameters bounded by one type join at it.
#[case::two_parameters_joined_through_their_bounds(
    indoc! {"
        def pick(T <: Int, U <: Int, c: Bool, a: T, b: U) => Int:
            a if c else b
        pick(False, 1, 2)
    "},
    Value::Int(2),
)]
#[case::generic_calls_generic(
    indoc! {r#"
        def same(T, x: T) => T:
            x
        def twice(U, y: U) => U:
            same(same(y))
        twice(3) == 3 and twice("s") == "s"
    "#},
    Value::Bool(true),
)]
#[case::nested_generic_definition(
    indoc! {r#"
        def outer(T, x: T) => T:
            def inner(U, y: U) => U:
                y
            inner(inner(x))
        outer(1) == 1 and outer("s") == "s"
    "#},
    Value::Bool(true),
)]
// A nested generic definition passes its parameter to a definition declared further
// out. Checked alone, it specializes that definition at its opaque parameter, which
// sits deeper than the callee's own variables.
#[case::nested_generic_calls_an_outer_generic(
    indoc! {r#"
        def same(V, a: V) => V:
            a
        def outer(T, x: T) => T:
            def inner(U, y: U) => U:
                same(y)
            inner(x)
        outer(1) == 1 and outer("a") == "a"
    "#},
    Value::Bool(true),
)]
#[case::nested_generic_calls_an_outer_implicit_generic_unused(
    indoc! {"
        def same(a):
            a
        def outer(x):
            def inner(U, y: U) => U:
                same(y)
            x
        outer(1)
    "},
    Value::Int(1),
)]
// A bound's refinement predicate is typed as the parameter is opened, so a use that
// instantiates it meets a resolved predicate.
#[case::refined_bound(
    indoc! {"
        def pos(T <: {Int where _ > 0}, x: T) => T:
            x
        pos(3)
    "},
    Value::Int(3),
)]
#[case::refined_bound_through_an_alias(
    indoc! {"
        Pos = {Int where _ > 0}
        def pos(T <: Pos, x: T) => Int:
            x
        pos(3)
    "},
    Value::Int(3),
)]
#[case::unused(
    indoc! {"
        def first(T, a: T, b: T) => T:
            a
        1
    "},
    Value::Int(1),
)]
// The types the annotation-mismatch cases below print are annotations a program can write.
#[case::printed_types_annotate_their_definitions(
    indoc! {"
        def first(t):
            t.0
        def both(a):
            (a.at, a)
        f: forall (A, B <: {A, ..}) B => A = first
        g: forall (A, B <: {at: A}) B => {A, B} = both
        f((1, 2)) + f((10, 20, 30)) + g((at=100, sku=1)).0
    "},
    Value::Int(111),
)]
#[case::polymorphic_annotation_on_a_name(
    indoc! {"
        def first(T, a: T, b: T) => T:
            a
        pick: forall (T) (T, T) => T = first
        pick(3, 4)
    "},
    Value::Int(3),
)]
#[case::polymorphic_annotation_on_a_lambda_through_an_alias(
    indoc! {r#"
        Same = forall (T) T => T
        same: Same = \x -> x
        same(1) == 1 and same("a") == "a"
    "#},
    Value::Bool(true),
)]
// Each binding an alias annotates opens the `Poly` for itself, with parameters of its
// own.
#[case::alias_annotating_two_bindings(
    indoc! {r#"
        Same = forall (T) T => T
        a: Same = \x -> x
        b: Same = \y -> y
        a(1) == 1 and b("s") == "s"
    "#},
    Value::Bool(true),
)]
// A refinement's element is bound at its base with the parameter opened, in a value
// parameter's annotation and in a bound.
#[case::refinement_of_a_parameter(
    indoc! {"
        def f(T <: Int, x: {T where _ > 0}) => Int:
            x
        f(3)
    "},
    Value::Int(3),
)]
#[case::refinement_of_a_parameter_in_a_bound(
    indoc! {"
        def f(T <: Int, U <: {T where _ > 0}, a: T, b: U) => Int:
            a
        f(1, 2)
    "},
    Value::Int(1),
)]
// The lambda's own type, `𝑎 ⇒ 𝑎`, is below the annotation without being an instance of it.
#[case::refinement_of_a_parameter_in_a_polymorphic_annotation(
    indoc! {"
        g: forall (T <: Int) {T where _ > 0} => Int = \\x -> x
        g(3)
    "},
    Value::Int(3),
)]
fn type_parameters_check_and_run(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A `requires` clause states what the body may do with a parameter, and each use
/// satisfies it at its own types (`docs/chl-spec.md`, "Trait requirements").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::comparison(
    indoc! {r#"
        def larger(T, a: T, b: T) => T requires Orderable(T, T):
            b if a < b else a
        larger(3, 7) == 7 and larger("a", "b") == "b"
    "#},
    Value::Bool(true),
)]
// `max` places `Orderable(T, T)` on its element type, which the clause states.
#[case::max_under_orderable(
    indoc! {r#"
        def top(T, a: T, b: T) => T requires Orderable(T, T):
            max([a, b])
        top(3, 7) == 7 and top("b", "a") == "b"
    "#},
    Value::Bool(true),
)]
#[case::associated_type(
    indoc! {r#"
        def add(T, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            a + b
        add(1, 2) == 3 and add("a", "b") == "ab"
    "#},
    Value::Bool(true),
)]
// `O` is determined by the requirement, whose operands the arguments determine.
#[case::associated_type_as_the_result(
    indoc! {"
        def add(A, B, a: A, b: B) => r::Output requires r: Addable(A, B):
            a + b
        add(1, 2)
    "},
    Value::Int(3),
)]
#[case::requirement_with_a_base_operand(
    indoc! {"
        def inc(T, x: T) => T requires r: Addable(T, Int), r::Output <: T:
            x + 1
        inc(4)
    "},
    Value::Int(5),
)]
#[case::unary(
    indoc! {"
        def neg(T, a: T) => T requires r: Negatable(T), r::Output <: T:
            -a
        neg(5)
    "},
    Value::Int(-5),
)]
// The clause answers the operator over a bounded parameter before the bound does, so
// the sum is a `T`.
#[case::requirement_and_bound(
    indoc! {"
        def add(T <: Int, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            a + b
        add(1, 2)
    "},
    Value::Int(3),
)]
#[case::generic_calls_generic(
    indoc! {r#"
        def add(T, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            a + b
        def twice(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
            add(y, y)
        twice(3) == 6 and twice("s") == "ss"
    "#},
    Value::Bool(true),
)]
// A product of the callee's variables matches the caller's one assumption of that shape
// componentwise.
#[case::generic_calls_generic_through_a_product_requirement(
    indoc! {r#"
        def same(T, U, V, a: {T, U}, b: V) => Bool requires Equatable({T, U}, V):
            a == b
        def wrap(A, B, W, a: A, c: B, b: W) => Bool requires Equatable({A, B}, W):
            same((a, c), b)
        wrap(1, "x", (1, "x"))
    "#},
    Value::Bool(true),
)]
#[case::generic_calls_generic_through_a_product_of_bases(
    indoc! {r#"
        def same(T, U, V, a: {T, U}, b: V) => Bool requires Equatable({T, U}, V):
            a == b
        def wrap(W, b: W) => Bool requires Equatable({Int, String}, W):
            same((1, "x"), b)
        wrap((1, "x"))
    "#},
    Value::Bool(true),
)]
// A nested definition's requirement naming the enclosing definition's parameter beside its
// own still answers its own parameter in each specialization of the enclosing one.
#[case::nested_requirement_naming_the_enclosing_parameter(
    indoc! {r#"
        def scale(V, v: V) => V requires r: Addable(V, Int), r::Output <: V:
            def add_to(T, b: V, a: T) => s::Output requires s: Addable(V, T), s::Output <: V:
                b + a
            add_to(v, 1)
        scale(10)
    "#},
    Value::Int(11),
)]
// A nested definition's clause is its own in each clone of the enclosing one.
#[case::nested_definitions_with_requirements(
    indoc! {r#"
        def outer(T, x: T) => T requires r: Addable(T, T), r::Output <: T:
            def inner(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
                y + y
            inner(x) + x
        outer(1) == 3 and outer("a") == "aaa"
    "#},
    Value::Bool(true),
)]
// `Equatable` reads products componentwise, so the clause states it of `T` and `U`.
#[case::equatable_over_products(
    indoc! {r#"
        def same(T, U, a: {T, U}, b: {T, U}) => Bool requires Equatable({T, U}, {T, U}):
            a == b
        same((1, "x"), (1, "x"))
    "#},
    Value::Bool(true),
)]
// A requirement states no refinement: an instance row matches a base whatever its
// refinements.
#[case::refined_operand(
    indoc! {"
        Qty = {Int where _ >= 0}
        def restock(T, a: T, b: Qty) => T requires r: Addable(T, Qty), r::Output <: T:
            a + b
        restock(1, 2)
    "},
    Value::Int(3),
)]
// The nested definition, checked alone in each clone of `outer`, specializes `add` at its
// own opaque parameter, which its clause answers.
#[case::nested_generic_calls_an_outer_generic(
    indoc! {r#"
        def add(V, a: V, b: V) => V requires r: Addable(V, V), r::Output <: V:
            a + b
        def outer(T, x: T) => T requires r: Addable(T, T), r::Output <: T:
            def inner(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
                add(y, y)
            inner(x) + x
        outer(1) == 3 and outer("a") == "aaa"
    "#},
    Value::Bool(true),
)]
#[case::nested_generic_in_an_implicit_definition(
    indoc! {"
        def add(V, a: V, b: V) => V requires r: Addable(V, V), r::Output <: V:
            a + b
        def outer(x):
            def inner(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
                add(y, y)
            inner(x) + x
        outer(1)
    "},
    Value::Int(3),
)]
// Products of one shape over different parameters: each field's components are related
// by the requirement on them, which need not be one type.
#[case::equatable_over_products_of_different_parameters(
    indoc! {r#"
        def same(T, U, V, W, a: {T, U}, b: {V, W}) => Bool requires Equatable({T, U}, {V, W}):
            a == b
        same((1, "x"), (1, "x"))
    "#},
    Value::Bool(true),
)]
// A record's fields pair by name, whatever order each operand writes them in.
#[case::equatable_over_records_written_in_different_orders(
    indoc! {"
        def same(T, U, a: {x: T, y: U}, b: {y: U, x: T}) => Bool requires Equatable({x: T, y: U}, {y: U, x: T}):
            a == b
        same((x=1, y=2), (y=2, x=1))
    "},
    Value::Bool(true),
)]
// A product against a type parameter: the clause answers the comparison as written, and
// each use satisfies it at its own types.
#[case::equatable_between_a_product_and_a_parameter(
    indoc! {r#"
        def same(T, U, V, a: {T, U}, b: V) => Bool requires Equatable({T, U}, V):
            a == b
        same((1, "x"), (1, "x")) and not same((1, "x"), (2, "x"))
    "#},
    Value::Bool(true),
)]
#[case::polymorphic_annotation(
    indoc! {r#"
        bigger: forall (T) (T, T) => T requires Orderable(T, T) = \a, b -> b if a < b else a
        bigger("a", "b") == "b"
    "#},
    Value::Bool(true),
)]
fn requirements_check_and_run(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A type the `requires` clause states below a type parameter, `L <: P`, is a value of `P` in the
/// body, and each use's type for `P` is above it: a value of `A` and an `Int` meet at `B`, and a
/// use's `B` is their join.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_join_at_each_use(
    indoc! {"
        def pick(A, B, x: A, c: Bool) => B requires A <: B, Int <: B:
            x if c else 1
        pick(2, True) + pick(5, False)
    "},
    Value::Int(3),
)]
// A parameter no argument names is determined by the types stated below it.
#[case::determined_by_its_lower_bound(
    indoc! {"
        def widen(B, x: Int) => B requires Int <: B:
            x
        widen(3) + 1
    "},
    Value::Int(4),
)]
#[case::in_a_polymorphic_annotation(
    indoc! {r"
        pick: forall (A, B) (A, Bool) => B requires A <: B, Int <: B = \x, c -> x if c else 1
        pick(2, False)
    "},
    Value::Int(1),
)]
// A parameter below two types is below their meet: `x` passes to both functions.
#[case::a_meet_at_each_use(
    indoc! {r"
        def twice(A, B, X, f: (A => Int), g: (B => Int), x: X) => Int requires X <: A, X <: B:
            f(x) + g(x)
        twice(\a -> a + 1, \b -> b * 2, 3)
    "},
    Value::Int(10),
)]
// Between two parameters, the bound is the later one's.
#[case::a_bound_on_the_later_parameter(
    indoc! {"
        def f(B, A, x: A) => B requires A <: B:
            x
        f(1) + 1
    "},
    Value::Int(2),
)]
// A written type with a meet (`C`, below `A` and `B`) and a join (`D`), which a definition
// meets: `f`'s result is passed back to `f` and returned beside `0`.
#[case::a_join_and_a_meet_written_for_a_definition(
    indoc! {"
        def ap0(f, b):
            match b:
                case `some(v):
                    f(f(v))
                case `none:
                    0
        ap: forall (A, B, C, D, R <: Context, E <: Effect) ((A => C requires R causes E), {`none | `some{A}}) => D requires C <: A, C <: B, B <: D, {Int where _ == 0} <: D, R causes E = ap0
        ap(\\x -> x + 1, `some(2 + 3))
    "},
    Value::Int(7),
)]
// A printed join, written back as an annotation, checks: `def inc(a): a + 1` prints this.
#[case::a_printed_join_written_back(
    indoc! {r"
        inc: forall (A, B, C) A => C requires r: Addable(A, Int), r::Output <: B, B <: C, Int <: C = \a -> a + 1
        inc(1) + 1
    "},
    Value::Int(3),
)]
// The clause may state a parameter's bound, as the parameter list would.
#[case::a_bound_stated_in_the_clause(
    indoc! {"
        def inc(T, x: T) => Int requires T <: Int:
            x + 1
        inc(1)
    "},
    Value::Int(2),
)]
// A bounded parameter the clause bounds again is below both.
#[case::a_second_bound(
    indoc! {"
        def f(T <: Int, x: T) => T requires T <: {Int where _ > 0}:
            x
        f(1)
    "},
    Value::Int(1),
)]
// A parameter the clause states above a determined one is determined: `C <: B` bounds the
// later-declared `C`, and the call's `C` stands below `B`.
#[case::a_parameter_stated_above_a_determined_one(
    indoc! {"
        def twice(A, B, C, g: A => C, b: A) => B requires C <: A, C <: B:
            g(g(b))
        twice(\\k -> k + 1, 1)
    "},
    Value::Int(3),
)]
fn subtype_requirements_check_and_run(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
// A use whose types have no join is refused at the use.
#[case::a_use_with_no_join(
    indoc! {r#"
        def pick(A, B, x: A, c: Bool) => B requires A <: B, Int <: B:
            x if c else 1
        pick("a", True)
    "#},
    "have no common type",
)]
#[case::neither_side_a_parameter(
    indoc! {"
        def f(x: Int) => Int requires Int <: Int:
            x
        f(1)
    "},
    "a subtype requirement bounds a type parameter of the definition",
)]
#[case::naming_a_later_parameter(
    indoc! {"
        def f(B, A, x: A) => B requires {A, A} <: B:
            (x, x)
        f(1)
    "},
    "a bound names only the parameters declared before the one it bounds",
)]
// A value reaching a parameter is below one of its lower bounds, refinements included.
#[case::outside_a_refined_lower_bound(
    indoc! {"
        def pick(A, B, x: A, c: Bool) => B requires A <: B, {Int where _ == 0} <: B:
            x if c else 5
        pick(2, True)
    "},
    "Annotation mismatch",
)]
#[case::outside_the_parameters_bound(
    indoc! {"
        def f(T <: Int, x: T) => T requires String <: T:
            x
        f(1)
    "},
    "which a type above it does not hold",
)]
fn subtype_requirement_errors(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A contract writes each type its clause states below a parameter after the requirements.
#[test]
fn a_contract_writes_a_stated_lower_bound() {
    let code = indoc! {"
        pub def pick(A, B, x: A, c: Bool) => B requires A <: B, Int <: B:
            x if c else 1
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(
        interface.contains("pub pick: forall (A, B) (A, Bool) => B requires A <: B, Int <: B\n"),
        "{interface}"
    );
}

/// A nested definition whose result is the enclosing definition's parameter, reached through
/// its own associated type bounded by that parameter, specializes with the enclosing definition.
#[test]
fn a_nested_member_bounded_by_the_enclosing_parameter() {
    check_scalar(
        indoc! {r#"
            def scale(V, v: V) => V requires r: Addable(V, Int), r::Output <: V:
                def add_to(T, b: V, a: T) => V requires s: Addable(V, T), s::Output <: V:
                    b + a
                add_to(v, 1)
            scale(10)
        "#},
        Value::Int(11),
    );
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::operator_the_clause_does_not_state(
    indoc! {"
        def larger(T, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            b if a < b else a
        larger(1, 2)
    "},
    "No requirement states that `T` is Orderable",
)]
#[case::operands_the_clause_does_not_state(
    indoc! {"
        def bad(T, x: T) => T requires r: Addable(T, T), r::Output <: T:
            x + 1
        bad(4)
    "},
    "operand 2 is Int, but the only type accepted there is T",
)]
#[case::call_failing_a_requirement(
    indoc! {"
        def add(T, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            a + b
        add(True, False)
    "},
    "No Addable instance",
)]
#[case::call_with_a_product(
    indoc! {"
        def larger(T, a: T, b: T) => T requires Orderable(T, T):
            b if a < b else a
        larger((x=1, y=2), (x=3, y=4))
    "},
    "No Orderable instance",
)]
#[case::call_failing_a_requirement_against_a_parameter(
    indoc! {r#"
        def same(T, U, V, a: {T, U}, b: V) => Bool requires Equatable({T, U}, V):
            a == b
        same((1, "x"), 1)
    "#},
    "No Equatable instance",
)]
fn requirement_errors(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::operator_needs_a_requirement(
    indoc! {"
        def inc(T, x: T) => T:
            x + 1
        inc(1)
    "},
    "No requirement states that `T` is Addable",
)]
#[case::parameter_is_not_its_instantiation(
    indoc! {"
        def to_int(T, x: T) => Int:
            x
        to_int(1)
    "},
    "annotated as Int, but inferred as T",
)]
// Each call substitutes its own types, so only the definition checked with its
// parameters opaque sees this; it is rejected whether or not anything calls it.
#[case::two_parameters_have_no_common_type(
    indoc! {"
        def pick(T, U, c: Bool, a: T, b: U):
            a if c else b
        pick(True, 1, 2)
    "},
    "Conflicting Types: T | U",
)]
#[case::two_parameters_have_no_common_type_unused(
    indoc! {"
        def pick(T, U, c: Bool, a: T, b: U):
            a if c else b
        1
    "},
    "Conflicting Types: T | U",
)]
// `U`'s bound is `T`, which supports nothing; the error names the operand's own
// parameter, not the end of its bound chain.
#[case::operator_on_a_parameter_bounded_by_an_unbounded_one(
    indoc! {"
        def f(T, U <: T, a: T, b: U) => T:
            b + b
        1
    "},
    "No requirement states that `U` is Addable",
)]
#[case::refined_bound_is_checked_at_the_call(
    indoc! {"
        def pos(T <: {Int where _ > 0}, x: T) => Int:
            x
        pos(-1)
    "},
    "found {Int where _ == -1}",
)]
#[case::parameter_escapes_its_definition(
    indoc! {"
        def outer(g):
            def inner(T, x: T) => T:
                y = g(x)
                x
            inner(1)
        outer(\\v -> v)
    "},
    "cannot pass a value of type parameter `T` to `g`: `g` is declared outside `T`'s \
     definition, so its parameter type cannot depend on `T`",
)]
// A monomorphic binding beside the definition sits at the definition's own level, so the
// parameter reaching it escapes (`src/ccl/design/type-inference.md`, "A monomorphic
// binding's variables sit at its level").
#[case::parameter_escapes_into_a_sibling_feed(
    indoc! {"
        out: Feed(_)
        def put(T, x: T) => T:
            out << x
            x
        put(1)
        out
    "},
    "cannot append a value of type parameter `T` to `out`: `out` is declared outside `T`'s \
     definition, so its element type cannot depend on `T`",
)]
#[case::parameter_escapes_into_a_sibling_binding(
    indoc! {"
        def id(v):
            v
        g = id(\\v -> v)
        def put(T, x: T) => T:
            y = g(x)
            x
        put(1) + g(2)
    "},
    "cannot pass a value of type parameter `T` to `g`",
)]
#[case::parameter_escapes_into_a_sibling_binding_inside_a_definition(
    indoc! {"
        def id(v):
            v
        def outer(z):
            g = id(\\v -> v)
            def put(T, x: T) => T:
                y = g(x)
                x
            put(1) + g(2) + z
        outer(1)
    "},
    "cannot pass a value of type parameter `T` to `g`",
)]
// The base is opened before the element is bound, so the predicate types; the result is
// then not known to be positive.
#[case::refinement_of_a_parameter_in_a_result(
    indoc! {"
        def f(T <: Int, x: T) => {T where _ > 0}:
            x
        f(3)
    "},
    "Annotation mismatch",
)]
// A use checks against the annotation, not the definition's own type, so a refinement
// the annotation states is checked at the argument.
#[case::refinement_of_a_parameter_in_a_polymorphic_annotation_violated(
    indoc! {"
        g: forall (T <: Int) {T where _ > 0} => Int = \\x -> x
        g(-1)
    "},
    "expected {Int where _ > 0}, found {Int where _ == -1}",
)]
// The join of `T` with the enclosing definition's implicit parameter has no type: `x`'s
// type is chosen outside `inner`. Rejected whether or not `outer` is called.
#[case::parameter_joined_with_an_enclosing_implicit_parameter(
    indoc! {"
        def outer(x):
            def inner(T, y: T) => T:
                z = y if True else x
                y
            inner(1)
        outer(2)
    "},
    "Conflicting Types: T | a type chosen outside `T`'s definition",
)]
#[case::parameter_joined_with_an_enclosing_implicit_parameter_uncalled(
    indoc! {"
        def outer(x):
            def inner(T, y: T) => T:
                z = y if True else x
                y
            inner(1)
        1
    "},
    "Conflicting Types: T | a type chosen outside `T`'s definition",
)]
#[case::bound_is_checked_at_the_call(
    indoc! {"
        def at(T <: {at: Int}, a: T) => Int:
            a.at
        at((x=1))
    "},
    "No field .at",
)]
#[case::polymorphic_annotation_on_a_monomorphic_name(
    indoc! {"
        m = 5
        g: forall (T) T = m
        1
    "},
    "annotated as forall (T) T, but inferred as {Int where _ == 5}",
)]
// The annotation fits the value, so what refuses it is that the name it binds is
// monomorphic.
#[case::polymorphic_annotation_fitting_a_monomorphic_name(
    indoc! {"
        m = 5
        g: forall (T) Int = m
        1
    "},
    "`g` is annotated with a polymorphic type, but its right-hand side is monomorphic",
)]
fn type_parameter_errors(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A mismatch against a polymorphic annotation prints the right-hand side's type as
/// polymorphic over the variables it quantifies (`docs/chl-spec.md`, "Polymorphic
/// type annotations"). Each variable is a parameter named in order of first
/// appearance, an upper bound standing beside one is its bound, and a trait
/// obligation on one is a requirement.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::requirement_with_a_concrete_operand(
    indoc! {"
        def inc(a):
            a + 1
        pick: forall (T) T => T = inc
        1
    "},
    "annotated as forall (T) T => T, but inferred as forall (A, B, C) A => C requires r: Addable(A, Int), \
     r::Output <: B, B <: C, Int <: C",
)]
#[case::requirement_over_two_parameters(
    indoc! {"
        def less(a, b):
            a < b
        pick: forall (T) (T, T) => T = less
        1
    "},
    "inferred as forall (A, B) (A, B) => Bool requires Orderable(A, B)",
)]
#[case::requirement_naming_its_output(
    indoc! {"
        def add(a, b):
            a + b
        pick: forall (T) (T, T) => T = add
        1
    "},
    "inferred as forall (A, B) (A, B) => r::Output requires r: Addable(A, B)",
)]
// An open tuple is written only as a bound, so a parameter holds the position it bounds.
#[case::open_tuple_behind_a_parameter(
    indoc! {"
        def first(t):
            t.0
        pick: forall (T) T => T = first
        1
    "},
    "inferred as forall (A, B <: {A, ..}) B => A",
)]
#[case::bound_written_inline_where_the_parameter_occurs_once(
    indoc! {"
        def at(a):
            a.at
        pick: forall (T) T => Int = at
        1
    "},
    "inferred as forall (A) {at: A} => A",
)]
#[case::bound_on_a_parameter_occurring_twice(
    indoc! {"
        def both(a):
            (a.at, a)
        pick: forall (T) T => T = both
        1
    "},
    "inferred as forall (A, B <: {at: A}) B => {A, B}",
)]
// The notation has no join of a parameter and a concrete type; the printed type
// marks it rather than dropping either side.
#[case::join_the_notation_cannot_write(
    indoc! {"
        def f(c, a):
            a if c else 1
        pick: forall (T) (Bool, T) => T = f
        1
    "},
    "inferred as forall (A, B) (Bool, A) => B requires A <: B, {Int where _ == 1} <: B",
)]
#[case::lambda_right_hand_side(
    indoc! {"
        pick: forall (T) T => T = \\x -> x + 1
        1
    "},
    "inferred as forall (A, B, C) A => C requires r: Addable(A, Int), r::Output <: B, B <: C, Int <: C",
)]
#[case::filter_reading_a_collection(
    indoc! {"
        ys = [(1, 2), (3, 4)]
        def keep(n):
            [p for p in ys if p.0 > n]
        pick: forall (T) T => T = keep
        1
    "},
    "inferred as forall (A) (n: A) => ({UInt where _ < 2 and ys[_]!.0 > n} |=> {Int, Int}) requires Orderable(Int, A)",
)]
// A variable of the enclosing scope is one type, not a parameter.
#[case::enclosing_scope_variable(
    indoc! {"
        def outer(y):
            pick: forall (T) T => T = \\x -> y
            pick(1)
        outer(2)
    "},
    "inferred as forall (A) A => ‹?",
)]
#[case::enclosing_scope_variable_in_a_requirement(
    indoc! {"
        def outer(y):
            pick: forall (T) T => T = \\x -> x + y
            pick(1)
        outer(2)
    "},
    "inferred as forall (A) A => r::Output requires r: Addable(A, ‹?",
)]
// A meet, the result `f` returns that is passed back to `f` and returned, is a parameter stated
// below what it meets.
#[case::a_meet_the_notation_writes_as_bounds(
    indoc! {"
        def ap(f, b):
            match b:
                case `some(v):
                    f(f(v))
                case `none:
                    0
        q: forall (T) T => T = ap
        1
    "},
    "=> D requires C <: A, C <: B, B <: D, {Int where _ == 0} <: D, R causes E",
)]
// A requirement the body answers at operands no argument reaches is settled by the definition:
// the counter's `Addable` is no requirement, and the counter's type is the answer.
#[case::a_requirement_the_body_settles(
    indoc! {"
        def count(xs):
            n := 0
            for x in xs:
                n := n + 1
            n
        q: forall (T) T => T = count
        1
    "},
    "inferred as forall (A, B, C) A => Int requires r: Iterable(A), r::Elements <: B |=> C, \
     Orderable(B, B)",
)]
fn an_annotation_mismatch_prints_the_inferred_polymorphic_type(
    #[case] code: &str,
    #[case] needle: &str,
) {
    check_compile_error(code, needle);
}

/// What lowering refuses, each with the rule it names (`docs/chl-spec.md`, "Type
/// parameters" and "Polymorphic type annotations").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::parameter_no_argument_determines(
    indoc! {"
        def f(T, x) => T:
            x
        f(1)
    "},
    "type parameter `T` appears in no parameter's annotation",
)]
// A bound determines what it names only when its own parameter is determined.
#[case::parameter_named_by_an_undetermined_bound(
    indoc! {"
        def f(B, T <: {at: B}, x) => Int:
            x
        f(1)
    "},
    "type parameter `B` appears in no parameter's annotation and in no determined type \
     parameter's bound",
)]
#[case::bound_naming_a_later_parameter(
    indoc! {"
        def f(T <: U, U, a: T, b: U) => U:
            b
        1
    "},
    "the bound of `T` names `U`, which is declared after it",
)]
#[case::bound_naming_its_own_parameter(
    indoc! {"
        def f(T <: {next: T}, a: T) => T:
            a
        1
    "},
    "the bound of `T` names `T` itself",
)]
#[case::listing_kind(
    indoc! {"
        def f(T: [Int, String], x: T) => T:
            x
        f(1)
    "},
    "the kind of `T` is `Type`, `SubtypesOf(U)`, also written `T <: U`, or a family's \
     `K => Type`; no other kind is supported",
)]
#[case::type_as_a_kind(
    indoc! {"
        def f(T: Int, x: T) => T:
            x
        f(1)
    "},
    "the kind of `T` is `Type`, `SubtypesOf(U)`",
)]
#[case::subtypes_of_two_types(
    indoc! {"
        def f(T: SubtypesOf(Int, String), x: T) => T:
            x
        f(1)
    "},
    "`SubtypesOf` takes one type, but it is given 2",
)]
#[case::built_in_name(
    indoc! {"
        def f(Int, x: Int):
            x
        f(1)
    "},
    "`Int` is a built-in type and cannot name a type parameter",
)]
#[case::alias_hiding_a_parameter(
    indoc! {"
        def f(T, x: T) => T:
            T = Int
            x
        f(1)
    "},
    "`T` is a type parameter of the enclosing definition",
)]
#[case::nested_polymorphic_type(
    indoc! {"
        x: List(forall (T) T) = []
        1
    "},
    "a polymorphic type is written only as a whole `let` annotation",
)]
#[case::polymorphic_parameter_type(
    indoc! {"
        def f(g: forall (T) T => T):
            g
        1
    "},
    "a polymorphic type is written only as a whole `let` annotation",
)]
#[case::bounded_polymorphic_annotation(
    indoc! {"
        def id(a):
            a
        g <: forall (T) T => T = id
        1
    "},
    "a bounded polymorphic annotation `g <: forall (T) V` is not supported",
)]
#[case::polymorphic_annotation_on_a_call(
    indoc! {"
        def id(a):
            a
        g: forall (T) T => T = id(id)
        1
    "},
    "a binding annotated with a polymorphic type must be polymorphic",
)]
// The caller's assumption fixes the components' order.
#[case::product_requirement_with_swapped_components(
    indoc! {r#"
        def same(T, U, V, a: {T, U}, b: V) => Bool requires Equatable({T, U}, V):
            a == b
        def wrap(A, B, W, a: A, c: B, b: W) => Bool requires Equatable({A, B}, W):
            same((c, a), b)
        wrap(1, "x", (1, "x"))
    "#},
    "expected A, found B",
)]
#[case::unknown_trait(
    indoc! {"
        def f(T, a: T) requires Frobnicable(T):
            a
        1
    "},
    "`Frobnicable` is not a trait",
)]
#[case::wrong_operand_count(
    indoc! {"
        def f(T, a: T) requires Addable(T):
            a
        1
    "},
    "`Addable` is over 2 type(s), and this requirement names 1",
)]
#[case::unknown_associated_type(
    indoc! {"
        def f(T, a: T) requires r: Orderable(T, T), r::Output <: T:
            a
        1
    "},
    "`Orderable` associates no type named `Output`",
)]
#[case::unsatisfiable_requirement(
    indoc! {"
        def f(T, a: T) => T requires r: Negatable(String), r::Output <: T:
            a
        1
    "},
    "no instance of `Negatable` accepts (String)",
)]
// No `Addable` row with an `Int` second operand has a `String` output.
#[case::unsatisfiable_associated_type(
    indoc! {"
        def f(T, a: T) => T requires r: Addable(T, Int), r::Output <: String:
            a
        1
    "},
    "no instance of `Addable` accepts (T, Int) with an `Output` below `String`",
)]
#[case::unsatisfiable_requirement_on_bases(
    indoc! {"
        def f(T, a: T) => T requires r: Addable(Int, Int), r::Output <: String:
            a
        1
    "},
    "no instance of `Addable` accepts (Int, Int) with an `Output` below `String`",
)]
// `T` would have to contain itself.
#[case::product_containing_the_parameter_it_is_against(
    indoc! {"
        def f(T, U, a: {T, U}, b: T) => Bool requires Equatable({T, U}, T):
            True
        1
    "},
    "no instance of `Equatable` accepts",
)]
// The operands print in CHL.
#[case::product_against_a_base(
    indoc! {"
        def f(T, U, a: {T, U}) => Bool requires Equatable({T, U}, Int):
            True
        1
    "},
    "no instance of `Equatable` accepts ({T, U}, Int)",
)]
#[case::requirement_over_a_collection(
    indoc! {"
        def f(T, a: T) => T requires Orderable(List(T), List(T)):
            a
        1
    "},
    "no instance of `Orderable` accepts",
)]
#[case::capitalized_lambda_binder(
    indoc! {"
        f = \\T -> 1
        f(2)
    "},
    "`T` is capitalized, so it names a type, which a lambda does not bind",
)]
#[case::polymorphic_type_as_a_value(
    indoc! {"
        f = forall (T) T => T
        f
    "},
    "`forall (T) V` is a polymorphic *type*",
)]
fn polymorphic_forms_refused_at_lowering(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A generic `def` in a generator's `for` body is lowered on a path of its own, which
/// declares its type parameters as the top-level path does.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_generic_definition_inside_a_loop_body() {
    check_scalar(
        indoc! {"
            def doubled(xs):
                for x in xs:
                    def same(T, a: T) => T:
                        a
                    yield same(x) * 2
            sum(doubled([1, 2]))
        "},
        Value::Int(6),
    );
}

/// A compared product's components pair by field in one condition per field, freshened with
/// the definition, so each instantiation of a generic component has a condition of its own
/// (`src/ccl/design/type-inference.md`, "A product is answered off the table").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_generic_component(
    indoc! {r#"
        def f(y):
            (1, y) == (1, y)
        f(1) and f("a")
    "#},
    Value::Bool(true),
)]
#[case::two_generic_components(
    indoc! {r#"
        def f(x, y):
            (1, x) == (1, y)
        f(1, 1) and f("a", "a")
    "#},
    Value::Bool(true),
)]
#[case::nested_generic_components(
    indoc! {r#"
        def f(x, y):
            ((x, 1), "a") == ((y, 1), "a")
        f(1, 1) and f("a", "a")
    "#},
    Value::Bool(true),
)]
fn a_compared_product_with_a_generic_component(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Each instantiation is still held to the trait: components of different bases fail.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_compared_product_with_mismatched_generic_components() {
    check_compile_error(
        indoc! {r#"
            def f(x, y):
                (1, x) == (1, y)
            f(1, "a")
        "#},
        "Equatable",
    );
}
