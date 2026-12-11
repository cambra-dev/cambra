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
use cambra::chl_parser::{FileId, parse_expression};

use super::helpers::{check_compile_error, check_scalar, compile_panic};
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
#[case::written_parameter_and_inferred_callback(
    indoc! {r#"
        def apply(A, f, x: A) => Int:
            f(x)
        def length(x: String) => Int:
            4 if x == "four" else 0
        apply(\x -> x, 3) + apply(length, "four")
    "#},
    Value::int(7),
)]
#[case::written_parameter_selects_which_callback_exception_is_caught(
    indoc! {r#"
        def recover(E, f, x: E) => Int:
            try:
                f(x)
            except E:
                9
        def first(x: Int) => Int:
            raise x
        def second(x: String) => Int:
            raise x
        def third(x: Int) => Int:
            if x < 0:
                raise x
            raise "escaped"
        i: Int = 3
        s: String = "s"
        extra = try:
                    recover(third, i)
                except String:
                    7
        recover(first, i) + recover(second, s) + extra
    "#},
    Value::int(25),
)]
#[case::bound_gives_the_body_its_fields(
    indoc! {"
        def at(T <: {at: Int}, a: T) => Int:
            a.at
        at((at=1, sku=2)) + at((at=5))
    "},
    Value::int(6),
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
    Value::int(5),
)]
// `U <: T` relates the two, so their join is `T` rather than a collision.
#[case::bound_naming_an_earlier_parameter(
    indoc! {"
        def pick(T, U <: T, c: Bool, a: T, b: U) => T:
            a if c else b
        pick(False, 1, 2)
    "},
    Value::int(2),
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
    Value::int(1),
)]
// Two parameters bounded by one type join at it.
#[case::two_parameters_joined_through_their_bounds(
    indoc! {"
        def pick(T <: Int, U <: Int, c: Bool, a: T, b: U) => Int:
            a if c else b
        pick(False, 1, 2)
    "},
    Value::int(2),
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
    Value::int(1),
)]
// A bound's refinement predicate is typed as the parameter is opened, so a use that
// instantiates it meets a resolved predicate.
#[case::refined_bound(
    indoc! {"
        def pos(T <: {Int where _ > 0}, x: T) => T:
            x
        pos(3)
    "},
    Value::int(3),
)]
#[case::refined_bound_through_an_alias(
    indoc! {"
        Pos = {Int where _ > 0}
        def pos(T <: Pos, x: T) => Int:
            x
        pos(3)
    "},
    Value::int(3),
)]
#[case::unused(
    indoc! {"
        def first(T, a: T, b: T) => T:
            a
        1
    "},
    Value::int(1),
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
    Value::int(111),
)]
#[case::polymorphic_annotation_on_a_name(
    indoc! {"
        def first(T, a: T, b: T) => T:
            a
        pick: forall (T) (T, T) => T = first
        pick(3, 4)
    "},
    Value::int(3),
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
    Value::int(3),
)]
#[case::refinement_of_a_parameter_in_a_bound(
    indoc! {"
        def f(T <: Int, U <: {T where _ > 0}, a: T, b: U) => Int:
            a
        f(1, 2)
    "},
    Value::int(1),
)]
// The lambda's own type, `𝑎 ⇒ 𝑎`, is below the annotation without being an instance of it.
#[case::refinement_of_a_parameter_in_a_polymorphic_annotation(
    indoc! {"
        g: forall (T <: Int) {T where _ > 0} => Int = \\x -> x
        g(3)
    "},
    Value::int(3),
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
#[case::written_and_inferred_requirements_at_independent_calls(
    indoc! {r#"
        def choose(T, a: T, b: T, x, y) => Bool requires Orderable(T, T):
            a < b and x == y
        choose(1, 2, "a", "a") and choose("a", "b", 5, 5)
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
    Value::int(3),
)]
#[case::requirement_with_a_base_operand(
    indoc! {"
        def inc(T, x: T) => T requires r: Addable(T, Int), r::Output <: T:
            x + 1
        inc(4)
    "},
    Value::int(5),
)]
#[case::unary(
    indoc! {"
        def neg(T, a: T) => T requires r: Negatable(T), r::Output <: T:
            -a
        neg(5)
    "},
    Value::int(-5),
)]
// The clause answers the operator over a bounded parameter before the bound does, so
// the sum is a `T`.
#[case::requirement_and_bound(
    indoc! {"
        def add(T <: Int, a: T, b: T) => T requires r: Addable(T, T), r::Output <: T:
            a + b
        add(1, 2)
    "},
    Value::int(3),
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
    Value::int(11),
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
    Value::int(3),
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
    &format!("{NESTED_ADD}\n{}", r#"outer("a") == "aaa" and outer(1) == 3"#),
    Value::Bool(true),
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

#[test]
fn independent_collection_demands_each_choose_their_kind() {
    check_scalar(
        indoc! {r#"
            def counts(xs, ys):
                (sum([1 for x in xs]), sum([1 for y in ys]))
            a = counts([3, 4], ["a"])
            b = counts(box(["b"]), [1, 2, 3])
            a.0 == 2 and a.1 == 1 and b.0 == 1 and b.1 == 3
        "#},
        Value::Bool(true),
    );
}

#[test]
fn returned_collection_keeps_the_kind_of_each_argument() {
    check_scalar(
        indoc! {"
            def keep(xs: _ |=> Int):
                xs
            sum(keep([4, 5])) + sum(keep(box([7])))
        "},
        Value::int(16),
    );
}

#[test]
fn joined_collection_arguments_share_one_kind() {
    let definition = indoc! {"
        def choose(a: _ |=> Int, b: _ |=> Int, first: Bool):
            sum(a if first else b)
    "};
    check_scalar(
        &format!("{definition}choose([1, 2], [3, 4], True)"),
        Value::int(3),
    );
    check_compile_error(
        &format!("{definition}choose([1, 2], box([3, 4]), True)"),
        "found Box(Array(2, Int))",
    );
}

const NESTED_ADD: &str = indoc! {"
    def add(V, a: V, b: V) => V requires r: Addable(V, V), r::Output <: V:
        a + b
    pub def outer(x):
        def inner(U, y: U) => U requires r: Addable(U, U), r::Output <: U:
            add(y, y)
        inner(x) + x
"};

pub(super) fn printed_annotation(source: &str, name: &str) -> String {
    let interface = check_program(&mut GlobalContext::default(), &program(source, &[]))
        .expect("the definition checks on its own");
    let prefix = format!("pub {name}: ");
    let annotation = interface
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .expect("the definition has a public type");
    let parsed = parse_expression(FileId::ROOT, annotation);
    if let Some(error) = parsed.errors.first() {
        let span = error.span();
        panic!(
            "{name}'s inferred type did not parse as a CHL annotation at {:?}: {error}\n{annotation}",
            &annotation[span.start..span.end],
        );
    }
    assert!(parsed.is_ok(), "expected a CHL annotation for {name}");
    annotation.to_owned()
}

#[test]
fn a_polymorphic_alias_keeps_each_quantifier_and_can_be_specialized() {
    let code = indoc! {r#"
        def identity(x):
            x
        same: forall (A) A => A = identity
        again: forall (B) B => B = same
        numbers: forall (I <: Int) I => I = again
        integer: Int => Int = numbers
        again("a") == "a" and same(True) and integer(42) == 42
    "#};
    check_scalar(code, Value::Bool(true));
}

#[test]
fn a_partial_annotation_keeps_the_inferred_result() {
    let code = indoc! {"
        def identity(x):
            x
        pub partial: forall (A) A => _ = identity
    "};
    let signature = printed_annotation(code, "partial");
    assert_eq!(signature, "forall (A) A => A");
    check_scalar(&format!("{code}partial(42)"), Value::int(42));
}

#[test]
fn a_partial_annotation_keeps_the_required_callback_result() {
    let code = indoc! {"
        def apply_int(A, f: (A => Int), x: A) => Int:
            f(x)
        pub partial: forall (T) ((T => _), T) => Int = apply_int
    "};
    let signature = printed_annotation(code, "partial");
    assert!(signature.contains("T => Int"), "{signature}");
    check_scalar(&format!(r"{code}partial(\x -> 42, True)"), Value::int(42));
}

#[test]
fn reannotating_a_reference_cannot_drop_a_bound_or_switch_parameters() {
    let code = indoc! {"
        def keep(A <: Int, x: A) => A:
            x
        def first(A, B, x: A, y: B) => A:
            x
    "};
    for binding in [
        "pub wrong: forall (T) T => T = keep",
        "pub wrong: forall (A, B) (A, B) => B = first",
    ] {
        let source = format!("{code}{binding}");
        let errors = check_program(&mut GlobalContext::default(), &program(&source, &[]))
            .expect_err("the declaration promises more than the source can provide");
        assert!(
            errors
                .errors
                .iter()
                .any(|e| e.message().contains("Annotation mismatch")),
            "{errors:?}"
        );
    }
}

#[test]
fn a_printed_box_keeps_its_exact_key_domain() {
    let definition = indoc! {"
        pub def make(k: Int):
            xs: Array(2, Int) = [1, 2]
            box([v * k for v in xs])
    "};
    let annotation = printed_annotation(definition, "make");
    assert_eq!(annotation, "Int => Box(Array(2, Int))");
    let written = format!("{definition}pub written: {annotation} = make\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(&format!("{written}sum(written(3))"), Value::int(9));
}

#[test]
fn a_written_box_accepts_only_its_listed_key_domains() {
    let definition = indoc! {"
        def total(xs: Box(Array(2, Int) | Array(3, Int))):
            sum(xs)
    "};
    check_scalar(
        &format!("{definition}total(box([1, 2])) + total(box([3, 4, 5]))"),
        Value::int(15),
    );
    check_compile_error(
        &format!("{definition}total(box([1]))"),
        "type inference error",
    );
    check_compile_error(
        &format!("{definition}total([1, 2])"),
        "type inference error",
    );
    check_compile_error(
        "def bad(xs: Box(FullMap(Box(Array(2, Int)), Int))):\n    xs\n0\n",
        "a `Box` key domain cannot itself be a boxed collection",
    );
}

#[rstest]
#[case::one_domain("Box((k: UInt) |=> {UInt where _ == k})")]
#[case::unsigned_bound("Box((k: {UInt where _ < int_to_uint(2)}) |=> {UInt where _ == k})")]
#[case::several_domains(
    "Box(((k: {Int where _ < 2}) |=> {Int where _ == k}) | ((i: {Int where _ < 4}) |=> {Int where _ == i}))"
)]
fn a_printed_box_keeps_an_element_type_depending_on_its_key(#[case] ty: &str) {
    let definition = format!("pub def keep(xs: {ty}) => {ty}:\n    xs\n");
    let annotation = printed_annotation(&definition, "keep");
    assert!(annotation.contains("where _ =="), "{annotation}");
    let written = format!("{definition}pub written: {annotation} = keep\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    let wrong = ty.replace(" == ", " != ");
    check_compile_error(
        &format!("pub def keep(xs: {ty}) => {wrong}:\n    xs\n0\n"),
        "Annotation mismatch",
    );
}

#[rstest]
#[case::boxed("Box((k: A) |=> {A where _ == k})")]
#[case::plain("(k: A) |=> {A where _ == k}")]
fn a_generic_dependent_collection_returns_its_written_type(#[case] ty: &str) {
    let definition =
        format!("pub def keep(A, xs: {ty}) => ({ty}) requires Equatable(A, A):\n    xs\n");
    let signature = format!("forall (A) ({ty}) => ({ty}) requires Equatable(A, A)");
    assert_eq!(printed_annotation(&definition, "keep"), signature);
    let written = format!("{definition}pub written: {signature} = keep\n");
    assert_eq!(printed_annotation(&written, "written"), signature);
}

#[test]
fn a_generic_box_key_domain_round_trips_without_an_element_bound() {
    let definition = "pub def keep(A, xs: Box(A |=> Int)) => (Box(A |=> Int)):\n    xs\n";
    let signature = "forall (A) (Box(A |=> Int)) => Box(A |=> Int)";
    assert_eq!(printed_annotation(definition, "keep"), signature);
    let written = format!("{definition}pub written: {signature} = keep\n");
    assert_eq!(printed_annotation(&written, "written"), signature);
    check_scalar(
        &format!("{written}sum(written(box([1, 2])))"),
        Value::int(3),
    );
    check_compile_error(
        &format!(
            "{definition}pub wrong: forall (A) (Box(A |=> Int)) => Box(Int |=> Int) = keep\n0\n"
        ),
        "Annotation mismatch",
    );
}

#[rstest]
#[case::argument("x", 6)]
#[case::literal("0", 1)]
fn a_callback_use_reduces_its_private_argument_families(
    #[case] argument: &str,
    #[case] result: i64,
) {
    let definition = format!(
        "pub def apply(f, x):\n    f(x)\npub def probe(x: Int):\n    apply(\\y -> y + 1, {argument})\n"
    );
    assert_eq!(printed_annotation(&definition, "probe"), "Int => Int");
    let written = format!("{definition}pub written: Int => Int = probe\n");
    check_scalar(&format!("{written}written(5)"), Value::int(result));
    check_compile_error(
        &format!("{definition}wrong: Int => String = probe\n0"),
        "Annotation mismatch",
    );
}

#[test]
fn a_refined_callback_use_retains_its_dependent_result() {
    let definition = indoc! {"
        pub def apply(f, x):
            f(x)
        pub def probe(x: Int):
            apply(\\y -> y ^+ 1, x)
    "};
    let annotation = printed_annotation(definition, "probe");
    assert_eq!(annotation, "(x: Int) => {Int where _ == x + 1}");
    let written = format!("{definition}pub written: {annotation} = probe\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(
        &format!("{written}out: {{Int where _ == 6}} = written(5)\nout"),
        Value::int(6),
    );
    check_compile_error(
        &format!("{written}out: {{Int where _ == 7}} = written(5)\nout"),
        "Annotation mismatch",
    );
}

#[rstest]
#[case::inferred(false)]
#[case::printed(true)]
fn a_callback_after_an_input_keeps_its_dependent_result(#[case] printed: bool) {
    let definition = indoc! {"
        pub def apply(x: Int, f):
            f(x)
    "};
    let (annotation, call) = if printed {
        let contract = printed_annotation(definition, "apply");
        (format!("written: {contract} = apply"), "written")
    } else {
        (String::new(), "apply")
    };
    let program = |expected: i64| {
        format!(
            indoc! {r#"
                {}
                {}
                result = {}(5, \y -> y ^+ 1)
                out: {{Int where _ == {}}} = result
                out
            "#},
            definition, annotation, call, expected
        )
    };
    check_scalar(&program(6), Value::int(6));
    check_compile_error(&program(7), "Annotation mismatch");
}

#[test]
fn a_projected_record_contract_accepts_extra_fields_at_each_depth() {
    let definition = indoc! {"
        pub def select(r):
            r.outer.name
    "};
    let annotation = printed_annotation(definition, "select");
    let source = format!(
        indoc! {"
            {}
            written: {} = select
        "},
        definition, annotation
    );
    for call in ["select", "written"] {
        check_scalar(
            &format!("{source}{call}((outer=(name=7, age=1), other=True))"),
            Value::int(7),
        );
        check_compile_error(
            &format!("{source}{call}((outer=(age=1,), other=True))"),
            "No field .name",
        );
    }
}

#[test]
fn a_callback_at_a_singleton_has_no_result_family() {
    let definition = indoc! {"
        pub def apply(f) => Int:
            f(0)
    "};
    let annotation = printed_annotation(definition, "apply");
    assert_eq!(
        annotation,
        "forall (R: {Int where _ == 0} => Context, E: {Int where _ == 0} => Effect) \
         ((x: {Int where _ == 0}) => Int requires R(x) causes E(x)) => Int requires R(0) causes E(0)"
    );
    let written = format!("{definition}pub written: {annotation} = apply\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(&format!("{written}written(\\x -> x + 2)"), Value::int(2));
    check_compile_error(
        &format!("{written}written(\\x -> \"other\")"),
        "type inference error",
    );
}

#[test]
fn an_inferred_join_contract_survives_printing_and_reannotation() {
    let inferred = indoc! {"
        pub def choose(flag: Bool, a, b):
            a if flag else b
    "};
    let annotation = printed_annotation(inferred, "choose");
    assert!(annotation.contains("Join({"), "{annotation}");
    assert!(annotation.contains("=> r::Output"), "{annotation}");
    let written = format!("{inferred}pub written: {annotation} = choose\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(&format!("{written}written(True, 2, 3)"), Value::int(2));
    check_compile_error(
        &format!("{written}written(True, 2, \"other\")"),
        "Conflicting Types",
    );
}

#[test]
fn an_explicit_join_can_type_a_conditional() {
    let definition = indoc! {"
        def choose(A, B, flag: Bool, a: A, b: B) => j::Output requires j: Join({A, B}):
            a if flag else b
    "};
    check_scalar(&format!("{definition}choose(False, 2, 3)"), Value::int(3));
    check_compile_error(
        &format!("{definition}choose(False, 2, \"other\")"),
        "Conflicting Types",
    );
}

#[test]
fn a_join_requirement_reads_each_calls_arguments() {
    let definition = indoc! {"
        pub def choose(A, Result: A => Type, f: (x: A) => Result(x), v: A, c: Bool) => j::Output requires j: Join({Result(v), {Int where _ == 0}}):
            f(v) if c else 0
        def increment(x: Int) => {Int where _ == x + 1}:
            x ^+ 1
    "};
    let calls = indoc! {"
        a: {Int where _ == 0 or _ == 6} = choose(increment, 5, True)
        b: {Int where _ == 0 or _ == 8} = choose(increment, 7, True)
        a + b
    "};
    check_scalar(&format!("{definition}{calls}"), Value::int(14));
    let annotation = printed_annotation(definition, "choose");
    assert!(
        annotation.contains("=> j::Output requires j: Join({Result(v),"),
        "{annotation}"
    );
    let written = indoc::formatdoc! {r#"
        {definition}
        pub written: {annotation} = \f, v, c -> f(v) if c else 0
        written(increment, 5, True)
    "#};
    check_scalar(&written, Value::int(6));
    let alias = indoc::formatdoc! {"
        {definition}
        pub written: {annotation} = choose
        written(increment, 7, True)
    "};
    check_scalar(&alias, Value::int(8));
    let incompatible = indoc! {"
        def as_string(s: String) => String:
            s
        choose(as_string, \"no integer join\", False)
    "};
    check_compile_error(&format!("{definition}{incompatible}"), "no common type");
}

#[test]
fn a_requirement_checks_the_type_of_its_index_argument() {
    check_compile_error(
        indoc! {"
            def invalid(A, Result: A => Type, f: (x: A) => Result(x), v: String) => Int requires Join({Result(v), Int}):
                0
            0
        "},
        "ranges over `String`, and `Result` is a family over `A`",
    );
}

#[test]
fn a_join_with_discarded_output_still_checks_the_alternatives() {
    let definition = indoc! {"
        pub def discard(flag: Bool, a, b) => Int:
            ignored = a if flag else b
            0
    "};
    let annotation = printed_annotation(definition, "discard");
    assert!(annotation.contains("requires Join({"), "{annotation}");
    assert!(!annotation.contains("::Output"), "{annotation}");
    let written = format!("{definition}pub written: {annotation} = discard\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(&format!("{written}written(True, 2, 3)"), Value::int(0));
    check_compile_error(
        &format!("{written}written(True, 2, \"other\")"),
        "Conflicting Types",
    );
}

#[test]
fn a_shared_element_bound_supplies_the_join_of_concatenated_collections() {
    let definition = indoc! {"
        pub def total(a, b):
            sum(a ++ b)
    "};
    let annotation = printed_annotation(definition, "total");
    assert_eq!(annotation, "(_ |=> Int, _ |=> Int) => Int");
    let written = format!("{definition}pub written: {annotation} = total\n");
    for name in ["total", "written"] {
        check_scalar(&format!("{written}{name}([1, 2], box([3]))"), Value::int(6));
        check_compile_error(
            &format!("{written}{name}([1, 2], [\"three\"])"),
            "expected Int, found String",
        );
    }
}

#[test]
fn a_join_with_a_stated_upper_alternative_needs_no_requirement() {
    let definition = indoc! {"
        pub def discard(A, B, flag: Bool, a: A, b: B) => Int requires A <: B:
            ignored = a if flag else b
            0
    "};
    let annotation = printed_annotation(definition, "discard");
    assert!(annotation.contains("requires A <: B"), "{annotation}");
    assert!(!annotation.contains("Join("), "{annotation}");
    let written = format!("{definition}pub written: {annotation} = discard\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    check_scalar(&format!("{written}written(True, 2, 3)"), Value::int(0));
}

#[test]
fn a_written_join_with_discarded_output_checks_its_alternatives() {
    let definition = indoc! {"
        def discard(A, B, flag: Bool, a: A, b: B) => Int requires Join({A, B}):
            ignored = a if flag else b
            0
    "};
    check_scalar(&format!("{definition}discard(True, 2, 3)"), Value::int(0));
    check_compile_error(
        &format!("{definition}discard(True, 2, \"other\")"),
        "Conflicting Types",
    );
}

#[test]
fn a_join_checks_shared_fields_outside_its_output_bound() {
    let definition = indoc! {"
        def take_x(A, B, flag: Bool, a: A, b: B) => {x: Int} requires j: Join({A, B}), j::Output <: {x: Int}:
            a if flag else b
    "};
    check_scalar(
        &format!("{definition}take_x(True, (x=1, y=2), (x=2, y=3)).x"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{definition}take_x(True, (x=1, y=2), (x=2, y=\"bad\")).x"),
        "Conflicting Types: Int | String",
    );
}

#[test]
fn another_argument_cannot_widen_a_join_output() {
    let definition = indoc! {"
        def choose(A, B, flag: Bool, a: A, b: B, also: j::Output) => j::Output requires j: Join({A, B}):
            a if flag else b
    "};
    check_scalar(
        &format!("{definition}choose(True, (x=1, y=2), (x=2, y=3), (x=3, y=4)).y"),
        Value::int(2),
    );
    check_compile_error(
        &format!("{definition}choose(True, (x=1, y=2), (x=2, y=3), (x=4))"),
        "field",
    );
}

#[test]
fn a_list_contract_requires_one_join_of_all_its_elements() {
    let definition = indoc! {"
        pub def list(a, b, c):
            [a, b, c]
    "};
    let annotation = printed_annotation(definition, "list");
    let (_, tail) = annotation.split_once("Join({").expect("the list's join");
    let (alternatives, tail) = tail.split_once("})").expect("a tuple of alternatives");
    assert_eq!(alternatives.split(", ").count(), 3, "{annotation}");
    assert!(!tail.contains("Join("), "{annotation}");
    check_scalar(
        &format!("{definition}sum([v.x for v in list((x=1, y=2), (x=2, y=\"bad\"), (x=3))])"),
        Value::int(6),
    );
}

#[test]
fn the_contract_of_a_nested_identity_round_trips() {
    let definition = indoc! {"
        pub def outer(x):
            def inner(U, y: U) => U:
                y
            inner(x)
    "};
    let annotation = printed_annotation(definition, "outer");
    let source = indoc::formatdoc! {r#"
        {definition}
        pub written: {annotation} = outer
        written(1) == 1 and written("hello") == "hello"
    "#};
    check_scalar(&source, Value::Bool(true));
}

#[test]
fn a_dependent_lookup_contract_round_trips_across_distinct_ranges() {
    let definition = indoc! {"
        pub def read(K, V: K => Type, xs: FullMap(K, V), key: K):
            xs[key]!
    "};
    let annotation = printed_annotation(definition, "read");
    let source = format!("{definition}pub written: {annotation} = read\n");
    assert_eq!(printed_annotation(&source, "written"), annotation);
    check_scalar(
        &format!(
            "{source}read([4, 5, 6], int_to_uint(1)) + 10 * written([7, 8, 9, 10], int_to_uint(2))"
        ),
        Value::int(95),
    );
    check_compile_error(
        &format!("{source}written([7, 8, 9, 10], int_to_uint(4))"),
        "Type mismatch for this call",
    );
}

#[test]
fn a_quantified_annotation_keeps_an_earlier_binder_in_scope() {
    let definition = indoc! {"
        pub def check(V: Int => Type, xs: (k: Int) |=> V(k)) => Int requires forall (key: Int, value: {Int where _ == key}) Equatable(V(value), V(value)):
            0
    "};
    let annotation = printed_annotation(definition, "check");
    let source = format!("{definition}pub written: {annotation} = check\n");
    assert_eq!(printed_annotation(&source, "written"), annotation);
}

#[rstest]
#[case::unused("1", 2)]
#[case::counting("sum([1 for _ in xs])", 3)]
fn a_contract_omits_a_trait_member_with_its_declared_bound(
    #[case] body: &str,
    #[case] expected: i64,
) {
    let definition = indoc::formatdoc! {"
        pub def constant(C, xs: C) => Int requires Iterable(C):
            {body}
    "};
    let annotation = printed_annotation(&definition, "constant");
    assert_eq!(annotation, "forall (C) C => Int requires Iterable(C)");
    let source = format!("{definition}pub written: {annotation} = constant\n");
    assert_eq!(printed_annotation(&source, "written"), annotation);
    check_scalar(
        &format!("{source}constant([1, 2]) + written(box([\"a\"]))"),
        Value::int(expected),
    );
    check_compile_error(&format!("{source}constant(7)"), "Iterable");
}

#[test]
fn an_inferred_requirement_uses_its_traits_declared_bound() {
    let definition = indoc! {"
        pub trait Shape(C):
            Item <: Int
            def item(c: C) => Item

        pub type Wrapped(T) = T
        instance forall (T) Shape(Wrapped(T)):
            Item = T
            def item(c):
                c.extract()

        pub def read(x):
            summon(Shape(_))::item(x)

        pub def unused(x):
            value = summon(Shape(_))::item(x)
            1
    "};
    let annotation = printed_annotation(definition, "read");
    assert_eq!(
        annotation,
        "forall (T1) T1 => r::Item requires r: Shape(T1)"
    );
    assert_eq!(
        printed_annotation(definition, "unused"),
        "forall (T1) T1 => {Int where _ == 1} requires Shape(T1)"
    );
    check_scalar(&format!("{definition}read(Wrapped::new(3))"), Value::int(3));
    check_compile_error(
        &format!("{definition}read(Wrapped::new(\"wrong\"))"),
        "expected Int, found String",
    );
}

#[test]
fn an_inferred_requirement_uses_its_traits_declared_collection_bound() {
    let definition = indoc! {"
        pub trait Give(C):
            Rows <: _ |=> _
            def rows(c: C) => Rows

        pub type Numbers = List(Int)
        instance Give(Numbers):
            Rows = List(Int)
            def rows(c):
                c.extract()

        pub type Words = List(String)
        instance Give(Words):
            Rows = List(String)
            def rows(c):
                c.extract()

        pub def discard(x):
            rows = summon(Give(_))::rows(x)
            1

        pub def returned(x):
            summon(Give(_))::rows(x)

        pub def only_numbers(x):
            rows: _ |=> Int = summon(Give(_))::rows(x)
            1

        pub def total(x):
            sum(summon(Give(_))::rows(x))
    "};
    let discarded = printed_annotation(definition, "discard");
    assert_eq!(
        discarded,
        "forall (T1) T1 => {Int where _ == 1} requires Give(T1)"
    );
    let returned = printed_annotation(definition, "returned");
    assert_eq!(returned, "forall (T1) T1 => r::Rows requires r: Give(T1)");
    let total = printed_annotation(definition, "total");
    assert_eq!(
        total,
        "forall (T1) T1 => Int requires r: Give(T1), r::Rows <: _ |=> Int"
    );
    let source = format!(
        "{definition}written_discard: {discarded} = discard\nwritten_returned: {returned} = returned\npub written_total: {total} = total\n"
    );
    assert_eq!(printed_annotation(&source, "written_total"), total);
    check_scalar(
        &format!(
            "{source}written_discard(Words::new(box([\"hi\"]))) + sum(written_returned(Numbers::new(box([2, 3]))))"
        ),
        Value::int(6),
    );
    check_scalar(
        &format!("{source}only_numbers(Numbers::new(box([2, 3])))"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{source}only_numbers(Words::new(box([\"hi\"])))"),
        "expected Int, found String",
    );
    check_scalar(
        &format!(
            "{source}total(Numbers::new(box([2, 3]))) + written_total(Numbers::new(box([2, 3])))"
        ),
        Value::int(10),
    );
    for name in ["total", "written_total"] {
        check_compile_error(
            &format!("{source}{name}(Words::new(box([\"hi\"])))"),
            "expected Int, found String",
        );
    }
}

#[test]
fn a_trait_member_uses_its_declared_function_bound_and_capabilities() {
    let definition = indoc! {"
        pub trait Converter(T):
            Convert <: _ => _ causes Raise(Int)
            def converter(x: T) => Convert

        def fail(i: Int) => Int causes Raise(Int):
            raise i

        pub type Number = Int
        instance Converter(Number):
            Convert = Int => Int causes Raise(Int)
            def converter(x):
                fail

        pub type Text = String
        instance Converter(Text):
            Convert = String => String
            def converter(x):
                \\s: String -> s

        pub type Plain = Int
        instance Converter(Plain):
            Convert = Int => Int
            def converter(x):
                \\i: Int -> i

        pub def discard(x):
            convert = summon(Converter(_))::converter(x)
            1

        pub def returned(x):
            summon(Converter(_))::converter(x)

        def pure_int(f: (Int => Int)) => Int:
            f(3)

        def only_pure(x):
            pure_int(summon(Converter(_))::converter(x))
    "};
    let discard = printed_annotation(definition, "discard");
    assert!(discard.ends_with("requires Converter(T1)"), "{discard}");
    let returned = printed_annotation(definition, "returned");
    assert!(
        returned.ends_with("=> r::Convert requires r: Converter(T1)"),
        "{returned}"
    );
    let source = format!(
        "{definition}\npub written_discard: {discard} = discard\npub written_returned: {returned} = returned\n",
    );
    assert_eq!(printed_annotation(&source, "written_returned"), returned);
    let calls = indoc! {"
        convert = written_returned(Number::new(1))
        value = try:
                    convert(7)
                except Int as raised:
                    raised
        written_discard(Text::new(\"x\")) + value
    "};
    check_scalar(&format!("{source}{calls}"), Value::int(8));
    check_scalar(&format!("{source}only_pure(Plain::new(1))"), Value::int(3));
    check_compile_error(
        &format!("{source}only_pure(Number::new(1))"),
        "which the function type it must have does not state",
    );
}

#[test]
fn a_contract_keeps_a_trait_member_with_a_stronger_bound() {
    let definition = indoc! {"
        pub def constant(C, xs: C) => Int requires r: Iterable(C), r::Elements <: _ |=> Int:
            1
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(definition, &[]))
        .expect("the stronger bound has a valid instance");
    assert!(interface.contains("Elements"), "{interface}");
    check_scalar(&format!("{definition}constant([1, 2])"), Value::int(1));
    check_compile_error(&format!("{definition}constant([\"a\"])"), "Int");
}

#[test]
fn a_requirement_checks_its_traits_bound_without_exporting_the_member() {
    let definition = indoc! {"
        pub trait Shape(C):
            Item <: Int

        pub type Wrapped(T) = T
        instance forall (T) Shape(Wrapped(T)):
            Item = T

        pub def constant(C, xs: C) => Int requires Shape(C):
            1
    "};
    assert_eq!(
        printed_annotation(definition, "constant"),
        "forall (C) C => Int requires Shape(C)"
    );
    check_scalar(
        &format!("{definition}constant(Wrapped::new(3))"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{definition}constant(Wrapped::new(\"wrong\"))"),
        "expected Int, found String",
    );
}

#[test]
fn a_requirement_checks_a_bound_that_names_another_associated_type() {
    let definition = indoc! {"
        pub trait Carries(C):
            Limit
            Item <: Limit

        pub type Pair(A, B) = {A, B}
        instance forall (A, B) Carries(Pair(A, B)):
            Limit = A
            Item = B

        pub def constant(C, xs: C) => Int requires Carries(C):
            1
    "};
    assert_eq!(
        printed_annotation(definition, "constant"),
        "forall (C) C => Int requires Carries(C)"
    );
    check_scalar(
        &format!("{definition}constant(Pair::new((1, 2)))"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{definition}constant(Pair::new((1, \"wrong\")))"),
        "expected Int, found String",
    );
    let unused = indoc! {"
        def unused():
            constant(Pair::new((1, \"wrong\")))
        0
    "};
    check_compile_error(
        &format!("{definition}{unused}"),
        "expected Int, found String",
    );
}

#[test]
fn an_inferred_associated_effect_is_the_same_after_reannotation() {
    let definition = indoc! {"
        pub type Pure = Int
        pub trait Take(T):
            Writes <: Effect
            def take(t: T) => Int causes Writes
        instance Take(Pure):
            def take(t):
                t.extract()
        pub def inferred(a):
            summon(Take(_))::take(a)
    "};
    let annotation = printed_annotation(definition, "inferred");
    assert!(annotation.ends_with("causes r::Writes"), "{annotation}");
    let source = format!("{definition}pub written: {annotation} = inferred\n");
    assert_eq!(printed_annotation(&source, "written"), annotation);
    check_scalar(&format!("{source}written(Pure::new(4))"), Value::int(4));
}

#[test]
fn a_reexported_annotation_keeps_its_declared_exception() {
    let definition = "pub checked: forall (T) T => Int causes Raise(Int) = \\x -> 0\n";
    let annotation = printed_annotation(definition, "checked");
    let source = format!("{definition}pub written: {annotation} = checked\n");
    assert!(annotation.contains("causes Raise(Int)"), "{annotation}");
    assert_eq!(printed_annotation(&source, "written"), annotation);
    check_compile_error(
        &format!("{source}def pure() => Int causes nothing:\n    written(1)\npure()"),
        "this has `Raise(",
    );
}

#[test]
fn an_unused_annotation_must_prove_its_result_through_the_trait_requirements() {
    let annotation = indoc! {"
        pub wrong: forall (A, B) A => Bool requires r1: Addable(B, B), r1::Output <: Int, r2: Addable(B, A), r2::Output <: Int, A <: B, Int <: B = outer
    "};
    let expected = printed_annotation(NESTED_ADD, "outer");
    let code = format!(
        indoc! {"
            {}
            {}
        "},
        NESTED_ADD, annotation
    );
    // Both additions are justified, including the first result flowing to B
    // through Int. It is the annotated result alone that fails.
    let valid = code
        .replace("wrong:", "valid:")
        .replace("=> Bool", "=> Int");
    printed_annotation(&valid, "valid");
    let errors = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .expect_err("the requirements cannot give this use a Bool result");
    assert!(
        errors.errors.iter().any(|e| {
            let message = e.message();
            message.contains("Annotation mismatch")
                && message.contains(&format!("inferred as {expected}"))
                && message.contains("expected Bool, found Int")
        }),
        "{errors:?}"
    );
}

#[test]
fn named_requirements_can_supply_different_types_at_related_operands() {
    check_scalar(
        indoc! {r#"
            pub def explicit(A, B, C, D, x: A) => D requires r1: Addable(B, B), r1::Output <: C, r2: Addable(B, A), r2::Output <: D, A <: B, C <: B:
                y: B = r1::add(x, x)
                r2::add(y, x)
            explicit("a") == "aaa" and explicit(1) == 3
        "#},
        Value::Bool(true),
    );
}

#[rstest]
#[case::inferred(false)]
#[case::printed(true)]
fn a_written_copy_of_the_inferred_contract_checks_the_same_calls(#[case] printed: bool) {
    let binding = if printed {
        format!("q: {} = outer\n", printed_annotation(NESTED_ADD, "outer"))
    } else {
        "q = outer\n".to_owned()
    };
    let alias = format!("{NESTED_ADD}\n{binding}");
    check_scalar(
        &format!(r#"{alias}q("a") == "aaa" and q(1) == 3"#),
        Value::Bool(true),
    );
    check_compile_error(&format!("{alias}q(True)"), "No Addable instance");
}

#[test]
fn an_exact_proof_must_match_both_operands() {
    for (other, result) in [("Int, A", "p"), ("Int, Int", "q")] {
        let source = indoc::formatdoc! {"
            pub def add(A, T, y: A) => {result}::Output requires p: Addable({other}), q: Addable(T, A), Int <: T:
                0 + y
        "};
        printed_annotation(&source, "add");
    }
    check_compile_error(
        indoc! {"
            pub def bad(T, x: T) => String requires p: Addable(T, Int), Int <: T:
                0 + 1
            0
        "},
        "expected String, found Int",
    );
}

#[test]
fn competing_widenings_cannot_supply_an_arbitrary_result() {
    for proofs in [
        "p: Addable(T, A), q: Addable(U, A)",
        "q: Addable(U, A), p: Addable(T, A)",
    ] {
        let source = indoc::formatdoc! {"
            pub def bad(A, T, U, y: A) => String requires {proofs}, Int <: T, Int <: U:
                0 + y
            0
        "};
        check_compile_error(&source, "disagree on Addable::Output");
    }
}

#[test]
fn widening_compares_the_whole_operand_type() {
    let definition = indoc! {"
        type Wrap(P) = P
        pub def add(A, T, x: Wrap(Int), y: A) => T requires p: Addable(T, A), p::Output <: T, Wrap(Int) <: T:
            x + y
    "};
    printed_annotation(definition, "add");
    let wrong = definition.replace("Wrap(Int) <: T", "Wrap(String) <: T");
    check_compile_error(&format!("{wrong}0"), "No Addable instance");
    let product = indoc! {"
        pub def same(A, T, x: {Int, Int}, y: A) => Bool requires Equatable(T, A), {Int, Int} <: T:
            x == y
    "};
    printed_annotation(product, "same");
}

#[test]
fn a_trait_operand_must_meet_the_whole_lower_bound() {
    for bound in ["String <: T", "{Int where _ == 7} <: T"] {
        let source = indoc::formatdoc! {"
            pub def bad(A, T, x: Int, y: A) => T requires p: Addable(T, A), p::Output <: T, {bound}:
                x + y
            0
        "};
        check_compile_error(&source, "No requirement states");
    }
}

#[test]
fn overlapping_requirements_do_not_hide_a_missing_result_bound() {
    let source = format!(
        "{NESTED_ADD}\n\
         pub q: forall (A, B) A => r::Output requires r1: Addable(B, B), r: Addable(B, A), A <: B = outer\n\
         0\n"
    );
    check_compile_error(&source, "Annotation mismatch");
}

#[rstest]
#[case::inferred(false)]
#[case::printed(true)]
fn a_written_copy_of_a_callback_contract_keeps_its_result_bound(#[case] printed: bool) {
    let source = indoc! {"
        def ap(f, v, c: Bool):
            f(f(v)) if c else 0
        pub q = ap
        def one(x: Int):
            1
    "};
    let (binding, name) = if printed {
        (
            format!("written: {} = q\n", printed_annotation(source, "q")),
            "written",
        )
    } else {
        (String::new(), "q")
    };
    let call = format!("{name}(one, 999, True)");
    check_scalar(
        &format!("{source}{binding}z: {{Int where _ <= 1}} = {call}\nz"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{source}{binding}z: {{Int where _ <= 0}} = {call}\nz"),
        "Annotation mismatch",
    );
}

#[test]
fn an_inferred_collection_consumer_round_trips() {
    let definition = indoc! {"
        pub def total(xs):
            sum(xs)
    "};
    let annotation = printed_annotation(definition, "total");
    assert_eq!(annotation, "(_ |=> Int) => Int");
    for (binding, name) in [
        (String::new(), "total"),
        (format!("written: {annotation} = total\n"), "written"),
    ] {
        let calls = indoc::formatdoc! {"
            x = {name}([1, 2, 3])
            y = {name}(box([4, 5]))
            x + y
        "};
        check_scalar(&format!("{definition}{binding}{calls}"), Value::int(15));
        check_compile_error(
            &format!(
                "{definition}{binding}def identity(x: Int) => Int:\n    x\n{name}(identity)\n"
            ),
            "a compute function ⇒ and a data collection",
        );
    }
}

#[test]
fn an_inferred_iterable_count_round_trips_without_an_element_type() {
    let definition = indoc! {"
        pub def count(groups):
            sum([1 for grp in groups])
    "};
    let annotation = printed_annotation(definition, "count");
    assert_eq!(annotation, "forall (T1) T1 => Int requires Iterable(T1)");
    let written = format!("{definition}pub written: {annotation} = count\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    let calls = indoc! {"
        a = written([1, 2, 3])
        b = written(groupby([1, 2, 3], \\x -> x > 1))
        c = written(box([box([1, 2]), box([3])]))
        a + b + c
    "};
    check_scalar(&format!("{written}{calls}"), Value::int(7));
    check_compile_error(&format!("{written}written(1)"), "No Iterable instance");
}

#[test]
fn a_codomain_requirement_round_trips() {
    let body = "sum([sum([x for x in grp]) for grp in groups])";
    let definition = indoc::formatdoc! {"
        pub def total(C, groups: C) => Int requires r: Iterable(C), forall (G: Codomain(r::Elements)) (s: Iterable(G), s::Elements <: _ |=> Int):
            {body}
    "};
    let annotation = printed_annotation(&definition, "total");
    assert!(annotation.contains("forall (G: Codomain(r::Elements))"));
    let requires = annotation
        .strip_prefix("forall (C) C => Int requires ")
        .unwrap();
    let restored = indoc::formatdoc! {"
        pub def restored(C, groups: C) => Int requires {requires}:
            {body}
    "};
    assert_eq!(printed_annotation(&restored, "restored"), annotation);

    let collections = indoc! {r"
        type Bag = List(Int)
        instance Iterable(Bag):
            Elements = List(Int)
            def elements(bag):
                bag.extract()
    "};
    let written = format!(
        "{collections}{definition}pub written: {annotation} = total\npub renamed: {annotation} = written\n"
    );
    let calls = indoc! {r"
        written(groupby([1, 2, 3], \x -> x > 1)) + renamed(box([box([1, 2]), box([3])])) + renamed(box([Bag::new(box([1, 2, 3]))]))
    "};
    check_scalar(&format!("{written}{calls}"), Value::int(18));
    assert_eq!(printed_annotation(&written, "written"), annotation);
    assert_eq!(printed_annotation(&written, "renamed"), annotation);

    let narrower = annotation.replace("_ |=> Int", "_ |=> {Int where _ >= 0}");
    let narrowed = format!("{definition}nonnegative: {narrower} = total\n");
    check_scalar(
        &format!("{narrowed}nonnegative(box([box([1])]))"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{narrowed}nonnegative(box([box([-1])]))"),
        "type inference error",
    );
}

#[test]
fn an_inferred_codomain_survives_forwarding_and_replay() {
    let definition = indoc! {r"
        type Bag = List(Int)
        instance Iterable(Bag):
            Elements = List(Int)
            def elements(bag):
                bag.extract()
        pub def total(groups):
            sum([sum([x for x in grp]) for grp in groups])
        pub def forwarded(groups):
            total(groups)
    "};
    let calls = indoc! {r"
        forwarded(groupby([1, 2, 3], \x -> x > 1)) + forwarded(box([box([1, 2]), box([3])])) + forwarded(box([Bag::new(box([1, 2, 3]))]))
    "};
    check_scalar(&format!("{definition}{calls}"), Value::int(18));
    let annotation = printed_annotation(definition, "forwarded");
    assert!(annotation.contains("Codomain("), "{annotation}");
    assert_eq!(annotation, printed_annotation(definition, "total"));
    let written = format!("{definition}written: {annotation} = forwarded\n");
    check_scalar(
        &format!("{written}{}", calls.replace("forwarded", "written")),
        Value::int(18),
    );
}

#[test]
fn a_literal_collection_contract_round_trips_with_its_element_bounds() {
    let definition = indoc! {"
        pub def values(k: Int):
            [1, 2]
    "};
    let annotation = printed_annotation(definition, "values");
    check_scalar(
        &format!("{definition}written: {annotation} = values\nsum(written(0))\n"),
        Value::int(3),
    );
}

#[rstest]
#[case::fixed_key(
    "K, groups: (k: K) |=> (_ |=> Int)",
    " => Int",
    "sum([1 for grp in groups])",
    "forall (K) (K |=> _ |=> Int) => Int",
    "counted([box([1]), box([2, 3])])",
    2
)]
#[case::open_key(
    "groups: (k: _) |=> (_ |=> Int)",
    " => Int",
    "sum([1 for grp in groups])",
    "(_ |=> _ |=> Int) => Int",
    r"counted(groupby([1, 2, 3], \x -> x > 1)) + counted(box([box([1, 2]), box([3])]))",
    4
)]
#[case::grouped_sum(
    "groups: (k: _) |=> (_ |=> Int)",
    " => Int",
    "sum([sum([x for x in grp]) for grp in groups])",
    "(_ |=> _ |=> Int) => Int",
    r"counted(groupby([1, 2, 3], \x -> x > 1)) + counted(box([box([1, 2]), box([3])]))",
    12
)]
#[case::grouped_sum_with_inferred_result(
    "groups: (k: _) |=> (_ |=> Int)",
    "",
    "sum([sum([x for x in grp]) for grp in groups])",
    "(_ |=> _ |=> Int) => Int",
    r"counted(groupby([1, 2, 3], \x -> x > 1)) + counted(box([box([1, 2]), box([3])]))",
    12
)]
fn a_nested_collection_domain_round_trips_under_its_key(
    #[case] parameters: &str,
    #[case] result: &str,
    #[case] body: &str,
    #[case] expected_type: &str,
    #[case] calls: &str,
    #[case] expected_count: i64,
) {
    let definition = indoc::formatdoc! {"
        pub def aggregate_groups({parameters}){result}:
            {body}
    "};
    let annotation = printed_annotation(&definition, "aggregate_groups");
    assert_eq!(annotation, expected_type);
    let program = indoc::formatdoc! {"
        {definition}
        counted: {annotation} = aggregate_groups
        {calls}
    "};
    check_scalar(&program, Value::int(expected_count));
    check_compile_error(
        &format!("{definition}\ncounted: {annotation} = aggregate_groups\ncounted([[\"wrong\"]])"),
        "Type mismatch for this call: expected Int, found String",
    );
}

/// The caller supplies a collection and a key of that value. The result keeps the type
/// at the supplied key, even across an intervening call or a written copy of the scheme.
#[rstest]
#[case::inferred("def read(g, k):")]
#[case::declared("def read(G, K, g: G, k: K) => Element(g, k):")]
#[case::bounded("def read(g, k) => Int:")]
#[case::declared_bound("def read(G, K, g: G, k: K) => Int requires Element(g, k) <: Int:")]
fn an_element_contract_checks_the_callers_key(#[case] header: &str) {
    let definition = indoc::formatdoc! {"
        pub {header}
            g[k]!
    "};
    let annotation = printed_annotation(&definition, "read");
    let source = indoc::formatdoc! {"
        {definition}alias: {annotation} = read
        def forwarded(xs, i):
            read(xs, i)
    "};
    for name in ["read", "alias", "forwarded"] {
        let calls = indoc::formatdoc! {"
            {source}{name}([4, 5], int_to_uint(1)) + {name}([1, 2, 3], int_to_uint(0))
        "};
        check_scalar(&calls, Value::int(6));
        let discarded = indoc::formatdoc! {"
            {source}unused = {name}([5], int_to_uint(1))
            0
        "};
        check_compile_error(&discarded, "Type mismatch");
    }
}

#[test]
fn a_lookup_bound_is_checked_even_if_the_body_returns_a_constant() {
    let definition = indoc! {"
        def fixed(G, K, g: G, k: K) => Int requires Element(g, k) <: Int:
            0
    "};
    check_scalar(
        &format!("{definition}fixed([2, 3], int_to_uint(1))"),
        Value::int(0),
    );
    check_compile_error(
        &format!(r#"{definition}fixed(["wrong"], int_to_uint(0))"#),
        "expected Int, found String",
    );
    check_compile_error(
        &format!("{definition}fixed([1], int_to_uint(1))"),
        "Type mismatch",
    );
}

#[test]
fn an_unused_lookup_still_requires_a_key_of_the_collection() {
    let definition = indoc! {"
        pub def discard(g, k):
            unused = g[k]!
            5
    "};
    let annotation = printed_annotation(definition, "discard");
    assert_eq!(
        annotation,
        "forall (T1) (g: T1, Keys(g)) => {Int where _ == 5}"
    );
    check_scalar(
        &format!("{definition}discard([4, 5], int_to_uint(1))"),
        Value::int(5),
    );
    check_compile_error(&format!("{definition}discard(0, 1)"), "expected Keys(0)");
}

#[rstest]
#[case::key("g[0]!")]
#[case::collection("h[k]!")]
fn a_lookup_bound_is_local_to_both_arguments(#[case] body: &str) {
    check_compile_error(
        &indoc::formatdoc! {"
            def read(G, K, g: G, h: G, k: K) => Int requires Element(g, k) <: Int:
                {body}
            0
        "},
        "Annotation mismatch",
    );
}

#[rstest]
#[case::result("def read(g, k):", "forall (T1, T2) (g: T1, k: T2) => Element(g, k)")]
#[case::bound(
    "def read(g, k) => Int:",
    "forall (T1, T2) (g: T1, k: T2) => Int requires Element(g, k) <: Int"
)]
fn an_element_contract_mentions_only_the_requested_key(
    #[case] header: &str,
    #[case] expected: &str,
) {
    let definition = indoc::formatdoc! {"
        pub {header}
            g[k]!
    "};
    assert_eq!(printed_annotation(&definition, "read"), expected);
}

#[rstest]
#[case::inferred("def first(g) => Int:")]
#[case::declared("def first(G, g: G) => Int requires Element(g, 0) <: Int:")]
fn a_literal_element_bound_accepts_a_larger_key_domain(#[case] header: &str) {
    let definition = indoc::formatdoc! {"
        pub {header}
            g[0]!
    "};
    let annotation = printed_annotation(&definition, "first");
    let source = indoc::formatdoc! {"
        {definition}alias: {annotation} = first
        def apply_first(m: FullMap(Int, Int)):
            alias(m)
        5
    "};
    check_scalar(&source, Value::int(5));
    check_compile_error(
        &source.replace("Int, Int", "Int, String"),
        "expected Int, found String",
    );
    check_compile_error(
        &source.replace("Int, Int", "String, Int"),
        "expected String",
    );
}

#[test]
fn an_element_type_survives_a_declared_wrapper_and_a_product() {
    let source = indoc! {"
        def read(g, k):
            g[k]!
        def wrapper(G, K, g: G, k: K) => Element(g, k):
            read(g, k)
        def pair(g, k):
            (g[k]!, 1)
        wrapper([2, 3], int_to_uint(0)) + pair([4, 5], int_to_uint(1)).0
    "};
    check_scalar(source, Value::int(7));
}

#[rstest]
#[case::missing_collection("Element(other, k)", "other")]
#[case::missing_key("Element(g, other)", "other")]
fn an_element_type_requires_binders_in_scope(#[case] result: &str, #[case] missing: &str) {
    check_compile_error(
        &indoc::formatdoc! {"
            def read(G, K, g: G, k: K) => {result}:
                g[k]!
            0
        "},
        &format!("`{missing}` is not a binder in scope for `Element`"),
    );
}

#[test]
fn a_lookup_bound_on_a_key_does_not_determine_a_sibling_keys_result() {
    check_compile_error(
        indoc! {"
            def read(G, K, g: G, k: K, other: K) => Int requires Element(g, k) <: Int:
                g[other]!
            0
        "},
        "Annotation mismatch",
    );
}

#[rstest]
#[case::inferred("def combine(g, k, j):")]
#[case::written(
    "def combine(G, K, J, g: G, k: K, j: J) => r::Output requires r: Addable(Element(g, k), Element(g, j)):"
)]
fn a_requirement_can_read_two_elements(#[case] header: &str) {
    let definition = indoc::formatdoc! {"
        pub {header}
            g[k]! + g[j]!
    "};
    let annotation = printed_annotation(&definition, "combine");
    assert!(
        annotation.ends_with("=> r::Output requires r: Addable(Element(g, k), Element(g, j))"),
        "{annotation}"
    );
    let program = indoc::formatdoc! {"
        {definition}written: {annotation} = combine
        alias = combine
        def forwarded(xs, i, j):
            combine(xs, i, j)
    "};
    for name in ["combine", "written", "alias", "forwarded"] {
        let call = format!("{program}{name}([4, 5], int_to_uint(0), int_to_uint(1))");
        check_scalar(&call, Value::int(9));
        check_compile_error(
            &call.replace("int_to_uint(1)", "int_to_uint(2)"),
            "Type mismatch",
        );
    }
}

#[test]
fn a_trait_requirement_checks_the_whole_key_type_even_if_unused() {
    let definition = indoc! {"
        def fixed(G, K, g: G, k: K, other: K) => Int requires Equatable(Element(g, k), Element(g, k)):
            9
    "};
    check_scalar(
        &format!("{definition}fixed([4, 5], int_to_uint(0), int_to_uint(1))"),
        Value::int(9),
    );
    check_compile_error(
        &format!("{definition}fixed([4, 5], int_to_uint(0), int_to_uint(2))"),
        "Type mismatch",
    );
}

#[test]
fn a_trait_requirement_cannot_supply_a_different_key_type() {
    check_compile_error(
        indoc! {"
            def compare(g, k, j):
                g[k]! == g[j]!
            alias: forall (G, K, J) (xs: G, i: K, j: J) => Bool requires Equatable(Element(xs, i), Element(xs, i)) = compare
            0
        "},
        "Type mismatch",
    );
}

#[rstest]
#[case::compare(
    "g[k]! == g[j]!",
    "Bool requires Equatable(Element(g, k), Element(g, j))",
    Value::Bool(false)
)]
#[case::repeated(
    "g[k]! + g[k]!",
    "r::Output requires r: Addable(Element(g, k), Element(g, k))",
    Value::int(8)
)]
#[case::constant(
    "g[k]! + 1",
    "r::Output requires r: Addable(Element(g, k), {Int where _ == 1})",
    Value::int(5)
)]
#[case::unary("-g[k]!", "r::Output requires r: Negatable(Element(g, k))", Value::int(-4))]
fn a_trait_requirement_preserves_lookup_arguments(
    #[case] body: &str,
    #[case] result: &str,
    #[case] expected: Value,
) {
    let definition = indoc::formatdoc! {"
        pub def combine(g, k, j):
            {body}
    "};
    let annotation = printed_annotation(&definition, "combine");
    assert_eq!(
        annotation,
        format!("forall (T1, T2, T3) (g: T1, k: T2, j: T3) => {result}")
    );
    let program = indoc::formatdoc! {"
        {definition}alias: {annotation} = combine
        alias([4, 5], int_to_uint(0), int_to_uint(1))
    "};
    check_scalar(&program, expected);
}

#[test]
fn a_trait_requirement_uses_the_instances_output_for_the_supplied_element() {
    let source = indoc! {"
        pub def increment(g, k):
            g[k]! + 1
    "};
    let annotation = printed_annotation(source, "increment");
    let program = indoc::formatdoc! {"
        type Count = Int
        instance Addable(Count, Int):
            Output = Count
            def add(x, other):
                Count::new(x.extract() + other)
        {source}written: {annotation} = increment
        a = written([Count::new(4)], int_to_uint(0))
        b = written([5], int_to_uint(0))
        a.extract() + b
    "};
    check_scalar(&program, Value::int(11));
}

#[test]
fn a_join_requirement_can_read_two_elements() {
    let definition = indoc! {"
        pub def choose(g, k, j, first: Bool):
            g[k]! if first else g[j]!
    "};
    let annotation = printed_annotation(definition, "choose");
    assert_eq!(
        annotation,
        "forall (T1, T2, T3) (g: T1, k: T2, j: T3, first: Bool) => r::Output requires r: Join({Element(g, k), Element(g, j)})"
    );
    let program = indoc::formatdoc! {"
        {definition}alias: {annotation} = choose
        alias([4, 5], int_to_uint(0), int_to_uint(1), False)
    "};
    check_scalar(&program, Value::int(5));
    check_compile_error(
        &program.replace("int_to_uint(1)", "int_to_uint(2)"),
        "Type mismatch",
    );
}

#[rstest]
#[case::two("g[k]! + g[j]!", 1, 9)]
#[case::same_value("g[k]! + g[j]!", 0, 8)]
#[case::same_parameter("g[k]! + g[k]!", 1, 8)]
#[case::one("g[k]! + 1", 1, 5)]
fn element_lookups_share_the_collections_domain(
    #[case] body: &str,
    #[case] second: i64,
    #[case] expected: i64,
) {
    let definition = indoc::formatdoc! {"
        def read(g, k, j):
            {body}
    "};
    check_scalar(
        &format!("{definition}read([4, 5], int_to_uint(0), int_to_uint({second}))"),
        Value::int(expected),
    );
    check_compile_error(
        &format!("{definition}read([4, 5], int_to_uint(2), int_to_uint({second}))"),
        "Type mismatch",
    );
}

#[rstest]
#[case::inferred("def read(g, k, other):")]
#[case::shared("def read(G, K, g: G, k: K, other: K) => Element(g, k):")]
fn a_second_lookup_requires_its_own_valid_key(#[case] header: &str) {
    let definition = indoc::formatdoc! {"
        {header}
            ignored = g[other]!
            g[k]!
    "};
    check_scalar(
        &format!("{definition}read([4, 5], int_to_uint(0), int_to_uint(1))"),
        Value::int(4),
    );
    let error = compile_panic(&format!(
        "{definition}read([4, 5], int_to_uint(0), int_to_uint(2))"
    ));
    assert!(
        error.contains("compilation failed:")
            && error.contains("expected {UInt where _ < 2}, found {UInt where 2 == _}"),
        "{error}"
    );
}

#[test]
fn a_lookup_result_can_be_ascribed_its_stated_upper_bound() {
    check_scalar(
        indoc! {"
            def read(g, k):
                g[k]!
            bounded: forall (G, K) (g: G, k: K) => Int requires Element(g, k) <: Int = read
            bounded([4, 5], int_to_uint(1))
        "},
        Value::int(5),
    );
}

#[test]
fn an_alias_cannot_omit_the_lookup_bound() {
    check_compile_error(
        indoc! {"
            def read(g, k) => Int:
                g[k]!
            wrong: forall (G, K) (G, K) => Int = read
            0
        "},
        "Annotation mismatch",
    );
}

#[test]
fn a_proven_lookup_accepts_a_computed_key() {
    check_scalar(
        indoc! {"
            def second(g):
                g[int_to_uint(1)]!
            second([4, 5])
        "},
        Value::int(5),
    );
}

#[test]
fn a_rigid_key_needs_a_lookup_premise_even_if_the_result_is_unused() {
    check_compile_error(
        indoc! {"
            def forget(G, K, g: G, k: K) => Int:
                ignored = g[k]!
                1
            0
        "},
        "expected Keys(g), found K",
    );
}

#[rstest]
#[case::inferred("g, i", "")]
#[case::domain_first("K, I, g: K |=> Int, i: I", " requires I <: K")]
#[case::index_first("I, K, g: K |=> Int, i: I", " requires I <: K")]
fn a_lookup_key_can_be_narrower_than_the_collection_domain(
    #[case] parameters: &str,
    #[case] clause: &str,
) {
    let definition = format!("def read({parameters}) => Int{clause}:\n    g[i]!\n");
    check_scalar(
        &format!("{definition}read([5, 6], int_to_uint(1)) + read([4, 5, 6], int_to_uint(0))"),
        Value::int(10),
    );
    check_compile_error(
        &format!("{definition}read([5, 6], int_to_uint(2))"),
        "Type mismatch",
    );
}

#[test]
fn a_family_accepts_an_index_below_its_domain() {
    let definition = indoc! {"
        pub def once(A, V: A => Type, f: ((k: A) => V(k)), x: Int) requires Int <: A:
            f(x)
    "};
    let annotation = printed_annotation(definition, "once");
    assert_eq!(
        annotation,
        "forall (A, V: A => Type) (f: (k: A) => V(k), x: Int) => V(x) requires Int <: A"
    );
    check_scalar(
        &indoc::formatdoc! {"
            {definition}
            again: {annotation} = once
            def inc(x: Int):
                x ^+ 1
            out: {{Int where _ == 6}} = again(inc, 5)
            out
        "},
        Value::int(6),
    );
    for clause in ["", " requires A <: Int"] {
        check_compile_error(
            &indoc::formatdoc! {"
                def bad(A, V: A => Type, f: ((k: A) => V(k)), x: Int) => V(x){clause}:
                    f(x)
                1
            "},
            "`x` ranges over `Int`, and `V` is a family over `A`",
        );
    }
}

#[test]
fn a_scoped_family_bound_keeps_its_index_domain() {
    let definition = indoc! {"
        pub def narrow(V: Int => Type, f: ((k: Int) => V(k))) => {Int where _ == 0} requires forall (k: {Int where _ == 0}) V(k) <: {Int where _ == 0}:
            f(0)
    "};
    check_compile_error(
        &format!("{}1", definition.replace("f(0)", "f(1)")),
        "Annotation mismatch",
    );
    let annotation = printed_annotation(definition, "narrow");
    assert_eq!(
        annotation,
        "forall (V: Int => Type) ((k: Int) => V(k)) => {Int where _ == 0} requires forall (k: {Int where _ == 0}) V(k) <: {Int where _ == 0}"
    );
    check_scalar(
        &indoc::formatdoc! {"
            {definition}
            def identity(x: Int):
                x ^+ 0
            again: {annotation} = narrow
            narrow(identity) + again(identity)
        "},
        Value::int(0),
    );
    check_compile_error(
        &format!(r"{definition}narrow(\x -> 1)"),
        "Type mismatch for this call: expected {Int where _ == 0}, found {Int where _ == 1}",
    );
}

#[test]
fn a_scoped_family_bound_keeps_trait_evidence_at_its_indices() {
    let definition = indoc! {"
        def count(V: Int => Type, f: ((k: Int) => V(k))) => Int requires forall (k: {Int where _ == 0}) Iterable(V(k)):
            sum([1 for x in f(0)])
    "};
    check_scalar(&format!(r"{definition}count(\k -> [k])"), Value::int(1));
    check_compile_error(
        &format!("{}1", definition.replace("f(0)", "f(1)")),
        "No requirement states that `V` is Iterable",
    );
}

#[test]
fn a_scoped_family_bound_checks_the_domain_of_each_application() {
    check_compile_error(
        indoc! {"
            def bad(V: {Int where _ == 0} => Type, f: ((k: Int) => V(k))) => Int:
                0
            1
        "},
        "`k` ranges over `Int`",
    );
    check_compile_error(
        indoc! {"
            def bad(V: Int => Type, f: ((k: Int) => V(k))) => Int requires forall (k: String) Iterable(V(k)):
                0
            1
        "},
        "`k` ranges over `String`",
    );
}

#[test]
fn a_scoped_family_bound_checks_a_quantified_domain() {
    let definition = indoc! {"
        pub def twice(A, V: A => Type, f: ((k: A) => V(k)), x: Int) => Int requires Int <: A, forall (k: Int) V(k) <: A, forall (k: Int, y: V(k)) V(y) <: Int:
            f(f(x))
    "};
    let printed = printed_annotation(definition, "twice");
    check_scalar(
        &indoc::formatdoc! {"
            {definition}
            again: {printed} = twice
            def inc(x: Int):
                x ^+ 1
            again(inc, 5)
        "},
        Value::int(7),
    );
}

#[test]
fn a_scoped_family_bound_keeps_possibly_empty_quantifiers() {
    check_compile_error(
        indoc! {"
            def unused(V: Int => Type, f: ((k: Int) => V(k))) => Int requires forall (k: Int, y: {Int where False}) V(k) <: Int:
                f(1)
            1
        "},
        "Annotation mismatch",
    );
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::zero_first(false)]
#[case::one_first(true)]
fn a_callback_can_have_separate_bounds_at_the_two_calls(#[case] reverse: bool) {
    let zero = "F <: (({Int where _ == 0}) => {Int where _ == 1})";
    let one = "F <: (({Int where _ == 1}) => {Int where _ == 1})";
    let bounds = if reverse { [one, zero] } else { [zero, one] }.join(", ");
    let caller = indoc::formatdoc! {"
        def use_it(F, f: F, x: {{Int where _ == 0}}) => {{Int where _ == 1}} requires {bounds}:
            twice(f, x)
        def constant(x: Int):
            1
        use_it(constant, 0)
    "};
    let inferred = indoc! {"
        def twice(f, x: {Int where _ == 0}) => {Int where _ == 1}:
            f(f(x))
    "};
    check_scalar(&format!("{inferred}{caller}"), Value::int(1));

    let written = indoc! {"
        def twice(A, V: {Int where _ == 0} => Type, W: A => Type, F, f: F, x: {Int where _ == 0}) => {Int where _ == 1} requires F <: ((k: {Int where _ == 0}) => V(k)), F <: ((k: A) => W(k)), forall (k: {Int where _ == 0}) V(k) <: A, forall (k: {Int where _ == 0}, y: V(k)) W(y) <: {Int where _ == 1}:
            f(f(x))
    "};
    check_scalar(&format!("{written}{caller}"), Value::int(1));
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::zero_first(false)]
#[case::one_first(true)]
fn a_later_argument_selects_the_callbacks_bound(#[case] reverse: bool) {
    let zero = "F <: (({Int where _ == 0}) => Int)";
    let one = "F <: (({Int where _ == 1}) => Int)";
    let bounds = if reverse { [one, zero] } else { [zero, one] }.join(", ");
    let source = indoc::formatdoc! {"
        def apply(A, F, f: F, x: A) => Int requires F <: (A => Int):
            f(x)
        pub def use_it(F, f: F, x: {{Int where _ == 1}}) => Int requires {bounds}:
            apply(f, x)
    "};
    let call = indoc! {"
        def inc(x: Int):
            x ^+ 1
        use_it(inc, 1)
    "};
    check_scalar(&format!("{source}{call}"), Value::int(2));
    let bad = source.replace("x: {Int where _ == 1}", "x: Int");
    check_compile_error(&format!("{bad}{call}"), "Type mismatch");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::direct("f(x)")]
#[case::indirect("apply(f, x)")]
fn a_generic_caller_keeps_the_original_callback_demand(#[case] call: &str) {
    let source = indoc::formatdoc! {"
        def apply(A, F, f: F, x: A) => Int requires F <: (A => Int):
            f(x)
        pub def use_it(F, f: F, x) => Int requires F <: (({{Int where _ == 0}}) => Int), F <: (({{Int where _ == 1}}) => Int):
            {call}
    "};
    let annotation = printed_annotation(&source, "use_it");
    let written = format!("{source}pub written: {annotation} = use_it\n");
    assert_eq!(printed_annotation(&written, "written"), annotation);
    // The caller can supply another domain as long as its function accepts it.
    for (code, name) in [(&source, "use_it"), (&written, "written")] {
        let good = indoc::formatdoc! {"
            def inc(x: Int):
                x ^+ 1
            {name}(inc, 0) ^+ {name}(inc, 1) ^+ {name}(inc, 2)
        "};
        check_scalar(&format!("{code}{good}"), Value::int(6));
        let bad = indoc::formatdoc! {"
            def inc(x: {{Int where _ <= 1}}):
                x ^+ 1
            {name}(inc, 2)
        "};
        check_compile_error(
            &format!("{code}{bad}"),
            "expected {Int where _ <= 1}, found {Int where _ == 2}",
        );
    }
}

#[test]
fn an_inferred_requirement_already_proved_by_a_parameter_bound() {
    let source = indoc! {"
        def apply(A, F, f: F, x: A) => Int requires F <: (A => Int):
            f(x)
        pub def use_it(F, f: F, x: {Int where _ == 1}) => Int requires F <: (Int => Int), F <: (({Int where _ == 1}) => Int):
            apply(f, x)
    "};
    let annotation = printed_annotation(source, "use_it");
    assert_eq!(
        annotation.matches("F <: {Int where _ == 1} => Int").count(),
        1,
        "{annotation}"
    );
}

#[test]
fn a_complete_annotation_can_have_two_proofs_for_the_same_argument() {
    let source = indoc! {r#"
        def apply(A, F, f: F, x: A) => Int requires F <: (A => Int):
            f(x)
        use_it: forall (F) (F, {Int where _ == 1}) => Int requires F <: (Int => Int), F <: (({Int where _ == 1}) => Int) = \f, x -> apply(f, x)
        def inc(x: Int):
            x ^+ 1
        use_it(inc, 1)
    "#};
    check_scalar(source, Value::int(2));
}

#[test]
fn a_repeated_call_contract_checks_both_results() {
    let source = indoc! {"
        pub def twice(f, x: Int) => Int:
            f(f(x))
    "};
    let annotation = printed_annotation(source, "twice");
    let prefix = indoc::formatdoc! {"
        {source}
        via: {annotation} = twice
    "};
    let good = indoc! {"
        def inc(x: Int):
            x ^+ 1
        via(inc, 5)
    "};
    check_scalar(&format!("{prefix}{good}"), Value::int(7));
    let bad = indoc! {r#"
        def bad(x: Int):
            "oops"
        via(bad, 5)
    "#};
    check_compile_error(&format!("{prefix}{bad}"), "Type mismatch for this call");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::fixed("_ == 5", "_ == 6", true)]
#[case::range("_ >= 4 and _ <= 5", "_ <= 6", true)]
#[case::wrong_result("_ == 5", "_ == 7", false)]
#[case::another_input("_ >= 4 and _ <= 6", "_ <= 6", false)]
fn a_callback_result_must_hold_on_the_whole_demanded_domain(
    #[case] domain: &str,
    #[case] result: &str,
    #[case] accepted: bool,
) {
    let source = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        def accept(f: ({{Int where {domain}}} => {{Int where {result}}})):
            f(5)
        accept(increment)
    "};
    if accepted {
        check_scalar(&source, Value::int(6));
    } else {
        check_compile_error(&source, "Type mismatch for this call");
    }
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::inferred("def twice(f, v):")]
#[case::first_call_first(
    "def twice(A, B, C, F, f: F, v: A) => C requires F <: (A => B), F <: (B => C):"
)]
#[case::second_call_first(
    "def twice(A, B, C, F, f: F, v: A) => C requires F <: (B => C), F <: (A => B):"
)]
fn a_dependent_callback_keeps_the_first_calls_result(#[case] header: &str) {
    let definition = indoc::formatdoc! {"
        {header}
            f(f(v))
        def increment(x: Int):
            x ^+ 1
    "};
    let calls = indoc! {"
        a: {Int where _ == 7} = twice(increment, 5)
        b: {Int where _ == 13} = twice(increment, 11)
        a + b
    "};
    check_scalar(&format!("{definition}{calls}"), Value::int(20));
    let wrong_result = indoc! {"
        out: {Int where _ == 6} = twice(increment, 5)
        out
    "};
    check_compile_error(
        &format!("{definition}{wrong_result}"),
        "Type mismatch for this call",
    );
}

#[rstest]
#[case::forward("def pipe(f, g, x):", "g(f(x))", "positive, number, 5", 5)]
#[case::typed("def pipe(f, g, x: Int) => Int:", "g(f(x))", "positive, number, 5", 5)]
#[case::backward("def pipe(g, f, x):", "g(f(x))", "number, positive, 5", 5)]
#[case::three(
    "def pipe(f, g, h, x):",
    "h(g(f(x)))",
    "positive, number, increment, 5",
    6
)]
fn a_chain_of_callbacks_round_trips(
    #[case] header: &str,
    #[case] body: &str,
    #[case] arguments: &str,
    #[case] expected: i64,
) {
    let definition = indoc::formatdoc! {"
        pub {header}
            {body}
    "};
    let signature = printed_annotation(&definition, "pipe");
    let source = indoc::formatdoc! {"
        {definition}
        def positive(n: Int) => Bool:
            n > 0
        def number(b: Bool) => Int:
            5 if b else 0
        def increment(n: Int) => Int:
            n ^+ 1
        written: {signature} = pipe
        written({arguments})
    "};
    check_scalar(&source, Value::int(expected));
}

#[rstest]
#[case::once("f", "f(v)", "increment", 6)]
#[case::same_callback("f", "f(f(v))", "increment", 7)]
#[case::different_callbacks("f, g", "g(f(v))", "increment, increment", 7)]
#[case::chain("f", "f(f(f(v)))", "increment", 8)]
fn a_callback_result_leaves_the_pattern_scope(
    #[case] params: &str,
    #[case] expression: &str,
    #[case] callbacks: &str,
    #[case] expected: i64,
) {
    let definition = indoc::formatdoc! {"
        pub def through({params}, b):
            match b:
                case `some(v):
                    {expression}
                case `none:
                    0
    "};
    let signature = printed_annotation(&definition, "through");
    let source = indoc::formatdoc! {"
        {definition}
        def increment(x: Int):
            x ^+ 1
        written: {signature} = through
        a: Int = through({callbacks}, `some(5))
        b: Int = written({callbacks}, `none)
        a + b
    "};
    check_scalar(&source, Value::int(expected));
}

#[rstest]
#[case::handler(indoc! {"
    def apply_twice(f, n: Int):
        try:
            raise n
            0
        except Int as v:
            f(f(v))
    apply_twice(increment, 5)
"}, 7)]
#[case::iteration(indoc! {"
    def apply_twice(f, xs):
        s := 0
        for x in xs:
            s := s ^+ f(f(x))
        s
    apply_twice(increment, [5, 11])
"}, 20)]
fn an_inner_callback_result_leaves_its_input_scope(#[case] body: &str, #[case] expected: i64) {
    let source = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        {body}
    "};
    check_scalar(&source, Value::int(expected));
}

#[test]
fn a_composed_callback_round_trips_as_two_arrow_bounds() {
    let source = indoc! {"
        pub def twice(f, v):
            f(f(v))
        def increment(x: Int):
            x ^+ 1
    "};
    let annotation = printed_annotation(source, "twice");
    assert_eq!(annotation.matches(" <: (").count(), 2, "{annotation}");
    assert!(!annotation.contains("=> Type"), "{annotation}");
    let code = indoc::formatdoc! {"
        {source}
        written: {annotation} = twice
        a: {{Int where _ == 7}} = written(increment, 5)
        b: {{Int where _ == 13}} = written(increment, 11)
        a + b
    "};
    check_scalar(&code, Value::int(20));
    let wrong = format!("{source}pub a: {{Int where _ == 6}} = twice(increment, 5)");
    let module = program(&wrong, &[]);
    let errors = check_program(&mut GlobalContext::default(), &module)
        .expect_err("the first result is not the second");
    let [error] = errors.errors.as_slice() else {
        panic!("{errors:?}");
    };
    let span = error.span().expect("the failed bound comes from the call");
    assert_eq!(span.file, module.sources().root());
    assert!(wrong[span.start..span.end].contains("twice"), "{span:?}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::inferred("def twice(f, v):")]
#[case::written("def twice(A, B, C, F, f: F, v: A) => C requires F <: (A => B), F <: (B => C):")]
fn a_delayed_callback_result_keeps_the_callers_input_facts(#[case] header: &str) {
    let source = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        {header}
            f(f(v))
        def caller(n: {{Int where _ == 5}}) => {{Int where _ == n + 2}}:
            twice(increment, n)
        caller(5)
    "};
    check_scalar(&source, Value::int(7));
    check_compile_error(
        &source.replace("n + 2", "n + 3"),
        "Type mismatch for this call",
    );
}

#[test]
fn callbacks_indexed_by_public_inputs_keep_their_dependent_results() {
    let source = indoc! {"
        def increment(x: Int):
            x ^+ 1
        def apply(f, v):
            f(v)
        def caller(n: Int) => {Int where _ == n + 2}:
            apply(increment, apply(increment, n))
        caller(5)
    "};
    check_scalar(source, Value::int(7));
    check_compile_error(&source.replace("n + 2", "n + 3"), "Annotation mismatch");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::callback_first("f: (A => B), x: A, y: A", "increment, 5, 11")]
#[case::callback_last("x: A, y: A, f: (A => B)", "5, 11, increment")]
fn an_ordinary_callback_result_covers_every_input(
    #[case] parameters: &str,
    #[case] arguments: &str,
) {
    let source = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        def apply(A, B, {parameters}) => B:
            f(y)
        result: {{Int where _ == 6}} = apply({arguments})
        result
    "};
    check_compile_error(&source, "Type mismatch");
    check_scalar(&source.replace("11", "5"), Value::int(6));
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::first("F <: (A => B), F <: (C => B)")]
#[case::second("F <: (C => B), F <: (A => B)")]
fn a_common_result_must_cover_both_callback_domains(#[case] bounds: &str) {
    let definition = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        def apply(A, B, C, F, f: F, x: A, y: C) => B requires {bounds}:
            f(y)
    "};
    let call = "apply(increment, 5, 11)";
    check_scalar(&format!("{definition}{call}"), Value::int(12));
    for value in [6, 12] {
        let use_site = indoc::formatdoc! {"
            result: {{Int where _ == {value}}} = {call}
            result
        "};
        check_compile_error(&format!("{definition}{use_site}"), "Type mismatch");
    }
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::consumer_first("f: (A => B), g: (C => A)")]
#[case::producer_first("g: (C => A), f: (A => B)")]
fn an_input_can_widen_after_a_callback_supplies_another_value(#[case] functions: &str) {
    let definition = indoc::formatdoc! {"
        def increment(x: Int):
            x ^+ 1
        def apply(A, B, C, {functions}, x: A, y: C) => B:
            f(g(y))
    "};
    let call = "apply(increment, increment, 5, 10)";
    check_scalar(&format!("{definition}{call}"), Value::int(12));
    let wrong = indoc::formatdoc! {"
        result: {{Int where _ == 6}} = {call}
        result
    "};
    check_compile_error(&format!("{definition}{wrong}"), "Type mismatch");
}

#[test]
fn a_join_preserves_the_dependent_result_of_a_composed_callback() {
    let definition = indoc! {"
        def apply(f, v, c: Bool):
            f(f(v)) if c else 0
        def increment(x: Int):
            x ^+ 1
    "};
    let calls = indoc! {"
        a: {Int where _ <= 7} = apply(increment, 5, True)
        b: {Int where _ <= 13} = apply(increment, 11, False)
        a + b
    "};
    check_scalar(&format!("{definition}{calls}"), Value::int(7));
    let wrong_result = indoc! {"
        out: {Int where _ <= 6} = apply(increment, 5, True)
        out
    "};
    check_compile_error(
        &format!("{definition}{wrong_result}"),
        "Type mismatch for this call",
    );
}

#[test]
fn a_constant_callback_type_accepts_a_covariant_dependent_result() {
    check_scalar(
        indoc! {"
            def invoke(T, f: (Int => T), x: Int) => T:
                f(x)
            def twice(T, f: (T => T), x: T) => T:
                f(f(x))
            def increment(x: Int):
                x ^+ 1
            invoke(increment, 5) + twice(increment, 5)
        "},
        Value::int(13),
    );
}

#[test]
fn a_copied_predicate_preserves_a_callbacks_annotation_error() {
    let message = compile_panic(indoc! {"
        def twice(f, v):
            f(f(v))
        def identity(x: Int) => {Int where _ == x}:
            x
        twice(identity, 5)
    "});
    assert!(
        message
            .contains("Annotation mismatch: annotated as {Int where _ == x}, but inferred as Int"),
        "{message}"
    );
    assert!(!message.contains("Scope violation"), "{message}");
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
    Value::int(3),
)]
// A parameter no argument names is determined by the types stated below it.
#[case::determined_by_its_lower_bound(
    indoc! {"
        def widen(B, x: Int) => B requires Int <: B:
            x
        widen(3) + 1
    "},
    Value::int(4),
)]
#[case::in_a_polymorphic_annotation(
    indoc! {r"
        pick: forall (A, B) (A, Bool) => B requires A <: B, Int <: B = \x, c -> x if c else 1
        pick(2, False)
    "},
    Value::int(1),
)]
// A parameter below two types is below their meet: `x` passes to both functions.
#[case::a_meet_at_each_use(
    indoc! {r"
        def twice(A, B, X, f: (A => Int), g: (B => Int), x: X) => Int requires X <: A, X <: B:
            f(x) + g(x)
        twice(\a -> a + 1, \b -> b * 2, 3)
    "},
    Value::int(10),
)]
// Between two parameters, the bound is the later one's.
#[case::a_bound_on_the_later_parameter(
    indoc! {"
        def f(B, A, x: A) => B requires A <: B:
            x
        f(1) + 1
    "},
    Value::int(2),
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
    Value::int(7),
)]
// A printed join, written back as an annotation, checks: `def inc(a): a + 1` prints this.
#[case::a_printed_join_written_back(
    indoc! {r"
        inc: forall (A, B, C) A => C requires r: Addable(A, Int), r::Output <: B, B <: C, Int <: C = \a -> a + 1
        inc(1) + 1
    "},
    Value::int(3),
)]
// The clause may state a parameter's bound, as the parameter list would.
#[case::a_bound_stated_in_the_clause(
    indoc! {"
        def inc(T, x: T) => Int requires T <: Int:
            x + 1
        inc(1)
    "},
    Value::int(2),
)]
// A bounded parameter the clause bounds again is below both.
#[case::a_second_bound(
    indoc! {"
        def f(T <: Int, x: T) => T requires T <: {Int where _ > 0}:
            x
        f(1)
    "},
    Value::int(1),
)]
// A parameter the clause states above a determined one is determined: `C <: B` bounds the
// later-declared `C`, and the call's `C` stands below `B`.
#[case::a_parameter_stated_above_a_determined_one(
    indoc! {"
        def twice(A, B, C, g: A => C, b: A) => B requires C <: A, C <: B:
            g(g(b))
        twice(\\k -> k + 1, 1)
    "},
    Value::int(3),
)]
#[case::a_trait_consumes_an_associated_type_at_a_stated_supertype(
    indoc! {"
        def twice_add(A, B, C, D, E, n: A) => C requires r: Addable(A, Int), r::Output <: D, s: Addable(E, Int), s::Output <: B, B <: C, Int <: C, D <: E, Int <: E:
            m = n + 1
            m + 1
        twice_add(1)
    "},
    Value::int(3),
)]
#[case::a_literal_at_a_stated_supertype(
    indoc! {"
        def add(A, T, y: A) => T requires p: Addable(T, A), p::Output <: T, Int <: T:
            0 + y
        add(3)
    "},
    Value::int(3),
)]
#[case::a_concrete_operand_at_a_transitive_supertype(
    indoc! {"
        def add(A, U, T, y: A, x: Int) => T requires p: Addable(A, T), p::Output <: T, Int <: U, U <: T:
            y + x
        add(3, 1)
    "},
    Value::int(4),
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

#[rstest]
#[case::inferred("def compare(x, y):")]
#[case::written(
    "def compare(A, B, x: A, y: B) => {Bool where _ == (x < y)} requires Orderable(A, B):"
)]
fn a_comparison_contract_binds_its_operands_at_each_call(#[case] header: &str) {
    let definition = format!("{header}\n    x ^< y\n");
    let program = |uses: &str| format!("{definition}{uses}");
    check_scalar(
        &program(indoc! {r#"
        a: {Bool where _ == True} = compare(3, 5)
        b: {Bool where _ == False} = compare(5, 3)
        a and not b and compare("a", "z")
    "#}),
        Value::Bool(true),
    );
    check_compile_error(
        &program("a: {Bool where _ == False} = compare(3, 5)\na"),
        "Annotation mismatch",
    );
    check_compile_error(&program(r#"compare(3, "a")"#), "No Orderable instance");
}

#[rstest]
#[case::inferred(false)]
#[case::printed(true)]
fn a_refined_sum_stays_in_the_scope_of_each_call(#[case] printed: bool) {
    let (definition, binding, name) = if printed {
        let definition = "pub def inc(x: Int):\n    x ^+ 1\n";
        let annotation = printed_annotation(definition, "inc");
        assert_eq!(annotation, "(x: Int) => {Int where _ == x + 1}");
        (
            definition,
            format!("written: {annotation} = inc\n"),
            "written",
        )
    } else {
        ("def inc(x):\n    x ^+ 1\n", String::new(), "inc")
    };
    check_scalar(
        &format!(
            "{definition}{binding}a: {{Int where _ == 5}} = {name}(4)\nb: {{Int where _ == 8}} = {name}(7)\na + b"
        ),
        Value::int(13),
    );
    check_compile_error(
        &format!("{definition}{binding}a: {{Int where _ == 5}} = {name}(7)\na"),
        "Annotation mismatch",
    );
}

#[test]
fn a_custom_subtraction_by_a_literal_supplies_its_declared_output() {
    let program = indoc! {"
        type Token = Int
        instance Subtractable(Token, Int):
            Output = Int
            def sub(a, b):
                19
        def difference(x):
            x ^- 2
        declared: Int = difference(Token::new(11))
        numeric: {Int where _ == 5} = difference(7)
        declared + numeric
    "};
    check_scalar(program, Value::int(24));
}

#[test]
fn a_refined_operators_instance_controls_what_each_call_can_prove() {
    let definitions = indoc! {r#"
        type Token = Int
        instance Subtractable(Token, Token):
            Output = String
            def sub(a, b):
                "token"
        def delta(x, y):
            y ^- x
    "#};
    check_scalar(
        &format!(
            "{definitions}{}",
            indoc! {r#"
        a: {Int where _ == 5} = delta(2, 7)
        b: String = delta(Token::new(1), Token::new(4))
        a if b == "token" else 0
    "#}
        ),
        Value::int(5),
    );
    for call in [
        "a: {Int where _ == -5} = delta(2, 7)",
        r#"a: {String where _ == "token"} = delta(Token::new(1), Token::new(4))"#,
    ] {
        check_compile_error(&format!("{definitions}{call}\na"), "Annotation mismatch");
    }
}

#[test]
fn product_fields_keep_their_own_operator_results() {
    let definition = indoc! {"
        def differences(x, y):
            (x ^- y, y ^- x)
        p = differences(7, 2)
    "};
    let uses = indoc! {"
        a: {Int where _ == 5} = p.0
        b: {Int where _ == -5} = p.1
        a - b
    "};
    check_scalar(&format!("{definition}{uses}"), Value::int(10));
    let wrong = indoc! {"
        a: {Int where _ == 5} = p.1
        a
    "};
    check_compile_error(&format!("{definition}{wrong}"), "Annotation mismatch");
}

#[test]
fn nested_subtraction_proves_the_result_at_each_calls_operands() {
    let definition = indoc! {"
        def difference(x, y, z):
            x ^- (y ^- z)
    "};
    check_scalar(
        &format!(
            "{definition}a: {{Int where _ == 7}} = difference(7, 2, 2)\nb: {{Int where _ == 4}} = difference(9, 7, 2)\na + b"
        ),
        Value::int(11),
    );
    check_compile_error(
        &format!("{definition}a: {{Int where _ == 3}} = difference(7, 2, 2)\na"),
        "Annotation mismatch",
    );
}

#[test]
fn a_projected_operand_uses_its_fields_value_and_instance() {
    let definition = indoc! {"
        type Token = Int
        instance Subtractable(Token, Token):
            Output = Int
            def sub(a, b):
                19
        def difference(x, y, z):
            record = x
            (record.item ^- y) ^- z
    "};
    let calls = indoc! {"
        numeric: {Int where _ == 3} = difference((item=7,), 2, 2)
        custom: Int = difference((item=Token::new(7),), Token::new(2), 2)
        numeric + custom
    "};
    check_scalar(&format!("{definition}{calls}"), Value::int(20));
    for (expected, call) in [
        (4, "difference((item=7,), 2, 2)"),
        (3, "difference((item=Token::new(7),), Token::new(2), 2)"),
    ] {
        check_result_rejection(
            &format!("{definition}a: {{Int where _ == {expected}}} = {call}\na"),
            expected,
        );
    }
}

fn check_result_rejection(source: &str, expected: i64) {
    let expected = format!("{{Int where _ == {expected}}}");
    let error = compile_panic(source);
    assert!(
        error.contains(&format!(
            "Annotation mismatch: annotated as {expected}, but inferred as "
        )) || error.contains(&format!(
            "Type mismatch for this use: expected {expected}, found "
        )),
        "{error}"
    );
}

#[test]
fn a_literal_outer_operand_preserves_numeric_and_declared_results() {
    let definition = indoc! {"
        type Token = Int
        type Middle = Int
        instance Subtractable(Token, Token):
            Output = Middle
            def sub(a, b):
                Middle::new(11)
        instance Subtractable(Middle, Int):
            Output = Int
            def sub(a, b):
                19
        def difference(x, y):
            (x ^- y) ^- 2
    "};
    let uses = indoc! {"
        numeric: {Int where _ == 3} = difference(7, 2)
        custom: Int = difference(Token::new(7), Token::new(2))
        numeric + custom
    "};
    check_scalar(&format!("{definition}{uses}"), Value::int(22));
    let reverse = indoc! {"
        custom: Int = difference(Token::new(7), Token::new(2))
        numeric: {Int where _ == 3} = difference(7, 2)
        custom + numeric
    "};
    check_scalar(&format!("{definition}{reverse}"), Value::int(22));
    for claim in [
        "a: {Int where _ == 4} = difference(7, 2)",
        "a: {Int where _ == 9} = difference(Token::new(7), Token::new(2))",
        "a: {Int where _ == 19} = difference(Token::new(7), Token::new(2))",
    ] {
        check_compile_error(&format!("{definition}{claim}\na"), "Annotation mismatch");
    }
}

#[test]
fn a_projected_operand_and_literal_prove_the_result_at_the_call() {
    let definition = indoc! {"
        def difference(x, y):
            (x.item ^- y) ^- 2
    "};
    let correct = indoc! {"
        a: {Int where _ == 3} = difference((item=7,), 2)
        a
    "};
    let wrong = indoc! {"
        a: {Int where _ == 4} = difference((item=7,), 2)
        a
    "};
    check_scalar(&format!("{definition}{correct}"), Value::int(3));
    check_compile_error(&format!("{definition}{wrong}"), "Annotation mismatch");
}

#[test]
fn a_nested_operator_dispatches_on_the_intermediate_rows_output() {
    let definition = indoc! {r#"
        type Token = Int
        type Middle = Int
        instance Subtractable(Token, Token):
            Output = Middle
            def sub(a, b):
                Middle::new(19)
        instance Subtractable(Middle, Int):
            Output = String
            def sub(a, b):
                "selected"
        def difference(x, y, z):
            (x ^- y) ^- z
        result = difference(Token::new(7), Token::new(2), 2)
    "#};
    check_scalar(
        &format!("{definition}1 if result == \"selected\" else 0"),
        Value::int(1),
    );
    check_compile_error(
        &format!("{definition}a: Int = result\na"),
        "Annotation mismatch",
    );
}

#[test]
fn nested_subtraction_uses_the_selected_implementation_at_each_call() {
    let definition = indoc! {"
        type Token = Int
        instance Subtractable(Token, Token):
            Output = Int
            def sub(a, b):
                19
        def difference(x, y, z):
            (x ^- y) ^- z
        custom = difference(Token::new(7), Token::new(2), 2)
    "};
    let uses = indoc! {"
        numeric: {Int where _ == 3} = difference(7, 2, 2)
        custom + numeric
    "};
    check_scalar(&format!("{definition}{uses}"), Value::int(20));
    for claimed in [3, 17] {
        let assertion = format!(
            indoc! {"
            x: {{Int where _ == {claimed}}} = custom
            x
        "},
            claimed = claimed
        );
        check_compile_error(&format!("{definition}{assertion}"), "Annotation mismatch");
    }
}

#[test]
fn returning_an_intermediate_preserves_each_operators_result() {
    let definition = indoc! {"
        def differences(x, y, z):
            first = x ^- y
            second = first ^- z
            (first, second, second ^- y)
        p = differences(7, 2, 2)
    "};
    let claims = indoc! {"
        a: {Int where _ == 5} = p.0
        b: {Int where _ == 3} = p.1
        c: {Int where _ == 1} = p.2
        a + b + c
    "};
    check_scalar(&format!("{definition}{claims}"), Value::int(9));
    for (field, found) in ["7 - 2", "first - 2", "second - 2"].into_iter().enumerate() {
        let wrong = format!(
            indoc! {"
            a: {{Int where _ == 4}} = p.{field}
            a
        "},
            field = field
        );
        check_compile_error(
            &format!("{definition}{wrong}"),
            &format!(
                "Annotation mismatch: annotated as {{Int where _ == 4}}, but inferred as {{Int where _ == {found}}}"
            ),
        );
    }
}

#[test]
fn returning_a_joined_intermediate_keeps_each_branch_and_the_later_use() {
    let def = indoc! {"
        def f(x, y, z, c):
            t = x ^- y
            (t if c else 8, t ^- z)
        p = f(7, 2, 2, False)
    "};
    check_scalar(
        &format!("{def}b: {{Int where _ == 3}} = p.1\np.0 + b"),
        Value::int(11),
    );
    for claim in ["a: {Int where _ == 5} = p.0", "a: {Int where _ == 4} = p.1"] {
        check_compile_error(&format!("{def}{claim}\na"), "Annotation mismatch");
    }
}

/// Specialization currently loses the singleton result when both operands are five.
#[test]
#[should_panic(expected = "expected {Int where _ == 5 - 5}, found Int")]
fn bug_swapped_subtraction_loses_its_result_at_equal_arguments() {
    check_scalar(
        indoc! {"
            def difference(x, y, forward):
                (x ^- y) if forward else (y ^- x)
            difference(5, 5, True)
        "},
        Value::int(0),
    );
}

#[rstest]
#[case::two_operators("(x ^- y) if c else (y ^- z)", "7, 5, 3", "7, 5, 1", 2)]
#[case::literal("(x ^- y) if c else 0", "7, 7, 3", "7, 5, 3", 0)]
#[case::argument("(x ^- y) if c else z", "7, 2, 5", "7, 2, 8", 5)]
#[case::operator("(x ^- y) if c else z", "7, 2, 5", "9, 2, 5", 5)]
#[case::projection("(x ^- y) if c else z.0", "7, 2, (5, 9)", "7, 2, (8, 9)", 5)]
#[case::nested_projection(
    "(x ^- y) if c else z.1.0",
    "7, 2, (0, (5, 9))",
    "7, 2, (5, (0, 9))",
    5
)]
fn a_join_requires_every_branch_to_prove_the_result(
    #[case] body: &str,
    #[case] agree: &str,
    #[case] disagree: &str,
    #[case] value: i64,
) {
    let program = |args: &str| {
        format!(
            indoc! {"
        def choose(x, y, z, c):
            {body}
        a: {{Int where _ == {value}}} = choose({args}, False)
        a
    "},
            body = body,
            value = value,
            args = args
        )
    };
    check_scalar(&program(agree), Value::int(value));
    check_result_rejection(&program(disagree), value);
}

#[rstest]
#[case::inner_argument("a + b", 2)]
#[case::captured_argument("a + 1", 1)]
fn a_nested_call_checks_its_own_operator_requirement(#[case] body: &str, #[case] position: usize) {
    let source = format!("def f(a):\n    def g(b):\n        {body}\n    g(True)\nf(True)");
    check_compile_error(
        &source,
        &format!("No Addable instance for this call: operand {position} is Bool"),
    );
}

#[test]
fn a_nested_operator_keeps_the_enclosing_operand_at_each_call() {
    let definition = indoc! {r#"
        type Token = Int
        instance Subtractable(Token, Token):
            Output = String
            def sub(a, b):
                "token"
        def outer(x, a, b):
            def inner(y):
                x ^- y
            saved = inner
            (inner(a), saved(b))
        p = outer(9, 2, 5)
        q = outer(Token::new(1), Token::new(2), Token::new(3))
    "#};
    let uses = indoc! {r#"
        a: {Int where _ == 7} = p.0
        b: {Int where _ == 4} = p.1
        c: String = q.0
        a + b if c == "token" else 0
    "#};
    check_scalar(&format!("{definition}{uses}"), Value::int(11));
    for wrong in [
        indoc! {"
        a: {Int where _ == 7} = p.1
        a
    "},
        indoc! {r#"
        a: {String where _ == "token"} = q.0
        a
    "#},
    ] {
        check_compile_error(&format!("{definition}{wrong}"), "Annotation mismatch");
    }
}

#[test]
fn a_forwarded_operator_contract_reads_the_actual_arguments() {
    let definitions = indoc! {"
        def difference(x, y):
            x ^- y
        def forward(x, y):
            difference(y, x)
    "};
    check_scalar(
        &format!("{definitions}n: {{Int where _ == 7}} = forward(2, 9)\nn"),
        Value::int(7),
    );
    check_compile_error(
        &format!("{definitions}n: {{Int where _ == -7}} = forward(2, 9)\nn"),
        "Annotation mismatch",
    );
}

/// A contract writes each type its clause states below a parameter after the requirements.
#[test]
fn a_contract_keeps_stated_bounds_with_an_inferred_join() {
    let code = indoc! {"
        pub def pick(A, B, x: A, c: Bool) => B requires A <: B, Int <: B:
            x if c else 1
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(
        interface.contains("pub pick: forall (A, B) (A, Bool) => B requires Join({A, {Int where _ == 1}}), A <: B, Int <: B\n"),
        "{interface}"
    );
}

#[rstest]
#[case::inferred("pub def total(xs):", false)]
#[case::written(
    "def total(A, xs: A) => Int requires r: Iterable(A), r::Elements <: _ |=> Int:",
    false
)]
#[case::printed("pub def total(xs):", true)]
#[case::printed_known_collection("pub def total(xs: _ |=> Int):", true)]
fn a_contract_keeps_the_element_bound_of_an_unboxed_collection(
    #[case] header: &str,
    #[case] printed: bool,
) {
    let definition = format!("{header}\n    sum([x for x in xs])\n");
    let (binding, name) = if printed {
        let annotation = printed_annotation(&definition, "total");
        (format!("written: {annotation} = total\n"), "written")
    } else {
        (String::new(), "total")
    };
    check_scalar(
        &format!(
            "{definition}{binding}c = 1 > 0\n{name}([1, 2]) + {name}(box([1, 2]) if c else box([3]))"
        ),
        Value::int(6),
    );
    check_compile_error(
        &format!("{definition}{binding}{name}([\"x\", \"y\"])"),
        "expected Int, found String",
    );
}

#[rstest]
#[case::printed(true)]
#[case::declared(false)]
fn keys_of_the_iterable_result_follow_the_selected_collection(#[case] printed: bool) {
    let definition = indoc! {"
        def increment(x: Int) => Int:
            x + 1
        pub def mapped(xs):
            [increment(x) for x in xs]
    "};
    let written = if printed {
        let annotation = printed_annotation(definition, "mapped");
        assert!(annotation.contains("Keys(r::elements(xs))"), "{annotation}");
        let alias = format!("pub written: {annotation} = mapped");
        let public = indoc::formatdoc! {"
            {definition}
            {alias}
        "};
        assert_eq!(printed_annotation(&public, "written"), annotation);
        alias
    } else {
        indoc! {"
            pub def written(T, source: T) => Keys(view::elements(source)) |=> Int requires view: Iterable(T), view::Elements <: _ |=> Int:
                [increment(x) for x in source]
        "}.to_owned()
    };
    let code = indoc::formatdoc! {"
        type Bag = List(Int)
        instance Iterable(Bag):
            Elements = List(Int)
            def elements(b):
                b.extract()
        {definition}
        {written}
        a: Array(2, Int) = written([1, 2])
        b = written(Bag::new(box([3])))
        c = written(Bag::new(box([4, 5])))
    "};
    check_scalar(&format!("{code}sum(a) + sum(b) + sum(c)"), Value::int(20));
    check_compile_error(
        &indoc::formatdoc! {"
            {code}
            bad: Array(3, Int) = written([1, 2])
            sum(bad)
        "},
        "Annotation mismatch",
    );
}

#[rstest]
#[case::unknown_binder("r::elements(missing)", "not a binder in scope")]
#[case::wrong_member("r::unknown(xs)", "the `elements` function")]
#[case::wrong_operand(
    "r::elements(n)",
    "Type mismatch for Iterable::elements: expected T, found Int"
)]
fn keys_of_the_iterable_result_check_the_source(#[case] source: &str, #[case] error: &str) {
    let code = indoc::formatdoc! {"
        def f(T, xs: T, n: Int) => Keys({source}) |=> Int requires r: Iterable(T):
            [1 for _ in xs]
        sum(f([0], 2))
    "};
    check_compile_error(&code, error);
}

#[test]
fn keys_of_the_iterable_result_supply_ordering_positions() {
    let definition = indoc! {"
        def f(T, xs: T) => Int requires r: Iterable(T), forall (n: T) OrderableIfRequiredBy(Keys(r::elements(n)), Write(*)):
            1
    "};
    check_scalar(&format!("{definition}f([0])"), Value::int(1));
    check_compile_error(
        &format!("{definition}f(box(map([(a=1): 10])))"),
        "have no order",
    );
}

#[test]
fn keys_of_the_iterable_result_check_ordering_arguments() {
    check_compile_error(
        indoc! {"
            def f(T, xs: T) => Int requires r: Iterable(T), forall (n: Int) OrderableIfRequiredBy(Keys(r::elements(n)), nothing):
                1
            f([0])
        "},
        "expected T, found Int",
    );
}

#[test]
fn keys_of_the_iterable_result_distinguish_values_of_the_same_type() {
    check_compile_error(
        indoc! {"
            type Bag = List(Int)
            instance Iterable(Bag):
                Elements = List(Int)
                def elements(b):
                    b.extract()
            def wrong(T, xs: T, ys: T) => Keys(r::elements(xs)) |=> Int requires r: Iterable(T):
                [1 for _ in ys]
            sum(wrong(Bag::new(box([0])), Bag::new(box([1, 2]))))
        "},
        "Type mismatch for the bound of a type parameter of `wrong`",
    );
}

#[test]
fn an_inferred_collection_contract_writes_its_element_bound() {
    let source = indoc! {"
        pub def total(xs):
            sum([x for x in xs])
    "};
    assert_eq!(
        printed_annotation(source, "total"),
        "forall (T1) T1 => Int requires r: Iterable(T1), r::Elements <: _ |=> Int"
    );
}

#[rstest]
#[case::list("def repeat(value, xs: List(Int)):")]
#[case::bounded_parameter("def repeat(T <: _ |=> Int, value, xs: T):")]
fn inferred_result_keys_follow_the_box_at_each_call(#[case] header: &str) {
    check_scalar(
        &indoc::formatdoc! {"
            {header}
                [value for _ in xs]
            def total(c: Bool):
                xs: List(Int) = box([1, 2]) if c else box([3])
                ys: List(Int) = box([1]) if c else box([3, 4, 5])
                sum(repeat(4, xs)) + sum(repeat(2, ys))
            total(True) + total(False)
        "},
        Value::int(20),
    );
}

#[test]
fn a_returned_comprehension_keeps_each_plain_input_key() {
    let source = indoc! {r#"
        def copy(T <: _ |=> Int, xs: T):
            [x for x in xs]
        named = copy(map(["left": 4, "right": 5]))
        numbered = copy([7, 8, 9])
    "#};
    check_scalar(
        &format!("{source}sum(named) + sum(numbered)"),
        Value::int(33),
    );
    check_compile_error(
        &format!("{source}named[int_to_uint(2)]!"),
        "expected {String",
    );
}

#[test]
fn inferred_collection_demands_accept_boxes_and_plain_collections() {
    check_scalar(
        indoc! {"
            def count(xs):
                sum([1 for _ in xs])
            def largest(xs):
                max(xs)
            count(box([1, 2])) + count([3]) + largest(box([1, 2])) + largest([3])
        "},
        Value::int(8),
    );
}

#[rstest]
#[case::direct("sum(xs)")]
#[case::through_a_comprehension("sum([x for x in xs])")]
fn a_sum_over_a_bounded_parameter_accepts_each_collection_kind(#[case] body: &str) {
    check_scalar(
        &indoc::formatdoc! {"
            def total(T <: _ |=> Int, xs: T):
                {body}
            total([1, 2]) + total(box([1, 2]))
        "},
        Value::int(6),
    );
}

#[test]
fn inferred_filter_contract_keeps_the_predicate_on_open_keys() {
    let code = indoc! {"
        pub def select(xs):
            [x for x in xs if x > 1]
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    let signature = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub select: "))
        .unwrap();
    let (_, predicate) = signature.split_once(" where ").unwrap_or_else(|| {
        panic!("the result domain has no filter predicate: {signature}");
    });
    assert!(predicate.contains(" > 1}"), "{signature}");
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
        Value::int(11),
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
#[case::associated_output_fails_the_bound_at_an_inferred_call(
    indoc! {r#"
        type Token = Int
        instance Addable(Token, Token):
            Output = String
            def add(x, y):
                "s"
        def add(V, a: V, b: V) => V requires r: Addable(V, V), r::Output <: V:
            a + b
        def outer(x):
            add(x, x)
        outer(Token::new(2))
    "#},
    "Conflicting Types: Token | String",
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
#[case::inferred_callback_keeps_the_declared_parameter_opaque(
    indoc! {"
        def invalid(A, f, x: A) => A:
            y = f(x)
            x + x
        1
    "},
    "No requirement states that `A` is Addable",
)]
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
    "annotated as forall (T) T => T, but inferred as forall (T1) T1 => r::Output requires \
     r: Addable(T1, {Int where _ == 1})",
)]
#[case::requirement_over_two_parameters(
    indoc! {"
        def less(a, b):
            a < b
        pick: forall (T) (T, T) => T = less
        1
    "},
    "inferred as forall (T1, T2) (T1, T2) => Bool requires Orderable(T1, T2)",
)]
#[case::requirement_naming_its_output(
    indoc! {"
        def add(a, b):
            a + b
        pick: forall (T) (T, T) => T = add
        1
    "},
    "inferred as forall (T1, T2) (T1, T2) => r::Output requires r: Addable(T1, T2)",
)]
// An open tuple is written only as a bound, so a parameter holds the position it bounds.
#[case::open_tuple_behind_a_parameter(
    indoc! {"
        def first(t):
            t.0
        pick: forall (T) T => T = first
        1
    "},
    "inferred as forall (T2, T1) T1 => T2 requires T1 <: {T2, ..}",
)]
#[case::bound_written_inline_where_the_parameter_occurs_once(
    indoc! {"
        def at(a):
            a.at
        pick: forall (T) T => Int = at
        1
    "},
    "inferred as forall (T2) {at: T2} => T2",
)]
#[case::bound_on_a_parameter_occurring_twice(
    indoc! {"
        def both(a):
            (a.at, a)
        pick: forall (T) T => T = both
        1
    "},
    "inferred as forall (T2, T1) T1 => {T2, T1} requires T1 <: {at: T2}",
)]
// Both alternatives determine the result of the join.
#[case::a_join_with_a_literal(
    indoc! {"
        def f(c, a):
            a if c else 1
        pick: forall (T) (Bool, T) => T = f
        1
    "},
    "inferred as forall (T2) (Bool, T2) => r::Output requires r: Join({T2, {Int where _ == 1}})",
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
    "inferred as forall (T1) (n: T1) => ({UInt where _ < 2 and ys[_]!.0 > n} |=> {Int, Int}) requires Orderable(Int, T1)",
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
// The result of f must be accepted by its domain and reach the result of ap. The
// variant payload can use the callback's domain as its type; there is no need for
// separate parameters for the two arguments within the function.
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
    "inferred as forall (T4, T6, T7, R: T4 => Context, E: T4 => Effect, R1: T6 => Context, E1: T6 => Effect, T1, T2) (T1, T2) => r::Output \
     requires r: Join({T7, {Int where _ == 0}}), T1 <: ((x: T4) => T6 requires R(x) causes E(x)), \
     T1 <: ((x: T6) => T7 requires R1(x) causes E1(x)), T2 <: {`none | `some{T4}}, R(_), R1(_) causes E(_), E1(_)",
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
    "inferred as forall (T1) T1 => Int requires r: Iterable(T1), \
     forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), Write(*))",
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
        Value::int(6),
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
