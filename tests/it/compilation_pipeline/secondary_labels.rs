//! Secondary labels on type errors (`src/ccl/design/diagnostics.md`, "Secondary
//! labels").
//!
//! An error is reported where the failing edge was drawn, and each other position the
//! edge involves is a secondary label: what demanded the type ("required here") and
//! where the value came from ("the value comes from here"). An error a use causes in a
//! polymorphic definition is reported at the use, with a label at the line of the body
//! or the annotation that states the requirement (`docs/chl-spec.md`, "A use that checks
//! compiles").

use std::time::Duration;

use cambra::ccl::context::{CompileError, GlobalContext, compile_program};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::Consumer;
use indoc::indoc;
use rstest_log::rstest;

/// Compile `code`, expect one located inference error, and return the source text its
/// primary label underlines with the source text and wording of each secondary label.
/// Each case asserts both exactly.
fn labels(code: &str) -> (String, Vec<(String, String)>) {
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let program = LoadedProgram::test(code);
    let Err(errs) = compile_program(&mut ctx, &program, consumer) else {
        panic!("expected a compile error, but the program compiled");
    };
    let [CompileError::Infer { span, related, .. }] = errs.as_slice() else {
        panic!("expected one located inference error, got {errs:?}");
    };
    let text = |s: &chl_parser::ast::Span| code[s.start..s.end].to_string();
    (
        text(span),
        related
            .iter()
            .map(|(at, label)| (text(at), label.clone()))
            .collect(),
    )
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::field_an_unannotated_body_reads(
    indoc! {"
        def at(a):
            a.at
        at((sku=2))
    "},
    "at((sku=2))",
    // The field read is tagged at the field's name.
    &[("at", "required here")],
)]
#[case::operator_an_unannotated_body_uses(
    indoc! {"
        def less(a, b):
            a < b
        less([1], [2])
    "},
    "less([1], [2])",
    &[("a < b", "required here")],
)]
// The innermost demand: `f` passes its argument on to `g`, whose body reads the field.
#[case::field_read_by_a_definition_the_body_calls(
    indoc! {"
        def g(p):
            p.at + 1
        def f(q):
            g(q)
        f((sku=1))
    "},
    "f((sku=1))",
    &[("at", "required here")],
)]
#[case::requirement_of_a_requires_clause(
    indoc! {"
        def larger(T, a: T, b: T) => T requires Orderable(T, T):
            a if b < a else b
        larger([1], [2])
    "},
    "larger([1], [2])",
    &[("Orderable(T, T)", "required here")],
)]
#[case::bound_of_a_type_parameter(
    indoc! {"
        def at(T <: {at: Int}, a: T) => Int:
            a.at
        at((sku=2))
    "},
    "at((sku=2))",
    &[("{at: Int}", "required here")],
)]
// The right-hand side's body imposes a requirement the annotation does not state.
#[case::requirement_a_polymorphic_annotation_omits(
    indoc! {"
        def inc(a):
            a + 1
        pick: forall (T) T => T = inc
        1
    "},
    "forall (T) T => T",
    &[("a + 1", "required here")],
)]
// A generator binds its element as a `let` binds its value, so the operator the element
// fails is reported where it stands, as `x = "a"` then `x + 1` is.
#[case::operator_reading_a_comprehension_element(
    "[x + 1 for x in [\"a\", \"b\"]]",
    "x + 1",
    &[],
)]
#[case::value_bound_through_a_let(
    indoc! {"
        def id(v):
            v
        x = id((sku=1))
        x.at
    "},
    "x.at",
    &[("id((sku=1))", "the value comes from here")],
)]
// A use's types fail the body at a position the signature does not show: the error
// is the use's, labelled where the body failed.
#[case::body_a_use_fails_past_its_signature(
    indoc! {r#"
        def f(c, a):
            x = a if c else "s"
            a
        f(True, 2)
    "#},
    "f",
    &[
        (r#"a if c else "s""#, "required here"),
        ("f(True, 2)", "contributes {Int where _ == 2}"),
        (r#"a if c else "s""#, r#"contributes {String where _ == "s"}"#),
    ],
)]
#[case::the_resolution_of_a_function_result_barrier(
    indoc! {"
        def f(x: Int):
            r ^= x
            r ^+ 0
        a = f(1)
        b: {Int where _ == a} = f(2)
        a == b
    "},
    "b: {Int where _ == a} = f(2)",
    &[("r ^+ 0", "the value comes from here")],
)]
// Two calls of a function parameter at different arguments for the parameters `xs`'s type may
// read bound two instances of that type, so the collections they pass meet at no record-time
// join; the conflict is reported where the calls contribute them.
#[case::collections_passed_to_two_instances_of_a_parameter_type(
    indoc! {"
        def outer(h: (lo: Int, y: {Int where _ >= lo}, xs: _) => Int):
            h(0, 0, [1, 2]) + h(1, 1, [1, 2, 3])
        outer(\\lo, y, xs -> sum(xs))
    "},
    "h",
    &[
        ("h(0, 0, [1, 2])", "contributes Array(2, Int)"),
        ("h(1, 1, [1, 2, 3])", "contributes Array(3, Int)"),
    ],
)]
#[case::second_field_of_a_merged_record_demand(
    indoc! {"
        def both(p):
            (p.left, p.right)
        both((left=1))
    "},
    "both((left=1))",
    &[("right", "required here")],
)]
#[case::first_field_of_a_merged_record_demand(
    indoc! {"
        def both(p):
            (p.left, p.right)
        both((right=1))
    "},
    "both((right=1))",
    &[("left", "required here")],
)]
fn an_error_labels_the_positions_its_edge_involves(
    #[case] code: &str,
    #[case] primary: &str,
    #[case] related: &[(&str, &str)],
) {
    let (got_primary, got_related) = labels(code);
    assert_eq!(got_primary, primary, "the error's primary span");
    let got: Vec<(&str, &str)> = got_related
        .iter()
        .map(|(t, l)| (t.as_str(), l.as_str()))
        .collect();
    assert_eq!(got, related);
}

/// A concrete type carries no origin: a value reaching a demand without passing through
/// an inference variable has no stored bound to name where it came from.
#[test]
fn a_concrete_value_meeting_a_demand_directly_has_no_label() {
    let (primary, related) = labels(indoc! {"
        x = (sku=1)
        x.at
    "});
    assert_eq!(primary, "x.at");
    assert!(related.is_empty(), "got {related:?}");
}
