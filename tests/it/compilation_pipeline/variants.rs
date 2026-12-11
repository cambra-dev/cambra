//! Surface variants: the `` `tag(payload) `` constructor and the `match` /
//! `case` block statement, end to end.
//!
//! Surface: `docs/chl-spec.md`, "3.15 Variant constructors".
//! Dispatch: `docs/chl-spec.md`, "4.10 `match` — tag dispatch".
//! Mechanism: `src/ccl/design/lowering.md`, "Variants and match".
//!
//! Two things make these worth pinning end to end rather than at the IR level.
//! First, they are the only path from source to a `Type::Variant`, so the
//! *columnar* representation of a variant value — `Tile::Union`, and in
//! particular a `Unit` payload — had no source-level coverage before this
//! syntax existed. Second, `match` is compiled by two different rules (a scalar
//! scrutinee takes the C-form rather than the in-lambda fan-out), and only a
//! whole-pipeline run distinguishes them.
//!
//! A scalar `match` compiles to the same C-form the scalar guard-`Case` uses, with
//! the boolean gate replaced by the tag projection, so it yields a `Scalar` exactly
//! as `if`/`else` in the same position does.

use std::time::Duration;

use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::Value;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use cambra::ccl::FieldKey;
use cambra::ccl::context::{GlobalContext, compile_program};

use super::helpers::*;

/// A `Value::Union` at the named `tag` carrying `inner`.
fn union(tag: &str, inner: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(tag.into()),
        inner: Box::new(inner),
    }
}

// ---------------------------------------------------------------------------
// Construction
//
// `` `tag(e) `` synthesises the singleton variant `` {`tag{T}} ``, so a bare
// constructor is a one-arm union, found by name rather than by position. The
// backtick is what keeps this distinct from a call to a function named `tag`.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// A payload-carrying constructor, and the nullary form.
#[case("`some(1)", union("some", Value::int(1)))]
#[case("`none", union("none", Value::Unit))]
// `` `tag() `` is the same as `` `tag ``: a tag naming no payload injects `Unit`.
#[case("`none()", union("none", Value::Unit))]
// The payload is an arbitrary expression, not just a literal.
#[case(
    indoc::indoc! {r#"

        a: Int = 20
        `some(a + 1)"#},
    union("some", Value::int(21))
)]
// Tags are structural and undeclared, so any spelling constructs.
#[case("`widget(\"x\")", union("widget", Value::String("x".into())))]
// The payload is itself a variant — tags nest, being ordinary values.
#[case("`some(`none)", union("some", union("none", Value::Unit)))]
fn test_variant_construction(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Columnar representation regressions
//
// A variant's payload column has to agree with the extent-canonical
// representation its consumers build, and the two shapes below are the ones
// where an ad-hoc encoding diverges. Neither was reachable from source before
// `` `tag `` existed, so both are pinned here rather than left to the IR tests.
// ---------------------------------------------------------------------------

/// A **`Unit`-payload variant flowing through a let binding**.
///
/// The binding fans the value out through a `Memo`, which `merge`s the tile it
/// has with the one it fetches — so the payload column built for the value must
/// be the same representation as the empty column built from the `Unit` extent.
/// `Unit`'s canonical column is the dense `Tile::Units(n)`; encoding a
/// singleton `Unit` as a one-element `Variants` column instead makes the merge
/// fail as a mismatched-variant `append`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        x = `none
        x"#},
    union("none", Value::Unit)
)]
// The payload-carrying sibling, whose payload column is canonical either way —
// the control that shows the shape above is specific to the `Unit` payload.
#[case(
    indoc::indoc! {r#"

        x = `some(1)
        x"#},
    union("some", Value::int(1))
)]
// Two hops of let-binding, so the value is memoised more than once.
#[case(
    indoc::indoc! {r#"

        x = `none
        y = x
        y"#},
    union("none", Value::Unit)
)]
fn test_let_bound_variant_payload_column(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **variant broadcast as a conditional's value**.
///
/// The scalar C-form lifts each arm's value over a one-shot driver with
/// `const`, which broadcasts a single-element column to the driver's length. A
/// `Tile::Union` has to broadcast by repeating its tag and its one
/// inhabited arm while leaving the empty arms empty; without that it is a
/// composite column with no `repeat`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        `some(1) if c else `some(2)"#},
    union("some", Value::int(1))
)]
#[case(
    indoc::indoc! {r#"

        c: Bool = False
        `some(1) if c else `some(2)"#},
    union("some", Value::int(2))
)]
// A `Unit` payload in the same position — both column holes at once.
#[case(
    indoc::indoc! {r#"

        c: Bool = True
        `none if c else `none"#},
    union("none", Value::Unit)
)]
// A computed guard rather than a bound boolean.
#[case(
    indoc::indoc! {r#"

        n: Int = 5
        `some(n) if n > 1 else `some(0)"#},
    union("some", Value::int(5))
)]
fn test_conditional_variant_arms(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **`match` as a conditional's guard**: the `match`'s own C-form lands in the gate
/// predicate of each of the conditional's arms, where it selects one value and sweeps nothing.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::first_arm("`a(9) if c else `c(-1)", Value::int(10))]
#[case::nullary_arm("`b if c else `c(-1)", Value::int(20))]
#[case::last_arm("`a(9) if 2 > 3 else `c(-1)", Value::int(10))]
fn test_a_match_as_a_conditional_s_guard(#[case] value: &str, #[case] expected: Value) {
    let code = formatdoc! {"
        def pick(o):
            match o:
                case `a(x):
                    x > 5
                case `b:
                    False
                case `c(y):
                    y < 0

        c = 2 > 1
        v = {value}
        10 if pick(v) else 20
    "};
    check_scalar(&code, expected);
}

// ---------------------------------------------------------------------------
// `match`
//
// A `match` lowers to the scrutinee-`Case` that variant elimination already
// compiles, so it needs no IR node of its own. A scalar scrutinee (no enclosing
// lambda) enters by `const` over a one-shot driver. An eta-expansion
// `s ▷ (λ __scrut → match __scrut { … })` would make the union's domain the
// scrutinee's and require feeding an input-less `iterate`; see
// `src/ccl/design/lowering.md`, "Scalar match encoding".
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// The payload binder is in scope for the arm's body.
#[case(
    indoc::indoc! {r#"

        x = `some(7)
        match x:
            case `some(v):
                v + 1
            case `none:
                0"#},
    Value::int(8)
)]
// The other tag selects the other arm, and a binder-less `case` still matches.
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v + 1
            case `none:
                0"#},
    Value::int(0)
)]
// Arm order does not matter: the arms are tag-disjoint.
#[case(
    indoc::indoc! {r#"

        x = `some(7)
        match x:
            case `none:
                0
            case `some(v):
                v + 1"#},
    Value::int(8)
)]
// A single-arm `match` — the degenerate partition needs no union at all.
#[case(
    indoc::indoc! {r#"

        x = `some(3)
        match x:
            case `some(v):
                v * 10"#},
    Value::int(30)
)]
// The arm body is a block, not just a trailing expression: a `let` then a value.
#[case(
    indoc::indoc! {r#"

        x = `some(4)
        match x:
            case `some(v):
                d = v * 2
                d + 1
            case `none:
                0"#},
    Value::int(9)
)]
// The scrutinee is an expression, not a bound name.
#[case(
    indoc::indoc! {r#"

        match `some(5):
            case `some(v):
                v - 1
            case `none:
                0"#},
    Value::int(4)
)]
// `_` over a payload-carrying tag: there *is* a payload and the arm declines to read
// it. The payload-less spelling `` case `some: `` is a different claim and is rejected
// here — see `test_a_named_payload_is_not_optional`.
#[case(
    indoc::indoc! {r#"

        x = `some(9)
        match x:
            case `some(_):
                1
            case `none:
                0"#},
    Value::int(1)
)]
// The arm body reads an outer binding alongside its payload.
#[case(
    indoc::indoc! {r#"

        k: Int = 100
        x = `some(7)
        match x:
            case `some(v):
                v + k
            case `none:
                k"#},
    Value::int(107)
)]
// A non-`Int` arm result — tag dispatch is value-agnostic.
#[case(
    indoc::indoc! {r#"

        x = `some(1)
        match x:
            case `some(v):
                "yes"
            case `none:
                "no""#},
    Value::String("yes".into())
)]
// The arm value is itself a variant, so the result is a union column.
#[case(
    indoc::indoc! {r#"

        x = `some(2)
        match x:
            case `some(v):
                `some(v * 3)
            case `none:
                `some(0)"#},
    union("some", Value::int(6))
)]
fn test_match_scalar(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// `match` in value position: a block right-hand side, and the one-line form
// (`docs/chl-spec.md`, "The one-line form"). Both wrap the same `Stmt::Match`
// the indented statement builds, so the two spellings and the statement form
// yield one value.
#[rstest]
#[timeout(Duration::from_secs(10))]
// The indented block as an assignment's value.
#[case(
    indoc! {"
        x = `some(7)
        n = match x:
            case `some(v):
                v + 1
            case `none:
                0
        n"},
    Value::int(8)
)]
// The one-line form, parenthesised because the value position has no bracket of
// its own.
#[case(
    indoc! {"
        x = `some(7)
        n = (match x: case `some(v): v + 1 case `none: 0)
        n"},
    Value::int(8)
)]
// A one-line `match` as a call argument — a bracket the source already carries.
#[case(
    indoc! {"
        def double(k):
            k * 2
        x = `none
        double(match x: case `some(v): v case `none: 21)"},
    Value::int(42)
)]
// A nested one-line `match` inside an arm body, under its own bracket.
#[case(
    indoc! {"
        x = `some(`none)
        n = (match x: case `some(w): (match w: case `some(v): v case `none: 3) case `none: 9)
        n"},
    Value::int(3)
)]
fn test_match_as_an_assigned_value(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// `Option(T)` is the nominal type `std` declares, built by `Option::some` and
/// `Option::none` and taken apart by `match` arms naming them.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        x: Option(Int) = Option::some(7)
        match x:
            case Option::some(v):
                v + 1
            case Option::none:
                0"#},
    Value::int(8)
)]
#[case(
    indoc::indoc! {r#"

        x: Option(Int) = Option::none
        match x:
            case Option::some(v):
                v + 1
            case Option::none:
                0"#},
    Value::int(0)
)]
fn test_match_annotated_option(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A `match` whose arms are *not* all reachable is well-typed, not an error.
///
/// Variant width subtyping constrains the scrutinee to a **subtype** of the arms'
/// tag set, so a `match` written for the full `Option` over a scrutinee inference
/// has pinned to one tag is normal code. The unreachable arm is **kept**, not
/// pruned: `variant_project` names the tag it reads, so a tag the column does not
/// carry contributes an empty restriction and the arm is inert. (Pruning is what
/// made `match` on a function parameter miscompile, by narrowing a `Case`'s arm set
/// relative to the enclosing lambda's declared domain.) Its payload binder never
/// received a type bound, and must not surface as an unresolved-variable error.
#[rstest]
#[timeout(Duration::from_secs(10))]
// `x` is `some(Int)`, so the `none` arm is unreachable — and kept, inert.
#[case(
    indoc::indoc! {r#"

        x = `some(1)
        match x:
            case `some(v):
                v
            case `none:
                0"#},
    Value::int(1)
)]
// Several unreachable arms, including ones whose payload is never mentioned.
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v
            case `other(w):
                1
            case `none:
                2"#},
    Value::int(2)
)]
// An unreachable arm that **reads** its binder. Nothing can reach the arm, so no
// value ever flows through `v` — but the read still states what it needs of it,
// and the payload is typed to satisfy that rather than to `Unit`.
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v + v
            case `none:
                7"#},
    Value::int(7)
)]
// The same, drawing on a different requirement: `*` has no `String` row where `+`
// does, so the choice cannot be coming from a fixed default.
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v * v
            case `none:
                8"#},
    Value::int(8)
)]
// A unary read, whose single row forces the choice with nothing else to go on.
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                -v
            case `none:
                9"#},
    Value::int(9)
)]
fn test_match_keeps_unreachable_arms(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// An unreachable arm whose binder is part of the arm's result takes the type the other
/// arm gives that part of the join, here the payload of `` `p ``. Nothing reads `w`, so
/// `unit` would collide with `Int` in the join.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_unreachable_arm_payload_takes_its_type_from_the_join() {
    check_scalar(
        indoc! {r"
            x = `a(1)
            match x:
                case `a(v):
                    `p(v)
                case `b(w):
                    `p(w)
        "},
        union("p", Value::int(1)),
    );
}

/// A definition's arm whose payload is its parameter is reachable. Checking the definition
/// alone, no value reaches the payload, and only `` `b ``, the tag the scrutinee does not
/// carry, is unreachable.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_tag("`a(x)", Value::int(5))]
#[case::a_conditional("`a(x) if x == 3 else `b(2)", Value::int(6))]
fn an_arm_whose_payload_is_a_parameter_is_reachable(
    #[case] scrutinee: &str,
    #[case] expected: Value,
) {
    check_scalar(
        &indoc::formatdoc!(
            r#"
            def f(x):
                match {scrutinee}:
                    case `a(p):
                        5
                    case `b(q):
                        6
            f(2)
            "#
        ),
        expected,
    );
}

/// A variant inside a product joins component by component, with one tag or with two, and
/// whichever arm runs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_tag(
    "(`circle(1), 2) if c else (`circle(5), 3)",
    make_tuple(&[union("circle", Value::int(1)), Value::int(2)])
)]
#[case::two_tags(
    "(`circle(1), 2) if c else (`dot(()), 3)",
    make_tuple(&[union("circle", Value::int(1)), Value::int(2)])
)]
#[case::two_tags_second_arm(
    "(`circle(1), 2) if not c else (`dot(()), 3)",
    make_tuple(&[union("dot", Value::Unit), Value::int(3)])
)]
fn a_product_of_variants_joins(#[case] join: &str, #[case] expected: Value) {
    check_scalar(
        &indoc::formatdoc!(
            r#"
        c = 1 > 0
        {join}
        "#
        ),
        expected,
    );
}

/// A join that gives an unreachable payload a type its own reads reject is a type error.
/// `w + w` admits no `Bool` and no tuple, so the pin keeps to what `+` accepts and the arms
/// collide.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_base("True")]
#[case::a_tuple("(1, 2)")]
fn an_unreachable_arm_payload_its_reads_reject_is_a_type_error(#[case] payload: &str) {
    let program = indoc! {r"
        match x:
            case `a(v):
                `p(v)
            case `b(w):
                `p(w) if w + w == w else `q(1)
    "};
    check_compile_error(
        &indoc::formatdoc!(
            r#"
            x = `a({payload})
            {program}"#
        ),
        "The values that meet here have no common type",
    );
}

/// The **default arm** `case _:` matches whatever the tagged arms did not.
///
/// It needs no tag-complement predicate: it fires exactly when no tagged arm
/// matched, which is precisely the empty-stream case `final_or_default` already
/// handles, so it becomes that operator's default rather than an arm of the union.
///
/// What it *does* need is inference not to require the scrutinee's tags to be a
/// subset of the arms'. With a default arm the arms' variant is marked **open**,
/// dropping the missing-tag rejection while keeping the per-tag payload edge, so a
/// scrutinee carrying tags no arm names is well-typed — without that the default
/// arm would be unreachable by construction.
#[rstest]
#[timeout(Duration::from_secs(10))]
// A tagged arm matches: the default is not reached.
#[case(
    indoc::indoc! {r#"

        x = `some(7)
        match x:
            case `some(v):
                v + 1
            case _:
                0"#},
    Value::int(8)
)]
// No tagged arm matches — the scrutinee's tag is one no arm names, which is the
// case `the default arm exists for and the one the subset rule used to reject.
#[case(
    indoc::indoc! {r#"

        x = `other(5)
        match x:
            case `some(v):
                v + 1
            case _:
                99"#},
    Value::int(99)
)]
// The default arm reads an outer binding rather than a payload (it binds none).
#[case(
    indoc::indoc! {r#"

        k: Int = 42
        x = `other(5)
        match x:
            case `some(v):
                v
            case _:
                k"#},
    Value::int(42)
)]
// Several tagged arms plus a default; a tagged one still wins.
#[case(
    indoc::indoc! {r#"

        x = `b(2)
        match x:
            case `a(v):
                v + 10
            case `b(w):
                w + 20
            case _:
                0"#},
    Value::int(22)
)]
// The arm body is the **bare payload binder**. This is the shape that pins the
// payload edge: with the arms' variant merely related to a common supertype of the
// scrutinee, the binder took no bound from the scrutinee at all and resolved to the
// *default arm's* type instead — so `v` here came out as `0`'s type, not `1`'s. Every
// other case `in this list happens to widen the binder through its own use (`v + 1`
// forces an `Int`), which is why they passed while this did not.
#[case(
    indoc::indoc! {r#"

        x = `a(1)
        match x:
            case `a(v):
                v
            case _:
                0"#},
    Value::int(1)
)]
// The same shape at a non-`Int` payload, so nothing about it is arithmetic-specific.
#[case(
    indoc::indoc! {r#"

        x = `a("hi")
        match x:
            case `a(v):
                v
            case _:
                "no""#},
    Value::String("hi".into())
)]
// An `_` payload beside a default arm: the ignored binder is still typed from the
// scrutinee, and must not be resolved from the default arm either.
#[case(
    indoc::indoc! {r#"

        x = `a(1)
        match x:
            case `a(_):
                7
            case _:
                0"#},
    Value::int(7)
)]
// A default arm on a `match` over a **function parameter**, where the scrutinee is
// still an inference variable when the arms' variant is demanded of it — so the
// openness has to ride the recorded bound rather than being decomposed eagerly.
#[case(
    indoc::indoc! {r#"

        def pick(x):
            match x:
                case `a(v):
                    v
                case _:
                    0
        pick(`a(1))"#},
    Value::int(1)
)]
// A variant payload matched again inside the arm, both levels with a default.
#[case(
    indoc::indoc! {r#"

        x = `a(`b(3))
        match x:
            case `a(inner):
                match inner:
                    case `b(v):
                        v + 1
            case _:
                0"#},
    Value::int(4)
)]
fn test_match_default_arm(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A `match` whose **only** arm is `case _:` dispatches on nothing.
///
/// A tag-less branch is a *fallback*, and with no tagged arm to fall back from
/// there is nothing to fall back over: the value is the default arm's, whatever
/// the scrutinee is. So it lowers to that body rather than to a `Case` — an arm
/// set of size zero is not a partition of anything, and every stage below
/// (the arms' variant, the tag fan-out, the collapse) is defined over a
/// non-empty one.
///
/// The scrutinee is still *typed*, which is the reason it stays in the tree at
/// all: a `match` over a name that does not exist is an error here as anywhere.
/// It is not *constrained*, though — a default-only `match` says nothing about
/// its scrutinee's shape, so a non-variant one is fine.
#[rstest]
#[timeout(Duration::from_secs(10))]
// A variant scrutinee, whose tag no arm names.
#[case(
    indoc::indoc! {r#"

        x = `some(1)
        match x:
            case _:
                7"#},
    Value::int(7)
)]
// A non-variant scrutinee. No arm names a tag, so nothing demands one.
#[case(
    indoc::indoc! {r#"

        x = 5
        match x:
            case _:
                7"#},
    Value::int(7)
)]
// The arm reads an outer binding; the scrutinee decides nothing.
#[case(
    indoc::indoc! {r#"

        k: Int = 3
        match `a(99):
            case _:
                k + 4"#},
    Value::int(7)
)]
fn test_match_with_only_a_default_arm(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The scrutinee of a default-only `match` is typed, not discarded.
#[test]
fn test_default_only_match_still_types_its_scrutinee() {
    let mut ctx = GlobalContext::default();
    assert!(
        compile_program(
            &mut ctx,
            &LoadedProgram::test(indoc::indoc! {r#"
                match nope:
                    case _:
                        0"#})
        )
        .is_err(),
        "an unbound scrutinee is an error even when no arm reads it"
    );
}

/// `match` on a **function parameter**.
///
/// A `def` whose body matches on its parameter is a UDF with a non-enumerable
/// domain, so it must be *inlined at its call sites* rather than tabulated: op
/// conversion materialises a `let`-bound function as a `DataFunction` table by
/// enumerating its domain, and a variant of `Int` has no enumeration. The applied
/// argument then threads in as the fan-out's input, which is what `Apply` already
/// does for every other morphism.
#[rstest]
#[timeout(Duration::from_secs(10))]
// One call site.
#[case(
    indoc::indoc! {r#"

        def pick(x):
            match x:
                case `a(v):
                    v
                case `b(w):
                    w + 100
        pick(`a(1))"#},
    Value::int(1)
)]
// **Two call sites with different tags** — each arm is selected by a different
// caller, so this is the N-arm fan-out actually dispatching: 1 + (2 + 100).
#[case(
    indoc::indoc! {r#"

        def pick(x):
            match x:
                case `a(v):
                    v
                case `b(w):
                    w + 100
        pick(`a(1)) + pick(`b(2))"#},
    Value::int(103)
)]
// A non-`Int` payload, to pin that nothing here is arithmetic-specific.
#[case(
    indoc::indoc! {r#"

        def pick(x):
            match x:
                case `a(v):
                    v
                case `b(w):
                    w
        pick(`a("hello"))"#},
    Value::String("hello".into())
)]
fn test_match_on_parameter(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A function-typed parameter applied to a payload taken out of a `match` on another
/// parameter.
///
/// A-normalization names a compound argument (here the constructor `` `some(2) ``), so the
/// call's argument tuple reaches inlining as ``let __anf = `some(2) in (λ x → x * 10,
/// __anf)``. Beta reduction floats that `Let` out of the argument, leaving each read of a
/// parameter a projection of the bare tuple, which `simplify` folds. Substituting the whole
/// argument instead leaves `f` as `(let … in (λ x → x * 10, __anf)).0`, and op-conversion
/// compiles the lambda inside that tuple as a value: `zip requires an input operator`. The
/// `match` is not needed for that: the last case applies `f` directly.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc! {r"
        def ap(f, b):
            match b:
                case `some(v):
                    f(v)
                case `none:
                    0

        ap(\x -> x * 10, `some(2))
    "},
    Value::int(20)
)]
// The other arm, taken.
#[case(
    indoc! {r"
        def ap(f, b):
            match b:
                case `some(v):
                    f(v)
                case `none:
                    0

        ap(\x -> x * 10, `none)
    "},
    Value::int(0)
)]
// The payload bound by an assignment from the `match`, then applied.
#[case(
    indoc! {r"
        def ap(f, b):
            y = match b:
                case `some(v):
                    v
                case `none:
                    0
            f(y)

        ap(\x -> x * 10, `some(2))
    "},
    Value::int(20)
)]
// A named `def` passed for `f` instead of a lambda.
#[case(
    indoc! {r"
        def times_ten(x):
            x * 10

        def ap(f, b):
            match b:
                case `some(v):
                    f(v)
                case `none:
                    0

        ap(times_ten, `some(2))
    "},
    Value::int(20)
)]
// `f` read twice, beside a compound argument nested in a constructor.
#[case(
    indoc! {r"
        def ap(f, b):
            match b:
                case `some(v):
                    f(f(v))
                case `none:
                    0

        ap(\x -> x + 1, `some(2 + 3))
    "},
    Value::int(7)
)]
// No `match`: the same `Let`-wrapped argument tuple, with `f` applied directly.
#[case(
    indoc! {r"
        def ap(f, x):
            f(x)

        ap(\x -> x * 10, 2 + 3)
    "},
    Value::int(50)
)]
fn test_function_parameter_beside_a_compound_argument(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A default arm on a `match` over a **field** of a parameter, whose value carries a
/// tag no arm names.
///
/// The parameter's domain is a negative position, so its reading is the meet of both
/// sides (`src/ccl/design/type-inference.md`, "The collapse happens at the position"),
/// and that meet keeps the value's tags and closes the open demand's marker
/// (`a_settled_negative_position_keeps_a_closed_side_s_tags`). The default arm is
/// compiled from the `Case`, `final_or_default`'s default, as above.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc! {r#"
        def pick(r):
            match r.v:
                case `a(n):
                    n
                case _:
                    0
        pick((v=`b(5)))
    "#},
    Value::int(0)
)]
// The named arm still matches.
#[case(
    indoc! {r#"
        def pick(r):
            match r.v:
                case `a(n):
                    n + 1
                case _:
                    0
        pick((v=`a(5)))
    "#},
    Value::int(6)
)]
fn test_default_arm_under_a_record_field(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Variant *types*
//
// `` {`tag{T} | `tag2} `` is the structural variant type. `|` lexes as the
// logical-or operator, so the arms arrive as a `|`-chain, and the backtick is
// what says they are tags rather than a disjunction — the same marker a term
// uses, so nothing here depends on being in type position.
//
// Arms canonicalize into name order, which is what makes a hand-written
// `` {`some{T} | `none} `` *the same type* as `Option(T)` rather than a
// look-alike.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// A payload arm and a nullary arm, against the value each admits.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        x: {`some{Int} | `none} = `some(n)
        x"#},
    union("some", Value::int(1))
)]
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `none
        x"#},
    union("none", Value::Unit)
)]
// Arm order is not part of the type: the tags canonicalize by name.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        x: {`none | `some{Int}} = `some(n)
        x"#},
    union("some", Value::int(1))
)]
// More than two arms, with distinct payload types.
#[case(
    indoc::indoc! {r#"

        x: {`a{Int} | `b{String} | `c} = `b("s")
        x"#},
    union("b", Value::String("s".into()))
)]
// A payload that is itself a variant type.
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        x: {`outer{`some{Int} | `none} | `done} = `outer(`some(n))
        x"#},
    union("outer", union("some", Value::int(1)))
)]
fn test_variant_type_annotation(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A variant type is interchangeable with the `Option(T)` abbreviation for the
/// same tags — it is not a distinct type that happens to have the same arms — so
/// `match` dispatches over it exactly as it does over an annotated `Option`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        n: Int = 1
        x: {`some{Int} | `none} = `some(n)
        match x:
            case `some(v):
                v
            case `none:
                0"#},
    Value::int(1)
)]
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `none
        match x:
            case `some(v):
                v
            case `none:
                0"#},
    Value::int(0)
)]
fn test_variant_type_dispatches_like_option(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The **bounded** form (`x <: T`) keeps the value's own type where the exact form
/// binds *at* the annotation, and for a variant that difference is the **tag set**: a
/// one-arm value annotated at the two-arm type is still a one-arm value, so a `match`
/// need only handle the tag it actually carries.
///
/// Design: `src/ccl/design/type-inference.md`, "Annotation kinds: exact and bounded".
/// The type-level halves of this contrast — which tags each form leaves on the binder,
/// and the singleton payload only the bounded form keeps — are in `type_check.rs`'s
/// `annotation_kinds`; here it is the end-to-end value.
#[rstest]
#[timeout(Duration::from_secs(10))]
// The bound is a *bound*: the value still has to be admitted by it, so the same
// payload and tag checks apply. What it does not do is replace the value's type.
#[case(
    indoc::indoc! {r#"

        x <: {`some{Int} | `none} = `some(1)
        x"#},
    union("some", Value::int(1))
)]
// One arm suffices, because `x` carries one tag. The exact form of the same program
// is a rejection — see `test_variant_type_rejections`.
#[case(
    indoc::indoc! {r#"

        x <: {`some{Int} | `none} = `some(1)
        match x:
            case `some(v):
                v"#},
    Value::int(1)
)]
// Handling more tags than the value carries stays legal under either form: the extra
// arm is unreachable and kept.
#[case(
    indoc::indoc! {r#"

        x <: {`some{Int} | `none} = `none
        match x:
            case `some(v):
                v
            case `none:
                0"#},
    Value::int(0)
)]
// At a parameter, where the same asymmetry motivated the split.
#[case(
    indoc::indoc! {r#"

        def f(v <: {`some{Int} | `none}):
            match v:
                case `some(w):
                    w + 1
        f(`some(1))"#},
    Value::int(2)
)]
fn test_bounded_variant_annotation(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The annotation is a real constraint: a value carrying a tag the type does not
/// name, or the wrong payload for a tag it does, is an annotation mismatch.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `some("s")
        x"#}
)]
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `other(1)
        x"#}
)]
// Tags are compared as written, so a differently-cased tag is a *different*
// tag, not the same one spelled wrong.
#[case(
    indoc::indoc! {r#"

        x: {`Some{Int} | `none} = `some(1)
        x"#}
)]
// A tag names one payload type, so an arm set that repeats a tag has no
// meaning to lower to.
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `some{String}} = `some(1)
        x"#}
)]
// A multi-field arm stores a tuple; a bare `Int` is not one.
#[case(
    indoc::indoc! {r#"

        x: {`some{Int, String} | `none} = `some(1)
        x"#}
)]
// The **bounded** form bounds rather than replaces, and a bound is still checked: a
// tag the type does not name, or the wrong payload for one it does, fails exactly as
// under the exact form.
#[case(
    indoc::indoc! {r#"

        x <: {`some{Int} | `none} = `other(1)
        x"#}
)]
#[case(
    indoc::indoc! {r#"

        x <: {`some{Int} | `none} = `some("s")
        x"#}
)]
// The other direction of the contrast in `test_bounded_variant_annotation`: an
// **exact** annotation makes the binder the two-arm type, so a `match` handling only
// `` `some `` leaves `` `none `` unhandled — the same program is accepted with `<:`.
#[case(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `some(1)
        match x:
            case `some(v):
                v"#}
)]
fn test_variant_type_rejections(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    assert!(
        compile_program(&mut ctx, &LoadedProgram::test(code)).is_err(),
        "expected a diagnostic for `{code}`"
    );
}

/// A tag's payload is not optional to *mention*: `` case `tag: `` says the tag carries
/// nothing, and `` `some{Int} `` and `` `some `` are different types, so it does not
/// match a tag that carries one. `` case `tag(_): `` is the spelling for "there is a
/// payload and this arm does not read it".
///
/// The distinction is the absence of a silent conversion, so the check is a real
/// constraint on the arm rather than a lint: an arm naming no payload constrains that
/// payload to `Unit`, and the diagnostic names the arm.
///
/// Surface: `docs/chl-spec.md`, "4.10 `match` — tag dispatch".
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::informative_payload(
    indoc::indoc! {r#"

        x = `some(9)
        match x:
            case `some:
                1
            case `none:
                0"#}
)]
// Also when the tag comes from an annotation rather than from a constructed value.
#[case::annotated_informative_payload(
    indoc::indoc! {r#"

        x: {`some{Int} | `none} = `none
        match x:
            case `some:
                1
            case `none:
                0"#}
)]
// `_` is not a name: an arm that declines to read its payload cannot then read it.
#[case::underscore_is_not_readable(
    indoc::indoc! {r#"

        x = `some(9)
        match x:
            case `some(_):
                _ + 1
            case `none:
                0"#}
)]
fn test_a_named_payload_is_not_optional(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    assert!(
        compile_program(&mut ctx, &LoadedProgram::test(code)).is_err(),
        "expected a diagnostic for `{code}`"
    );
}

/// The payload-less form over a tag that really carries nothing, which is what it is
/// for — and `_` over the same tag, which claims nothing and is equally fine.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v
            case `none:
                0"#},
    Value::int(0)
)]
#[case(
    indoc::indoc! {r#"

        x = `none
        match x:
            case `some(v):
                v
            case `none(_):
                0"#},
    Value::int(0)
)]
fn test_empty_payload_arm_matches_a_payload_less_tag(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A `match` arm body that uses its payload at the **wrong type** is rejected, and
/// the presence of a `case _:` makes no difference.
///
/// This is the other half of the payload edge. The default arm relaxes the *tag set*
/// — the scrutinee may carry tags no arm names — and nothing else: a tag both sides
/// do share still constrains its payload into the binder, so misusing that payload is
/// as much an error with a default arm as without one. Relating both sides to a common
/// supertype instead dropped the edge, and with it the check: the body's own use pinned
/// the binder unopposed, and the mismatch surfaced only as an internal failure after
/// lambda elimination rather than as a diagnostic.
#[rstest]
#[timeout(Duration::from_secs(10))]
// A `String` payload used arithmetically, with a default arm.
#[case(
    indoc::indoc! {r#"

        x = `a("hi")
        match x:
            case `a(v):
                v + 1
            case _:
                0"#}
)]
// The control: the same misuse with no default arm, which was always rejected.
#[case(
    indoc::indoc! {r#"

        x = `a("hi")
        match x:
            case `a(v):
                v + 1"#}
)]
// The mirror — an `Int` payload used as a string, with a default arm.
#[case(
    indoc::indoc! {r#"

        x = `a(1)
        match x:
            case `a(v):
                v + "s"
            case _:
                "z""#}
)]
fn test_match_arm_payload_misuse_is_rejected(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    assert!(
        compile_program(&mut ctx, &LoadedProgram::test(code)).is_err(),
        "expected a diagnostic for `{code}`"
    );
}

/// `|` in *term* position is still logical or — the type reading is positional,
/// so giving variant types a spelling took nothing away from expressions.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        a: Bool = True
        b: Bool = False
        (a | b)"#},
    Value::Bool(true)
)]
#[case(
    indoc::indoc! {r#"

        a: Bool = False
        b: Bool = False
        (a | b)"#},
    Value::Bool(false)
)]
fn test_pipe_is_still_logical_or(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **variant-valued mutable variable**.
///
/// A mutable variable's seed and its writes are *alternatives at one position*,
/// exactly as a conditional's arms are, so the variable's value space is their
/// **join** — and every emission has to be built at that joined space rather than at
/// the width of whichever alternative occurred. A `` `none `` seed with `` `some ``
/// writes is the two-tag sum with the arm that did not occur left empty; building a
/// column from the surviving value alone would carry only its own tag and fail to
/// conform to the variable's own tiling.
///
/// The variant elimination stack covers that law at the `ExtractFinal` boundary (its
/// two emission paths *are* the seed and the writes). These are the surface
/// spellings of it, which only became writable with `` `tag(payload) `` — every one of
/// them used to fail, the same-tag case `as a mismatched-variant `append` and the
/// rest as a tiling mismatch.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Same tag on the seed and on every write: the arm set never grows.
#[case(
    indoc::indoc! {r#"

        acc: Mut({`some{Int} | `none}) := `some(0)
        for i in [1, 2, 3]:
            acc := `some(i)
        acc"#},
    union("some", Value::int(3))
)]
// A `` `none `` seed with `` `some `` writes — the seed is the *other* arm, so the value
// space is the join and the emitted column has to carry both tags.
#[case(
    indoc::indoc! {r#"

        acc: Mut({`some{Int} | `none}) := `none
        for i in [1, 2, 3]:
            acc := `some(i)
        acc"#},
    union("some", Value::int(3))
)]
// A conditional write choosing between the two tags per iteration.
#[case(
    indoc::indoc! {r#"

        acc: Mut({`some{Int} | `none}) := `none
        for i in [1, 2, 3]:
            acc := `some(i) if i > 2 else `none
        acc"#},
    union("some", Value::int(3))
)]
// The last write takes the *other* tag, so the surviving value is the seed's arm
// rather than the one the writes mostly used.
#[case(
    indoc::indoc! {r#"

        acc: Mut({`some{Int} | `none}) := `some(0)
        for i in [1, 2, 3]:
            acc := `some(i) if i < 3 else `none
        acc"#},
    union("none", Value::Unit)
)]
// No annotation: the variable's variant type is inferred from seed and writes.
#[case(
    indoc::indoc! {r#"

        acc := `some(0)
        for i in [1, 2, 3]:
            acc := `some(i)
        acc"#},
    union("some", Value::int(3))
)]
// A nominal `Option` held in a mutable variable is one type, whatever its seed and
// writes build, and is held as the same union.
#[case(
    indoc::indoc! {r#"

        acc: Mut(Option(Int)) := Option::none
        for i in [1, 2, 3]:
            acc := Option::some(i) if i > 2 else Option::none
        acc"#},
    union("some", Value::int(3))
)]
fn test_variant_valued_mut_var(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **multi-arm `match` over a conditionally-built collection**.
///
/// The case where a fed stream's own index set is a *coproduct*. A
/// conditional-element comprehension (`[a if g else b for x in xs]`) is a
/// `Copair`, so `ys` is keyed by `Variant({Index(i): {D | π̂ᵢ}})` rather than by
/// `D`; the two-arm `match` then flat-merges a stream whose positions are
/// `Union { tag, inner }` rather than bare `UInt`s. Reassembling those needs only
/// the order `Value` already defines on a tagged pair — see `flat_merge` in
/// `src/interpreter/tile_operators/union.rs`.
///
/// Every type here is consistent, which is why the fix was in the merge and not in
/// the producer: the join's operands share the *element* variant, and `sum` accepts
/// the coproduct index set. Emitting a `DisjointJoin` from the comprehension
/// instead would need an inference rule for a pre-inference birth site — its domain
/// variable carries only lower bounds while a domain sits in negative position — the
/// same missing construction as [The domain join is a Σ](../../src/ccl/design/type-inference.md#the-domain-join-is-a-σ).
///
/// Bounding cases either side: a **one-arm** `match` over the same source builds no
/// merge at all, and a multi-arm `match` over an unconditional comprehension keeps
/// plain `UInt` positions
/// ([`test_multi_arm_match_over_plain_collection`]).
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_match_over_conditional_collection() {
    let code = indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
                case `b(w):
                    w + 100
        xs = [1, 2]
        ys = [`a(v) if v > 1 else `a(0) for v in xs]
        sum([unwrap(m) for m in ys])"#};
    check_scalar(code, Value::int(2));
}

/// Control for [`test_match_over_conditional_collection`]: the same two-arm `match`
/// over an **unconditional** source compiles and runs, so the blocker is the
/// copairing's domain and not the multi-arm fan-out.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_multi_arm_match_over_plain_collection() {
    let code = indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
                case `b(w):
                    w + 100
        xs = [1, 2]
        ys = [`a(v) for v in xs]
        sum([unwrap(m) for m in ys])"#};
    check_scalar(code, Value::int(3));
}

/// A **list literal of variants**.
///
/// Two things had to be true for this, and neither is variant-specific. A variant
/// constructor has to count as a constant *value former* — it is one exactly when
/// its payload is, so it recurses like a tuple or a record. And the list's element
/// extent has to come from its **declared type** rather than from the element
/// values: one value knows only the arm it occupies, not the arm set it belongs to,
/// so only the type carries the merged arm set that a mixed-tag list needs.
#[rstest]
#[timeout(Duration::from_secs(10))]
// One tag throughout.
#[case(
    indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
        xs = [`a(1), `a(2)]
        sum([unwrap(m) for m in xs])"#},
    Value::int(3)
)]
// **Mixed tags in one literal** — the case `a per-element extent cannot describe.
#[case(
    indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
                case `b(w):
                    w + 100
        xs = [`a(1), `b(2)]
        sum([unwrap(m) for m in xs])"#},
    Value::int(103)
)]
// A `Unit`-payload arm alongside a payload-carrying one.
#[case(
    indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
                case `none:
                    7
        xs = [`a(1), `none]
        sum([unwrap(m) for m in xs])"#},
    Value::int(8)
)]
// A nested variant payload, so the constant recursion is exercised.
#[case(
    indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(i):
                    match i:
                        case `b(v):
                            v
        xs = [`a(`b(4))]
        sum([unwrap(m) for m in xs])"#},
    Value::int(4)
)]
// Two levels of nesting: A-normalization names each payload, so the element holds
// a chain of two bindings and the flattening has to reach both.
#[case(
    indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(i):
                    match i:
                        case `b(j):
                            match j:
                                case `c(v):
                                    v
        xs = [`a(`b(`c(4)))]
        sum([unwrap(m) for m in xs])"#},
    Value::int(4)
)]
fn test_list_literal_of_variants(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A **one-arm** variant type is the general form with one arm.
///
/// The backtick is what makes a type a variant, so the arm count carries no
/// syntactic weight: `` {`a{Int}} `` needs neither a second arm nor a
/// disambiguating comma, unlike the one-*tuple* type it shares a bracket with.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc::indoc! {r#"
    x: {`a{Int}} = `a(1)
    x"#}, union("a", Value::int(1)))]
// The nullary arm both ways: bare, and with its unit payload written out. Those
// agree because the empty product *is* unit, so the two spell one type.
#[case(indoc::indoc! {r#"
    x: {`a} = `a
    x"#}, union("a", Value::Unit))]
#[case(indoc::indoc! {r#"
    x: {`a{}} = `a
    x"#}, union("a", Value::Unit))]
// A one-arm variant inside `Mut(…)`, which reaches the annotation reader by a
// different path than a plain binding.
#[case(
    indoc::indoc! {r#"

        acc: Mut({`a{Int}}) := `a(0)
        for i in [1, 2]:
            acc := `a(i)
        acc"#},
    union("a", Value::int(2))
)]
// A `|`-chain nested as a one-arm variant's payload. The inner variant reuses
// the arm's braces rather than doubling them — the form `Type`'s `Display`
// emits, so a printed type reads back.
#[case(
    indoc::indoc! {r#"
        x: {`a{`some{Int} | `none}} = `a(`some(1))
        x"#},
    union("a", union("some", Value::int(1)))
)]
// A tag's braces are the payload type's own, elided, so the one-tuple's comma is
// what makes this a one-tuple payload — `` `a{Int} `` (above) is a bare `Int`.
// The distinction is carried by the same comma at both levels: the payload term
// takes it too.
#[case(
    indoc::indoc! {r#"
        x: {`a{Int,}} = `a((1,))
        x"#},
    union("a", make_tuple(&[Value::int(1)]))
)]
#[case(
    indoc::indoc! {r#"
        x: {`a{Int,}} = `a(1,)
        x"#},
    union("a", make_tuple(&[Value::int(1)]))
)]
// The tag's parens are the product term's, so a constructor reads like a call:
// several values need no second bracket, and a record payload is written once.
#[case(indoc::indoc! {r#"
    x: {`a{Int, Bool}} = `a(1, True)
    x"#}, union("a", make_tuple(&[Value::int(1), Value::Bool(true)])))]
fn test_one_arm_variant_type(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A one-arm annotation is a real constraint, and a name with no backtick is
/// still a **type** — which is what keeps `List(T)`, `Option(T)` and a
/// misspelled `Itn` from being read as tags.
#[rstest]
#[timeout(Duration::from_secs(10))]
// The value carries a tag the one-arm type does not name.
#[case(indoc::indoc! {r#"
    x: {`a{Int}} = `b(1)
    x"#})]
// The right tag, the wrong payload.
#[case(r#"x: {`a{Int}} = `a("s")"#)]
// An unknown name in type position is an unknown type, whatever its case — the
// backtick, not the capitalisation, is what would have made it a tag.
#[case(indoc::indoc! {r#"
    x: Itn = 5
    x"#})]
#[case(indoc::indoc! {r#"
    x: itn = 5
    x"#})]
// A variant type is delimited: without the braces there is nothing to say where
// the `|`-chain ends, so a bare arm is not a type.
#[case(indoc::indoc! {r#"
    x: `a = `a
    x"#})]
#[case(indoc::indoc! {r#"
    x: `some{Int} | `none = `none
    x"#})]
// Arms are `|`-separated. A comma makes this a *tuple* of variant types, which
// is a different type and is rejected rather than quietly accepted.
#[case(indoc::indoc! {r#"
    x: {`a{Int}, `b} = `a(1)
    x"#})]
// Braces after a tag are its field list, and parens carry a value: neither form
// works in the other's position.
#[case(indoc::indoc! {r#"
    x: {`a(Int)} = `a(1)
    x"#})]
#[case(indoc::indoc! {r#"
    x = `a{Int}
    x"#})]
fn test_one_arm_variant_type_rejections(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    assert!(
        compile_program(&mut ctx, &LoadedProgram::test(code)).is_err(),
        "expected a diagnostic for `{code}`"
    );
}

/// A demand that admits further tags says so in the diagnostic.
///
/// The `Openness` marker is inference-internal, but a diagnostic naming the
/// demand is the one place it has to be *visible*: an arm set the scrutinee
/// merely failed to be a subtype of reads very differently from one it failed to
/// match exactly, and the trailing `| ‹more arms›` distinguishes them. The rendering
/// exists on `Type` either way; what this pins is that openness survives the
/// compact/coalesce round-trip every reported type goes through, which is the
/// step that would silently close it.
#[test]
fn test_open_demand_describes_further_arms_in_a_diagnostic() {
    let mut ctx = GlobalContext::default();
    let code = indoc! {"
        x = True
        match x:
            case `a(v):
                v
            case _:
                99
    "};
    let Err(errs) = compile_program(&mut ctx, &LoadedProgram::test(code)) else {
        panic!("a Bool is not a variant, so the scrutinee constraint must fail");
    };
    let err = format!("{errs:?}");
    assert!(
        err.contains("| ‹more arms›}"),
        "the demand admits tags it does not list, and should render as a partial \
         arm set; got: {err}"
    );
}

/// Two call sites of a **`match`-on-parameter UDF**, which used to panic at the
/// post-inference consistency wall.
///
/// The cause was **order-dependent specialization**, on `main` and independent of
/// this surface: the first clone of a generalized definition got a domain widened
/// by the join of *every* use's demand. A too-wide domain is normally invisible
/// under contravariance; a two-arm `Case` made it observable, because the dead
/// arm's binder took its type from that widened payload, entered the arms' join,
/// and so disagreed with a codomain that *is* per-instance — `expected Int, found 1`.
///
/// Four conditions were each necessary, which is what placed the defect there
/// rather than in this surface: **two or more arms** (with one there is no join to
/// pollute — [`test_single_arm_match_udf_takes_two_call_sites`]), **two or more
/// call sites** (not because they differ — two calls with the same literal failed
/// too), **a singleton-typed payload** (a computed one made the join a no-op), and
/// **both results consumed**.
///
/// The widening is fixed, so this now compiles and runs; the case is kept because
/// those four conditions are what make the interaction observable at all, and
/// nothing else in the suite lines them up.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_two_call_sites_of_a_match_udf() {
    let code = indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
                case `b(w):
                    w
        p = unwrap(`a(1))
        q = unwrap(`a(2))
        p + q"#};
    check_scalar(code, Value::int(3));
}

/// Control for [`test_two_call_sites_of_a_match_udf`]: a **single-arm** `match`
/// on a parameter takes two call sites — even at different payload types — because
/// the arm compiles on its own, with no merge node carrying a joined result type for
/// the rebuilt singleton to disagree with.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_single_arm_match_udf_takes_two_call_sites() {
    let code = indoc::indoc! {r#"

        def unwrap(m):
            match m:
                case `a(v):
                    v
        p = unwrap(`a(1))
        q = unwrap(`a("s"))
        p"#};
    check_scalar(code, Value::int(1));
}

// A `match` arm that does not mention its payload binder is a constant function
// of it, and `elim_lambda`'s constant rule lifts the body whole. The `match`-arm
// rule walks what `elim_lambda` returns, as every caller does; without that
// walk an arm computing over a name bound outside the `match` reaches operator
// conversion as the `BinOp` it was written as. All three `match` spellings
// route through that rule.
#[rstest]
#[timeout(Duration::from_secs(10))]
// On the right of an assignment.
#[case(indoc! {"
    base = 3
    t = match `some(3):
            case `some(n):
                base + n
            case `none:
                base + 0
    t"}, Value::int(6))]
// As the program's final expression.
#[case(indoc! {"
    base = 3
    match `some(3):
        case `some(n):
            base + n
        case `none:
            base + 0"}, Value::int(6))]
// The one-line form.
#[case(indoc! {"
    base = 3
    t = (match `none: case `some(n): base + n case `none: base * 2)
    t"}, Value::int(6))]
// The arm the scrutinee does not take is the computing one.
#[case(indoc! {"
    base = 10
    t = match `none:
            case `some(n):
                base + n
            case `none:
                base * 2
    t"}, Value::int(20))]
// Nested: the outer arm is binder-free, and the `match` inside it is what the
// lift has to reach.
#[case(indoc! {"
    base = 4
    t = match `some(1):
            case `some(n):
                match `none:
                    case `some(m):
                        m
                    case `none:
                        base + 1
            case `none:
                0
    t"}, Value::int(5))]
fn test_const_lifted_arm_is_point_free(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A `match` in a for-loop body dispatches on `variant_is` guards, so its arms
// are the boolean-guard `Case` an `if` chain builds and the writer decision
// merges them the same way.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    for m in [`a, `b, `a]:
        match m:
            case `a:
                acc += 1
            case `b:
                acc += 10
    acc"}, Value::int(12))]
// `case _:` is already the fallback the trailing `true` guard names.
#[case(indoc! {"
    acc := 0
    for m in [`a, `b, `a]:
        match m:
            case `a:
                acc += 1
            case _:
                acc += 10
    acc"}, Value::int(12))]
// An arm that does not write an accumulator is that accumulator's carry
// position, as an `if` without an `else` is. Each arm here writes one of the
// two, so each is a non-writing arm for the other.
#[case(indoc! {"
    acc := 0
    other := 0
    for m in [`a, `b, `a]:
        match m:
            case `a:
                acc += 1
            case `b:
                other += 100
    acc"}, Value::int(2))]
#[case(indoc! {"
    acc := 0
    other := 0
    for m in [`a, `b, `a]:
        match m:
            case `a:
                acc += 1
            case `b:
                other += 100
    other"}, Value::int(100))]
fn test_match_in_a_for_loop_body(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// An arm reading its payload projects it out of the scrutinee, inside a writer
// body whose driver reclaims the prefix it has consumed. The projection narrows
// the domain but preserves keys, so it forwards that release to the scrutinee
// rather than refusing it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    for m in [`a(2), `b(3), `a(5)]:
        match m:
            case `a(n):
                acc += n
            case `b(k):
                acc += k
    acc"}, Value::int(10))]
fn test_match_arm_reading_its_payload_in_a_loop(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A `<<` feed inside a `match` arm in a for-loop body. With no accumulator the
// loop's feeds fan out one refined-source channel per arm, so an arm's value may
// read its payload — the arm's channel is the source restricted to that arm's
// positions, and the projection answers over exactly those.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    o: Feed(_)
    for m in [`a(2), `b(3), `a(5)]:
        match m:
            case `a(n):
                o << n
            case `b(k):
                o << k * 100
    sum(o)"}, Value::int(307))]
// The `case _:` fallback feeds too, so the fan-out spans a tagged arm and the
// default one.
#[case(indoc! {"
    o: Feed(_)
    for m in [`a(2), `b(3), `a(5)]:
        match m:
            case `a(n):
                o << n
            case _:
                o << 100
    sum(o)"}, Value::int(107))]
fn test_feed_inside_a_match_arm_fans_out_per_arm(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// An arm's inner loop that reads nothing of the scrutinee runs only at the positions
// carrying the arm's tag. The inner collection is constant in the outer element, and
// simplification keeps the arm's lookup as a gate beside it rather than enumerating every
// outer position (`simplify::narrows_keys`, `try_uncurry_curried`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::no_position_carries_the_tag(indoc! {"
    vs = [`a(1) if x > 0 else `b(2) for x in [0]]
    out: Feed(_)
    for v in vs:
        match v:
            case `a(_):
                for y in [10, 20]:
                    out << y
            case `b(_):
                for _ in [0, 0]:
                    pass
    sum(out)"}, Value::int(0))]
#[case::some_positions_carry_the_tag(indoc! {"
    vs = [`a(1) if x > 0 else `b(2) for x in [0, 1, 2, 0]]
    out: Feed(_)
    for v in vs:
        match v:
            case `a(_):
                for y in [10, 20]:
                    out << y
            case `b(_):
                for _ in [0, 0]:
                    pass
    sum(out)"}, Value::int(60))]
#[case::a_nest_of_two_inner_loops(indoc! {"
    vs = [`a(1) if x > 0 else `b(2) for x in [0, 1, 0]]
    out: Feed(_)
    for v in vs:
        match v:
            case `a(_):
                for y in [10, 20]:
                    for z in [1, 2, 3]:
                        out << y * z
            case `b(_):
                for _ in [0, 0]:
                    for _ in [0, 0, 0]:
                        pass
    sum(out)"}, Value::int(180))]
fn test_an_arm_s_constant_inner_loop_runs_at_its_tag_only(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

// A loop without `yield` is a statement, and its value is `Unit` wherever it stands. An arm
// that runs one joins an arm that does nothing or runs a loop of another length: in a loop
// body under a `match` or an `if`, at the top level, and as a function body's value
// (`src/ccl/design/lowering.md`, "Generator functions and feed-only loops").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::beside_a_pass_arm(indoc! {"
    vs = [`a(1) if x > 0 else `b(2) for x in [0, 1, 0]]
    out: Feed(_)
    for v in vs:
        match v:
            case `a(_):
                for y in [10, 20]:
                    out << y
            case `b(_):
                pass
    sum(out)"}, Value::int(30))]
#[case::beside_a_loop_of_another_length(indoc! {"
    vs = [`a(1) if x > 0 else `b(2) for x in [0, 1, 0]]
    out: Feed(_)
    for v in vs:
        match v:
            case `a(_):
                for y in [10, 20]:
                    out << y
            case `b(_):
                for y in [1, 2, 3]:
                    out << y
    sum(out)"}, Value::int(42))]
#[case::under_an_if_with_no_else(indoc! {"
    out: Feed(_)
    for x in [0, 1, 0]:
        if x > 0:
            for y in [10, 20]:
                out << y
    sum(out)"}, Value::int(30))]
#[case::under_an_if_with_a_pass_else(indoc! {"
    out: Feed(_)
    for x in [0, 1, 0]:
        if x > 0:
            for y in [10, 20]:
                out << y
        else:
            pass
    sum(out)"}, Value::int(30))]
#[case::in_a_top_level_match(indoc! {"
    v = `a(1) if 1 > 0 else `b(2)
    out: Feed(_)
    match v:
        case `a(_):
            for y in [10, 20]:
                out << y
        case `b(_):
            pass
    sum(out)"}, Value::int(30))]
#[case::as_a_function_body_s_value(indoc! {"
    def f(o: Feed(Int), v):
        match v:
            case `a(_):
                for y in [10, 20]:
                    o << y
            case `b(_):
                for y in [1, 2, 3]:
                    o << y
    out: Feed(Int)
    f(&out, `a(1))
    f(&out, `b(2))
    sum(out)"}, Value::int(36))]
fn test_a_loop_without_yield_is_a_unit_statement(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A feed and an accumulator in the same `match`. The accumulator makes the loop a
// single writer and the feed becomes a `__to_<defer>` tap on its decision record,
// gated by the arm's own `variant_is` test — so the tap fires on its arm's
// positions only, while the record commits on every arm's.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum(o)", Value::int(2))]
#[case("acc", Value::int(3))]
fn test_feed_and_accumulator_in_one_match(#[case] tail: &str, #[case] expected: Value) {
    let loop_program = indoc! {"
        o: Feed(_)
        acc := 0
        for m in [`a(2), `b(3), `a(5)]:
            match m:
                case `a(n):
                    o << 1
                case `b(k):
                    acc += k
    "};
    check_scalar(&format!("{loop_program}{tail}"), expected);
}

// Every arm feeding, beside an accumulator: one tap per feed site, each with its
// own gate.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_every_arm_feeds_beside_an_accumulator() {
    check_scalar(
        indoc! {"
            o: Feed(_)
            acc := 0
            for m in [`a(2), `b(3), `a(5)]:
                match m:
                    case `a(n):
                        o << 1
                    case `b(k):
                        o << 100
                        acc += k
            sum(o)"},
        Value::int(102),
    );
}

// A tap value may read the accumulator: the writer's snapshot of it answers at
// every position, so reading it keeps the tap total.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_a_tap_value_reads_the_accumulator() {
    check_scalar(
        indoc! {"
            o: Feed(_)
            acc := 0
            for m in [`a(2), `b(3), `a(5)]:
                match m:
                    case `a(n):
                        o << acc
                    case `b(k):
                        acc += k
            sum(o)"},
        Value::int(3),
    );
}

/// A tap value reading the arm's **payload** — the shape the decision record
/// could not carry while a tap's value had to answer at every committing
/// position. The tap holds `` {`fired{𝑉} | `idle} `` now, so the value is asked
/// for only where the tap fires, which is exactly where an arm's
/// `variant_project` answers.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum(o)", Value::int(7))]
#[case("acc", Value::int(3))]
fn test_a_tap_value_reads_its_payload(#[case] tail: &str, #[case] expected: Value) {
    let loop_program = indoc! {"
        o: Feed(_)
        acc := 0
        for m in [`a(2), `b(3), `a(5)]:
            match m:
                case `a(n):
                    o << n
                case `b(k):
                    acc += k
    "};
    check_scalar(&format!("{loop_program}{tail}"), expected);
}

/// A tap value reading the payload **and** the accumulator. The payload restricts
/// the value's domain and the accumulator is the writer's per-position snapshot,
/// so this shape needs both the tap (for read-your-writes) and the restriction —
/// neither the fan-out nor a total-valued tap can carry it.
///
/// Position 0 reads the seed (`2 + 0`) and position 2 reads the write position 1
/// made (`5 + 3`); position 1 feeds nothing.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_a_tap_value_reads_its_payload_and_the_accumulator() {
    check_scalar(
        indoc! {"
            o: Feed(_)
            acc := 0
            for m in [`a(2), `b(3), `a(5)]:
                match m:
                    case `a(n):
                        o << n + acc
                    case `b(k):
                        acc += k
            sum(o)"},
        Value::int(10),
    );
}

/// Partitioning a tagged stream: one arm forwards its payload to a channel, the
/// other counts. The shape a `match` in a loop is written for.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum(out)", Value::int(30))]
#[case("errors", Value::int(1))]
fn test_a_match_in_a_loop_partitions_a_tagged_stream(#[case] tail: &str, #[case] expected: Value) {
    let loop_program = indoc! {"
        out: Feed(_)
        errors := 0
        for msg in [`data(10), `error(404), `data(20)]:
            match msg:
                case `data(v):
                    out << v
                case `error(code):
                    errors += 1
    "};
    check_scalar(&format!("{loop_program}{tail}"), expected);
}

// A payload-binding arm and a payload-less one in the same `match`, both
// writing — the mixed shape the two tests above take one side of each.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    msgs = [`ping(3), `close, `ping(4)]
    acc := 0
    for m in msgs:
        match m:
            case `ping(seq):
                acc += seq
            case `close:
                acc += 1
    acc"}, Value::int(8))]
fn test_the_spec_match_in_a_loop_example(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A variant whose payload is a **collection** is one variant value, the collection held
/// whole in its arm, which the variant's type says: `` `some(xs) `` is a
/// `` {`some{0..2 ⤇ Int}} ``, not a collection of `` `some `` values. The `match` reopens
/// the payload as the collection it was.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_list(indoc! {"
    xs = [1, 2]
    x = `some(xs)
    match x:
        case `some(v):
            sum(v)
        case `none:
            0"})]
#[case::a_map(indoc! {r#"
    m = map([("a", 1), ("b", 2)])
    x = `some(m)
    match x:
        case `some(v):
            sum(v)
        case `none:
            0"#})]
fn a_collection_payload_is_one_variant_value(#[case] code: &str) {
    check_scalar(code, Value::int(3));
}

/// One variant per row when each row's payload is a collection: the groups `[1]`, `[2, 3]`
/// and `[4]` wrap into three `` `some `` values, rather than one per element, each holding its
/// group as a level of the `some` arm (`src/interpreter/design-operators.md`, "A variant's
/// payload stays a tile").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_collection_payload_per_row_is_one_variant_per_row() {
    let tile = run_pipeline(indoc! {r"
        g = groupby([1, 2, 3, 4], \v -> v // 2)
        [`some(xs) for xs in g]
    "});
    let cambra::interpreter::Tile::DataFunction {
        domain, codomain, ..
    } = tile
    else {
        panic!("a collection of variants, got {tile:?}")
    };
    assert_eq!(domain.len(), 3, "one variant per group");
    let cambra::interpreter::Tile::Union(arms) = *codomain else {
        panic!("a union of arm tiles, got {codomain:?}")
    };
    let some = arms
        .get(&FieldKey::Name("some".into()))
        .expect("the `some` arm");
    assert_eq!(some.rows, vec![0, 1, 2], "every group carries `some`");
    let lens: Vec<usize> = some.tile.row_runs().map(|(from, to)| to - from).collect();
    assert_eq!(lens, vec![1, 2, 1]);
}

/// A mutable variable whose value is a variant with a collection payload, written by a loop:
/// the store reads its seed and each decision once the payload is complete, as one value
/// (`src/interpreter/design-operators.md`, "A variant's payload stays a tile"). The written
/// payload is a list over its own positions, where the declared `List(Int)` bounds them. The
/// type is the module's own `Held`.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::overwritten(
    indoc! {"
        o: Mut(Held) := Held::some(box([1, 2]))
        for x in [3, 4]:
            o := Held::some(box([7, 8]))
        v = o
    "},
    15
)]
#[case::carried(
    indoc! {"
        o: Mut(Held) := Held::some(box([1, 2]))
        for x in [3, 4]:
            o := o
        v = o
    "},
    3
)]
#[case::transactional(
    indoc! {"
        o: Cell(Held) := Held::some(box([1, 2]))
        for x in [3, 4]:
            with begin():
                o := Held::some(box([7, 8]))
        v = await_final(o)
    "},
    15
)]
// Written in both branches of an `if` in a block, each branch's write is a leg the
// decision joins, and the decision record selects the payload's field out of a pair whose
// other field no reader takes.
#[case::transactional_in_a_branch(
    indoc! {"
        o: Cell(Held) := Held::some(box([1, 2]))
        for x in [3, 4]:
            with begin():
                if x > 3:
                    o := Held::some(box([7, 8, 9]))
                else:
                    o := Held::some(box([5]))
        v = await_final(o)
    "},
    24
)]
// Merged with another mutable variable by a top-level `if`, the final value is a record
// holding the payload's level beside a scalar.
#[case::beside_an_int_in_a_writing_if(
    indoc! {"
        o: Mut(Held) := Held::some(box([1, 2]))
        n := 0
        i = 3
        if i > 1:
            o := Held::some(box([7, 8]))
            n := 1
        else:
            o := Held::none
            n := 2
        v = o
    "},
    15
)]
fn a_mutable_variable_holds_a_collection_payload(#[case] program: &str, #[case] total: i64) {
    check_scalar(
        &formatdoc! {"
            type Held:
                some(List(Int))
                none

            {program}
            match v:
                case Held::some(xs):
                    sum(xs)
                case Held::none:
                    0"},
        Value::int(total),
    );
}

/// A collection **literal** as the payload, written in place, does not compile: planning
/// gives the literal no iteration to stand over, so op-conversion meets it without an
/// input. Bound to a name first, as above, it compiles. Pinned as it fails.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_collection_literal_payload_in_place_does_not_compile() {
    check_compile_error(
        indoc! {"
            x = `some([1, 2])
            match x:
                case `some(v):
                    sum(v)
                case `none:
                    0"},
        "list literal reached op-conversion without an input",
    );
}

#[rstest]
#[case::left(">", 3)]
#[case::right("<", 7)]
fn a_conditional_joins_distinct_collection_payload_tags(#[case] left: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {"
        xs = box([1, 2])
        ys = box([3, 4])
        c = 1 {left} 0
        v = `left(xs) if c else `right(ys)
        match v:
            case `left(x):
                sum(x)
            case `right(y):
                sum(y)
    "},
        Value::int(expected),
    );
}

#[rstest]
#[case::collection(">", 3)]
#[case::scalar("<", 7)]
fn a_conditional_joins_collection_and_scalar_payload_tags(
    #[case] collection: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {"
        xs = box([1, 2])
        c = 1 {collection} 0
        v = `items(xs) if c else `single(7)
        match v:
            case `items(x):
                sum(x)
            case `single(y):
                y
    "},
        Value::int(expected),
    );
}

#[rstest]
#[case::mixed("[1, 2]", "`some(g) if sum(g) > 2 else `none", 18)]
#[case::every_group("[1, 2]", "`some(g)", 20)]
#[case::no_groups("[1, 2]", "`some(g) if sum(g) > 10 else `none", 0)]
#[case::three_outer_rows("[1, 2, 3]", "`some(g) if sum(g) > 2 else `none", 27)]
#[timeout(Duration::from_secs(10))]
fn a_collection_payload_match_under_two_loops(
    #[case] outer: &str,
    #[case] choice: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {r"
            total := 0
            for i in {outer}:
                for g in groupby([1, 2, 3, 4], \x -> x // 2):
                    v = {choice}
                    match v:
                        case `some(xs):
                            total := total + sum(xs)
                        case `none:
                            pass
            total
        "},
        Value::int(expected),
    );
}

#[test]
fn structural_variants_compare_by_tag_and_payload() {
    check_scalar(
        indoc! {r#"
            def select(flag: Bool):
                `first(1) if flag else `second("b")
            a = select(True)
            b = select(False)
            a == `first(1) and a != `first(2) and b == `second("b") and a != b
        "#},
        Value::Bool(true),
    );
}

#[test]
fn structural_variants_compare_inside_covariant_nominal_types() {
    check_scalar(
        indoc! {"
            type Box(T):
                new(T)
            instance forall (T) Equatable(Box(T), Box(T)) requires Equatable(T, T)
            Box::new(`a(1)) == Box::new(`a(1)) and Box::new(`a(1)) != Box::new(`b(1))
        "},
        Value::Bool(true),
    );
}

/// A variant whose tags differ from value to value as a set, map or `groupby` key: the
/// key's parameter reads the meet of the closed values and the open equality demand,
/// which keeps every tag a value carries.
#[rstest]
#[case::set_key(r#"sum([1 for v in set([`a(1), `b("s"), `a(1)])])"#, 2)]
#[case::map_key(
    indoc! {"
        match map([(`a(1), 10), (`b(2), 20)])[`b(2)]:
            case Option::some(v):
                v
            case Option::none:
                0
    "},
    20
)]
#[case::groupby_key(
    r"sum([sum(g) * sum(g) for g in groupby([1, 2, 3, 4, 5], \x -> `even if (x // 2) * 2 == x else `odd(x // 3))])",
    101
)]
#[timeout(Duration::from_secs(10))]
fn structural_variants_key_collections(#[case] source: &str, #[case] expected: i64) {
    check_scalar(source, Value::int(expected));
}

/// Not compiled yet: a comparison joining two variant collections whose tag sets differ.
/// The answer is 2. The hash join types its key at the build side's key type
/// (`join_plan_to_expr` in `planning/join.rs`), and the probe side's variant is not a
/// subtype of it, so the plan fails to type.
#[test]
#[should_panic(expected = "Bad probe expr")]
fn a_join_on_variants_with_different_tag_sets_panics_in_planning() {
    check_scalar(
        indoc! {r#"
            xs = [`a(1), `b("s"), `a(3)]
            ys = [`a(1), `c(2), `a(3)]
            sum([1 for x in xs for y in ys if x == y])
        "#},
        Value::int(2),
    );
}

/// Not compiled yet: a variant comparison in a written refinement. The answer is 1.
/// Inference refuses the call, and its message prints the predicate's variant as a
/// placeholder.
#[test]
fn a_variant_comparison_in_a_refinement_is_refused() {
    check_compile_error(
        indoc! {r#"
            def g(x: {{`a{Int} | `b{String}} where _ != `a(1)}) => Int:
                1
            g(`b("s"))
        "#},
        "Type mismatch for this call",
    );
}

#[rstest]
#[case::function_payload(r#"`a(\x -> x) == `b(1)"#, "Equatable")]
#[case::different_payload_types(r#"`a(1) == `a("s")"#, "Equatable")]
#[case::unordered("`a(1) < `b(1)", "Orderable")]
fn structural_variant_comparison_refuses_invalid_payloads(
    #[case] source: &str,
    #[case] diagnostic: &str,
) {
    check_compile_error(source, diagnostic);
}

#[test]
fn variant_equality_pins_unobservable_nominal_arguments() {
    check_scalar(
        indoc! {"
            type Maybe(T):
                some(T)
                none
            def choose(flag: Bool):
                Maybe::some(`present(1)) if flag else Maybe::none
            def check(x):
                match x:
                    case Maybe::some(v):
                        v == `present(1)
                    case Maybe::none:
                        False
            check(choose(True)) and not check(choose(False))
        "},
        Value::Bool(true),
    );
}
