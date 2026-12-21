//! Integration tests: CHL source → `ccl::lower` → `ccl::infer` → [`Type`].
//!
//! These tests validate the lower + infer pipeline without invoking the
//! compiler or interpreter. They are more stable than the end-to-end
//! compilation tests because they stop before the compilation step.
//!
//! ```text
//! CHL source
//!   → ccl::lower    (CHL AST → CCL Expr)
//!   → ccl::infer    (type inference; annotates every node)
//!   → Type          (test assertion here)
//! ```

use std::collections::HashSet;

use crate::ccl::Duplicate;
use cambra::ccl::{
    Expr, FieldKey, HistoryKind, Lit, PredicateId, Type, TypeKind, TypedExprNode, anf,
    ccl_utils::walk_refined_predicates,
    chl_print::NOT_PRINTABLE,
    comprehension,
    infer::{
        InferError, LocatedInferError, PlaceDefect, TypeInferenceContext, infer, lit_singleton,
    },
    load::LoadedProgram,
    lower::{LoweringContext, modules::lower_program},
    mut_read, opaque_output,
    subst::JoinSite,
    uniquify,
};
use cambra::interpreter::{BaseType, Extent, TestDataSource};
use indoc::indoc;
use rstest::rstest;

/// The domains an enumerated kind names, for assertions about a sum's candidates.
///
/// Local to the tests on purpose: `TypeKind` has no accessor for this, so nothing in the
/// compiler can reach for one by habit.
fn candidates_of(type_kind: &TypeKind) -> Option<Vec<Type>> {
    match type_kind {
        TypeKind::Enumerated(ds) => Some(ds.clone()),
        _ => None,
    }
}

/// The kinds of the witnesses a comprehension over sums is keyed by, one per index position.
/// Its result is a plain collection whose domain is each source's witness, `σ₁(source)`
/// (`docs/chl-spec.md`, "7.4 `box`"), and each projected binder says what its witness ranges
/// over.
fn projected_kinds(ty: &Type) -> Vec<TypeKind> {
    assert!(
        ty.sum().is_none(),
        "a comprehension over a sum is plain, got {ty}"
    );
    let Type::Fun { domain, .. } = ty.peel_refinements() else {
        panic!("a comprehension is a collection, got {ty}")
    };
    let positions = match domain.peel_refinements() {
        Type::Tuple(ts) => ts.clone(),
        d => vec![d.clone()],
    };
    positions
        .iter()
        .map(|d| match d.peel_refinements() {
            Type::WitnessProjection(p) => p
                .witness()
                .unwrap_or_else(|| panic!("the projected term is a sum, got {ty}"))
                .type_kind(),
            _ => panic!("keyed by its sources' witnesses, got {ty}"),
        })
        .collect()
}

/// The candidates of the one witness a comprehension over one conditional is keyed by.
fn projected_candidates(ty: &Type) -> Vec<Type> {
    let [kind] = &projected_kinds(ty)[..] else {
        panic!("one source, got {ty}")
    };
    candidates_of(kind).unwrap_or_else(|| panic!("an enumerated witness, got {ty}"))
}

/// `[0, n - 1]` for each `n`: the domains of the arms the tests box.
fn ranges(lengths: &[u64]) -> Vec<Type> {
    lengths.iter().map(|n| Type::UIntRange(*n)).collect()
}

/// A `match` whose arms are collections over keys that read the arm's pattern binder has no
/// join, and reports the same domain conflict a conditional's arms do (`docs/chl-spec.md`,
/// "Joining the types of several values").
#[test]
fn arm_dependent_filter_result_is_rejected_as_keyed_by_an_arm_binder() {
    let code = indoc! {r"
        def filter_against(tagged):
            match tagged:
                case `pair(p):
                    [x for x in [1, 2, 3] if x > p.1]
                case `single(s):
                    [x for x in [1, 2, 3] if x > s]
        filter_against(`pair((0, 1)))
    "};
    let errs = infer_program_err(code);
    assert!(!errs.is_empty());
    let expected = format!(
        "Collection domains have no common answer\n\
         The keys of a collection a `match` arm results in depend on `p`, bound in the arm\n\
         Keys: {NOT_PRINTABLE} > p.1\n\
         A collection's domain is its data, so a join may not narrow it. Wrap each arm in \
         `box` to keep them."
    );
    for e in &errs {
        assert!(
            matches!(
                e,
                InferError::NoJoinOverBinder { binders, reads, site: JoinSite::Arm, .. }
                    if reads.is_empty() && binders.iter().map(|b| b.base()).eq(["p"])
            ),
            "expected the keys to join over the arm binder `p`, got {e:?}"
        );
        assert_eq!(format!("{e:?}"), expected);
    }
}

/// [`arm_dependent_filter_result_is_rejected_as_keyed_by_an_arm_binder`] with each arm
/// wrapped in `box`, as its message advises: the arms join as sums.
#[test]
fn boxed_arm_dependent_filter_results_join() {
    let code = indoc! {r"
        def filter_against(tagged):
            match tagged:
                case `pair(p):
                    box([x for x in [1, 2, 3] if x > p.1])
                case `single(s):
                    box([x for x in [1, 2, 3] if x > s])
        filter_against(`pair((0, 1)))
    "};
    assert_eq!(
        infer_program(code).to_string(),
        "Σ (σ : LosslessSubtypesOf(0..3)). (σ ⤇ Int)"
    );
}

/// A `<<` inside a `match` arm into a feed declared outside it joins over the arm's binder as a
/// contribution, so it keeps the feed's message rather than the arm's.
#[test]
fn a_feed_written_in_an_arm_reports_the_feed_join() {
    let code = indoc! {r"
        o: Feed(_)
        def filter_against(tagged):
            match tagged:
                case `pair(p):
                    o << [x for x in [1, 2, 3] if x > p.1]
                    1
                case `single(s):
                    2
        filter_against(`pair((0, 1)))
    "};
    let errs = infer_program_err(code);
    assert!(!errs.is_empty());
    for e in &errs {
        assert!(
            matches!(
                e,
                InferError::NoJoinOverBinder { binders, site: JoinSite::Contribution, .. }
                    if binders.iter().map(|b| b.base()).eq(["p"])
            ),
            "expected a feed contribution joined over `p`, got {e:?}"
        );
        assert!(
            format!("{e:?}").starts_with(
                "The keys of a collection written to a feed or mutable variable depend on `p`"
            ),
            "expected the feed's message, got {e:?}"
        );
    }
}

/// An arm's type leaves its pattern binder's scope as the join over every value the binder
/// takes. `^*` states its product, so the arm's refinement names whatever the operands name:
/// one naming the arm's binder is dropped, and one naming only an outer binder stays
/// (`src/ccl/design/type-inference.md`, "Pattern-match arm binder referenced by the result
/// type").
#[rstest]
#[case::names_the_binder(
    indoc! {r"
        def area(s):
            match s:
                case `circle(r):
                    r ^* 2
        area(`circle(2))
    "},
    "Int"
)]
#[case::every_arm_names_its_binder(
    indoc! {r"
        def area(s):
            match s:
                case `circle(r):
                    r ^* r
                case `square(w):
                    w ^* w
        area(`circle(2))
    "},
    "Int"
)]
#[case::names_an_outer_binder(
    indoc! {r"
        k ^= 3
        def area(s):
            match s:
                case `circle(r):
                    k ^* 2
        area(`circle(2))
    "},
    "{Int | __elem == k * 2}"
)]
fn a_match_arm_s_type_joins_over_its_pattern_binder(#[case] code: &str, #[case] expected: &str) {
    assert_eq!(infer_program(code).to_string(), expected);
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Lower the program `code`, α-uniquify, A-normalize, name mutable reads, lower comprehensions,
/// and bind opaque outputs — the pipeline's prefix to `infer`, in `ccl::context`'s order.
///
/// A-normalization binds a comprehension's sources ahead of it, which its domain needs: the
/// domain is the sources' projections, standing outside the comprehension's lambda.
///
/// `opaque_output::run` is what drops a lambda body's opaque binders from the
/// lambda's codomain, so a harness without it infers codomains that name binders
/// out of scope.
///
/// Every test in this file that infers from CHL source goes through here, so
/// inference sees the α-unique binders its own invariants are stated over: the
/// telescope check is a name lookup *because* uniquify gives every binding site
/// one uid, and the `Fun`/`Fun` opening gate reasons about a collision needing
/// the same uid. Inferring a source-spelled tree asks those rules a question the
/// product never asks, and shadowing — which uniquify removes — is exactly what
/// makes the answer differ.
fn lower_uniquified(code: &str, lctx: &mut LoweringContext) -> Expr {
    let expr = lower_program(&LoadedProgram::test(code), lctx)
        .into_result()
        .expect("lowering failed");
    let expr = mut_read::run(anf::run(uniquify::run(expr)));
    opaque_output::run(comprehension::run(expr, lctx.shared_holes()))
}

/// Parse Python module code, lower to CCL, run type inference, and return the
/// inferred type of the whole program. Panics on lowering or inference failure.
fn infer_program(code: &str) -> Type {
    infer_program_with_sources(code, &[])
}

/// Like [`infer_program`] but with data sources pre-registered before lowering
/// and inference. Each entry is `(source_name, element_type)`.
fn infer_program_with_sources(code: &str, sources: &[(&str, Type)]) -> Type {
    let mut lctx = LoweringContext::for_value();
    for (name, elem_ty) in sources {
        let output_extent = match elem_ty {
            Type::Base(bt) => Extent::Base(bt.clone()),
            _ => panic!("infer_program_with_sources: unsupported elem_ty {elem_ty:?}"),
        };
        let stub = TestDataSource::new(name, elem_ty.clone(), output_extent);
        lctx.register_source(*name, stub);
    }
    let mut expr = lower_uniquified(code, &mut lctx);
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    for (name, elem_ty) in sources {
        ictx.register_source_type(name, elem_ty.clone());
    }
    infer(&mut expr, &mut ictx).expect("inference failed")
}

/// Like [`infer_program`] but expects inference to fail and returns all errors.
fn infer_program_err(code: &str) -> Vec<InferError> {
    let mut lctx = LoweringContext::for_value();
    let mut expr = lower_uniquified(code, &mut lctx);
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    infer(&mut expr, &mut ictx)
        .map_err(LocatedInferError::bare)
        .expect_err("expected inference error")
}

/// Like [`infer_program_with_sources`] but expects inference to fail.
fn infer_program_with_sources_err(code: &str, sources: &[(&str, Type)]) -> Vec<InferError> {
    let mut lctx = LoweringContext::for_value();
    for (name, elem_ty) in sources {
        let output_extent = match elem_ty {
            Type::Base(bt) => Extent::Base(bt.clone()),
            _ => panic!("infer_program_with_sources_err: unsupported elem_ty {elem_ty:?}"),
        };
        let stub = TestDataSource::new(name, elem_ty.clone(), output_extent);
        lctx.register_source(*name, stub);
    }
    let mut expr = lower_uniquified(code, &mut lctx);
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    for (name, elem_ty) in sources {
        ictx.register_source_type(name, elem_ty.clone());
    }
    infer(&mut expr, &mut ictx)
        .map_err(LocatedInferError::bare)
        .expect_err("expected inference error")
}

/// Convenience alias for `Type::Base(BaseType::Int)`.
fn int() -> Type {
    Type::Base(BaseType::Int)
}

/// The type of the integer literal `n` — its **singleton**,
/// `{Int | __elem == n}` (rendered `n`). A literal is typed by what it is, not
/// merely by its base ([`lit_singleton`]), so a test that expects a program to
/// evaluate to a known constant should say which one.
fn int_lit(n: i64) -> Type {
    lit_singleton(&Lit::int(n))
}

/// The type of the string literal `s` — see [`int_lit`].
fn str_lit(s: &str) -> Type {
    lit_singleton(&Lit::String(s.into()))
}

/// The type of the boolean literal `b` — see [`int_lit`].
fn bool_lit(b: bool) -> Type {
    lit_singleton(&Lit::Bool(b))
}

/// Convenience alias for `Type::Base(BaseType::String)`.
fn string() -> Type {
    Type::Base(BaseType::String)
}

/// Convenience alias for `Type::Base(BaseType::Bool)`.
fn bool_ty() -> Type {
    Type::Base(BaseType::Bool)
}

/// The sum a control-flow join of **`box`ed** collection arms builds:
/// `Σ (𝐷 : [𝐷₀, …]). 𝐷 ⤇ elem`. `box` boxes a collection's *domain*, so each arm is a
/// one-member sum in this shape and joining them by width keeps it.
fn boxed_collection_sum(domains: Vec<Type>, elem: Type) -> Type {
    Type::sum_over(TypeKind::Enumerated(domains), None, elem)
}

// ---------------------------------------------------------------------------
// Literal tests
// ---------------------------------------------------------------------------

/// A literal is typed by **which** literal it is: its base refined by the singleton
/// `__elem == lit`. `unit` is the exception — one inhabitant, so the singleton would
/// say nothing its base does not.
#[rstest]
#[case::int("2", int_lit(2))]
#[case::string(r#""hi""#, str_lit("hi"))]
#[case::bool_lit("True", bool_lit(true))]
#[case::unit("()", Type::Base(BaseType::Unit))]
fn test_literal(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_program(code), expected);
}

// ---------------------------------------------------------------------------
// Arithmetic / comparison / boolean operator tests
// ---------------------------------------------------------------------------

#[rstest]
#[case::add_int("2 + 3", BaseType::Int)]
#[case::compare("2 > 1", BaseType::Bool)]
#[case::bool_and("True and False", BaseType::Bool)]
#[case::concat_strings(r#""a" + "b""#, BaseType::String)]
#[case::pow_int("10 ** 8", BaseType::Int)]
fn test_binary_op(#[case] code: &str, #[case] expected: BaseType) {
    assert_eq!(infer_program(code), Type::Base(expected));
}

/// An operator **computes** a new value, so it carries no refinement from its
/// operands — not even when both operands carry the *same* one.
///
/// The `same_variable_twice` case is the one that regresses under a shared-variable
/// signature (`∀α. α → α → α`): the result position is positive, where refinement
/// sets *intersect*, and intersecting a set with itself returns it, so `x + x` where
/// `x` is `2` claimed the sum was `2`. Distinct singletons intersect to nothing,
/// which is why the other two cases pass either way.
#[rstest]
#[case::same_variable_twice(indoc! {r#"
    x = 2
    x + x
"#})]
#[case::distinct_singletons(indoc! {r#"
    x = 2
    y = 3
    x + y
"#})]
#[case::literals("2 + 2")]
fn an_operator_result_carries_no_operand_refinement(#[case] code: &str) {
    assert_eq!(infer_program(code), int());
}

/// `^+` records the sum in its result type. The refinement names the operand
/// *terms* rather than their types, so it says what `+` cannot: the operands
/// carry no refinement into it (the case above), and the equation is the
/// instance's, from `AddableRefined`'s one row.
#[rstest]
#[case::literals("2 ^+ 3", "{Int | __elem == 2 + 3}")]
#[case::parameters(
    indoc! {r#"
        def f(a: Int, b: Int):
            a ^+ b

        f
    "#},
    "(((a, b): (Int, Int)) ⇒ {Int | __elem == a + b})"
)]
fn refining_addition_records_the_sum(#[case] code: &str, #[case] expected: &str) {
    assert_eq!(format!("{}", infer_program(code)), expected);
}

/// `^+` accepts `Int` and nothing else: `AddableRefined` has one row, where
/// `Addable` has three. A `String` operand `+` accepts is a missing instance here,
/// not a silently unrefined result.
#[test]
fn refining_addition_is_int_only() {
    let errs = infer_program_err(r#""a" ^+ "b""#);
    assert!(
        errs.iter()
            .map(|e| format!("{e:?}"))
            .any(|m| m.contains("No AddableRefined instance")),
        "expected a missing-instance diagnostic for AddableRefined, got {errs:?}",
    );
}

/// A binder's transparency decides what a type lifted past it reads in the
/// binder's place: `=` carries its definiens, `^=` withholds it.
///
/// The pair is the whole content of [`cambra::ccl::BindingTransparency`], and
/// `^+` is what makes it visible — its result type holds the operands.
#[rstest]
#[case::transparent(
    indoc! {r#"
        y = 5
        y ^+ y
    "#},
    "{Int | __elem == 5 + 5}"
)]
#[case::opaque(
    indoc! {r#"
        y ^= 5
        y ^+ y
    "#},
    "{Int | __elem == y + y}"
)]
fn a_binder_s_transparency_decides_what_its_uses_leave_in_a_type(
    #[case] code: &str,
    #[case] expected: &str,
) {
    assert_eq!(format!("{}", infer_program(code)), expected);
}

/// The type an opaque binder is bound at is its initializer's, refinements
/// included — that is what a later query about the binder's name learns.
#[test]
fn an_opaque_binder_inherits_its_initializer_s_refinement() {
    // The singleton renders in its short form: `{Int | __elem == 5}` is `Int@5`.
    assert_eq!(
        format!(
            "{}",
            infer_program(indoc::indoc! {r#"
        y ^= 5
        y
        "#})
        ),
        "Int@5"
    );
}

/// A function's codomain drops a refinement naming an opaque binder its own body
/// introduced: that binder stands for one value per call, so the refinement would
/// relate two calls' results through one name. A binder bound outside the function
/// denotes one value for every call and stays
/// (`src/ccl/design/type-inference.md`, "A lambda's codomain drops the body's
/// opaque binders").
#[rstest]
#[case::bound_inside(
    indoc! {r#"
        def f(x: Int):
            r ^= x;
            r ^+ 0
        f(1)
    "#},
    "Int"
)]
#[case::bound_outside(
    indoc! {r#"
        r ^= 1;
        def f(x: Int):
            r ^+ 0
        f(2)
    "#},
    "{Int | __elem == r + 0}"
)]
fn a_function_s_codomain_drops_its_body_s_opaque_binders(
    #[case] code: &str,
    #[case] expected: &str,
) {
    assert_eq!(format!("{}", infer_program(code)), expected);
}

/// The three shapes a trait can take are each exercised by a real program, which is
/// what keeps the machinery from being fitted to one of them.
///
/// | | arity | associates |
/// |---|---|---|
/// | `Negatable` | unary | `Output` |
/// | `Addable` | binary | `Output` |
/// | `Equatable` / `Orderable` | binary | nothing |
///
/// The last row is the one worth stating: a comparison's `Bool` comes from the
/// *operator*, not the trait — it is the same `Bool` for every pair the trait accepts,
/// so it says nothing about them. Recording it as an associated type would claim the
/// trait determines something it does not.
#[rstest]
#[case::unary_with_an_output("-(2 + 3)", int())]
#[case::binary_with_an_output("2 + 3", int())]
#[case::binary_associating_nothing("2 < 3", bool_ty())]
#[case::composed("-(2 + 3) < 4", bool_ty())]
fn each_trait_shape_types_a_real_program(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_program(code), expected);
}

/// Negation is a trait, so an operand it has no instance for is rejected as a
/// missing instance rather than as a mismatch against a hardcoded domain.
#[test]
fn negation_rejects_an_operand_with_no_instance() {
    let errs = infer_program_err(r#"-"a""#);
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Negatable")
        ),
        "expected NoTraitInstance for Negatable, got {errs:?}"
    );
}

/// `**` states `Exponentiable`, whose rows are the numeric ones. A `String` base is a
/// missing instance, the same rejection `-` gives a `String` operand — the operator has
/// no hardcoded domain to mismatch against.
#[test]
fn exponentiation_rejects_an_operand_with_no_instance() {
    let errs = infer_program_err(r#""a" ** 2"#);
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Exponentiable")
        ),
        "expected NoTraitInstance for Exponentiable, got {errs:?}"
    );
}

/// A composite satisfies only a **structural** trait, and only where its components do.
///
/// The tables have no row for a tuple, record or collection, and an absent row is not by
/// itself a rejection: a composite offers no base to narrow with, and a comparison has no
/// associated type to leave unresolved, so nothing downstream would object either. What
/// decides it is the distinction between *not determined yet* and *determined, and not a
/// base* (`Offered` in `src/ccl/infer/solver/traits.rs`): the second is answered
/// componentwise for `Equatable` ([`products_are_equatable_componentwise`]) and, on a tuple,
/// `Orderable` ([`tuples_are_orderable_lexicographically`]), and rejected for every other
/// trait. A record's fields carry no order, and a collection has no components to answer
/// with.
#[rstest]
#[case::record_ordering("(a=1, b=2) < (a=3, b=4)", "Orderable")]
#[case::tuple_arithmetic("(1, 2) + (3, 4)", "Addable")]
#[case::collection_ordering("[1, 2] < [3, 4]", "Orderable")]
#[case::compute_function_equality("(\\x -> x + 1) == (\\x -> x + 2)", "Equatable")]
fn a_composite_satisfies_no_trait(#[case] code: &str, #[case] expected: &str) {
    let errs = infer_program_err(code);
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == expected)),
        "expected NoTraitInstance for {expected}, got {errs:?}"
    );
}

/// `Orderable` reads a **tuple** lexicographically by position, each component in turn
/// (`docs/chl-spec.md`, "3.4 Comparisons").
#[test]
fn tuples_are_orderable_lexicographically() {
    assert_eq!(infer_program("(1, 2) < (3, 4)").to_string(), "Bool");
    assert_eq!(
        infer_program("(1, (2, \"a\")) >= (3, (4, \"b\"))").to_string(),
        "Bool",
        "a component that is itself a tuple orders lexicographically again"
    );
    let errs = infer_program_err("(1, [1]) < (1, [2])");
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Orderable")
        ),
        "a collection component has no order, got {errs:?}"
    );
}

/// `Equatable` reads a **product** componentwise: two tuples or records are equatable when
/// they are the same shape and each component is.
///
/// Ordering reads a tuple the same way, lexicographically, and a record not, its fields
/// carrying no order ([`a_composite_satisfies_no_trait`]). Either is answered off the table
/// rather than by a row, and the obligation is discharged by one obligation per component. A
/// component still unknown when the product arrives therefore resolves by the ordinary
/// delivery path, which is what a group-by's key needs
/// (`src/ccl/design/collections.md`, "The key domain is the key morphism's image").
///
/// The two operands are **one** product, the rows being homogeneous, so a mismatch in shape
/// is a rejection rather than a comparison over the fields they share — and a wider record
/// is a subtype, so nothing but the shape check states that.
#[test]
fn products_are_equatable_componentwise() {
    assert_eq!(infer_program("(1, 2) == (3, 4)").to_string(), "Bool");
    assert_eq!(infer_program("(a=1) == (a=2)").to_string(), "Bool");
    assert_eq!(
        infer_program("(1, (2, \"a\")) == (3, (4, \"b\"))").to_string(),
        "Bool",
        "a component that is itself a product decomposes again"
    );
    for (program, why) in [
        (
            "(1, 2) == 3",
            "a base is not the product this obligation settled at",
        ),
        ("(1, 2) == (1, 2, 3)", "a wider tuple is a different shape"),
        (
            "(a=1, b=2) == (a=1, c=2)",
            "different field names are different shapes",
        ),
        (
            "(1, 2) == (a=1, b=2)",
            "a tuple and a record share no field, so nothing pairs",
        ),
    ] {
        let errs = infer_program_err(program);
        assert!(
            errs.iter().any(|e| matches!(
                e,
                InferError::NoTraitInstance { trait_, .. } if trait_ == "Equatable"
            )),
            "expected an Equatable rejection ({why}), got {errs:?} for {program}"
        );
    }
    // A component that fails its own obligation fails the whole comparison, at the
    // component's own mismatch rather than at the product's.
    assert!(
        !infer_program_err("(1, (2, 3)) == (1, (2, \"a\"))").is_empty(),
        "a component pair that cannot be compared must be rejected"
    );
}

/// `unit` is `Equatable`, including as the payload of a compared `Option(unit)`. It has no order,
/// an out-of-table base for `Orderable`, rejected by ordinary narrowing rather than by the
/// composite rule above.
#[test]
fn a_base_outside_the_table_is_rejected() {
    assert_eq!(infer_program("() == ()").to_string(), "Bool");
    let errs = infer_program_err("() < ()");
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Orderable")
        ),
        "expected NoTraitInstance for Orderable, got {errs:?}"
    );
}

/// A refinement is transparent to a trait: `{Int | …}` satisfies `Addable` exactly
/// when `Int` does, in both directions.
///
/// The positive half is `2 + 2` above (singletons are addable). This is the negative
/// half — a refined `String` is no more subtractable than a bare one, and the
/// rejection names the trait rather than reporting two types that "don't match".
#[test]
fn a_refinement_does_not_make_a_type_satisfy_a_trait() {
    let errs = infer_program_err(r#""a" - "b""#);
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Subtractable")
        ),
        "expected NoTraitInstance for Subtractable, got {errs:?}"
    );
}

/// Operands no instance accepts together are rejected — including for a
/// **comparison**, whose result type is `Bool` whatever the operands are.
///
/// That last part is the whole reason the requirement is recorded as an obligation
/// rather than derived from the result. A comparison's result mentions neither
/// operand, so any scheme that reads the requirement off the result type would never
/// look at them: `1 > "a"` would type cleanly as `Bool` and fail in the interpreter.
#[rstest]
#[case::compare_int_string(r#"1 > "a""#)]
#[case::equate_int_bool("1 == True")]
#[case::add_int_bool("1 + True")]
fn operands_no_instance_accepts_are_rejected(#[case] code: &str) {
    let errs = infer_program_err(code);
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::NoTraitInstance { .. })),
        "expected NoTraitInstance, got {errs:?}"
    );
}

/// An operator's result flows onward as an ordinary type, so misusing it is an
/// ordinary diagnostic rather than a wall the compiler cannot explain.
///
/// This is what an *unreduced computed type* in the result position costs: the
/// solver cannot compare one against anything, so the obligation has to be deferred
/// and retried, and a conflict that nothing re-derives escapes inference entirely.
/// Here the result is a plain inference variable that the trait deposits `Int` on, so
/// `and` rejects it exactly as it would reject any other `Int`.
#[rstest]
#[case::arithmetic_into_bool_logic("(1 + 2) and True")]
#[case::string_arithmetic_into_sum(r#"sum(["a" + "b"])"#)]
fn misusing_an_operator_result_is_an_ordinary_diagnostic(#[case] code: &str) {
    assert!(
        !infer_program_err(code).is_empty(),
        "expected the misuse of an operator's result to be rejected"
    );
}

/// A generalized function carries its operators' requirements into its scheme, so it
/// typechecks on its own and each use resolves its **own** copy.
///
/// `f = \a -> \b -> a + b` is `∀A B O. (Addable(A, B) ⇝ O) ⇒ A → B → O`. Two uses at
/// different types both succeed, which is the property that fails if instantiations
/// share one obligation: whichever use narrowed first would empty the other's
/// candidate set.
#[test]
fn a_generalized_function_instantiates_its_operator_requirements() {
    // One definition, three programs: only the uses differ, so only the uses are
    // written out.
    let using = |uses: &str| {
        indoc::formatdoc!(
            r#"
        f = \a, b -> a + b
        {uses}"#
        )
    };
    assert_eq!(infer_program(&using("f(1, 2)")), int());
    assert_eq!(infer_program(&using(r#"f("x", "y")"#)), string());
    assert_eq!(
        infer_program(&using(r#"(f(1, 2), f("x", "y"))"#)),
        Type::Tuple(vec![int(), string()])
    );
}

// An obligation is resolved by *delivery*: a concrete type reaching an operand
// variable has to reach the obligation watching it. Production code writes a
// variable's lower bounds in exactly four places — `constrain_go`'s two variable
// arms, `extrude`'s proxy seeding, and `freshen_above`'s clone — and a barrier
// variable's in two: `constrain_go`'s barrier lower-bound arm, and the copies
// `extrude` and `freshen_above` make. There is a case per mechanism below, each
// confirmed to discriminate by deleting the mechanism it names and watching only its
// own case fail. No case reaches a barrier variable's copies with a watch on it.
//
// A missed delivery leaves a type *undetermined* rather than wrong, so it reads as an
// ordinary under-determined program rather than an error — which is why these assert
// through the consistency wall.
#[rstest]
// The variable arms, across a *level boundary*: `s + i` sits in a `let` RHS, emitted
// one level deeper than the loop binder, so `⟨binder⟩ <: A` is recorded by the arm
// that closes against `A`'s uppers and never re-offers the `Int` already sitting on
// the binder. Delivery has to follow the var-var edge downward instead.
#[case::across_a_level_boundary(indoc! {r#"
    s := 0
    for i in [1, 2, 3]:
        y = s + i
        s := y
    s
"#})]
// `extrude`: a generalized multi-argument function is emitted a level deeper than its
// use, so constraining its tuple parameter down to the use's level mints proxies
// whose bounds are seeded by *direct writes* rather than through `constrain_go`. The
// nesting matters — the outer operator's operand is the inner operator's output, and
// that is the variable that gets approximated.
#[case::through_an_extrusion_proxy(indoc! {r#"
    m = \a, b -> a * b + 1
    m(3, 4)
"#})]
// `freshen_above`: each use of a generalized function instantiates its own copy of
// the obligation, which has to be reachable from the freshened operand variables.
#[case::through_a_freshened_instantiation(indoc! {r#"
    k = \a, b -> a + b
    k(k(1, 2), 3)
"#})]
// A barrier variable: `f(1)` types as `f`'s codomain barrier variable, an edge into
// `a`'s variable, which feeds the `==` operand. The barrier variable's `Int` lower bound
// is not closed against the operand variable, so the watch follows the edge down to the
// barrier variable and is offered its lower bounds there. Two mechanisms carry it, the
// lower-bound arm's link and `link_watches`'s walk, and the case fails only with both
// removed.
#[case::through_a_barrier_variable(indoc! {r#"
    def f(x):
        r ^= x;
        r ^+ 0
    a = f(1)
    b = f(2)
    a == b
"#})]
// A barrier variable whose lower bound arrives after it is watched: `g`'s codomain barrier
// variable takes `f(s)`'s barrier variable as a lower bound only when
// `solve_barrier_vars` checks the inner one's upper bounds, after `g(1) == g(2)` has
// linked the watch.
#[case::through_a_barrier_variable_bounded_after_the_watch(indoc! {r#"
    def g(y):
        s ^= y
        def f(x):
            r ^= x
            r ^+ 0
        f(s)
    g(1) == g(2)
"#})]
fn a_concrete_operand_reaches_its_obligation(#[case] code: &str) {
    // The wall, not the root type: a missed delivery can leave an *interior* node
    // undetermined while the program's own type resolves fine — which is exactly how
    // the extrusion case presents.
    infer_and_check(code);
}

// The value type of a mutable variable, read off the program's own type.
//
// Each program below ends in a bare read of its mutable variable, and a tail position emits its
// continuation as a *value* operand, so the program denotes the mutable variable's **value** —
// the place type stops at the read. That makes the program type the value type directly,
// and it is also why a `History` here is a failure rather than the expected shape: it
// would mean a place type escaped a tail position, where the sequencing domain (an `Infer`
// until the mutability-elimination phases resolve it) would ride along with it.
fn mut_var_value_type(code: &str) -> Type {
    match infer_program(code) {
        ty @ Type::History { .. } => {
            panic!(
                "a tail read must denote the mutable variable's value, got the place type {ty} for `{code}`"
            )
        }
        value => value,
    }
}

// A mutable variable that reads itself in its own write is a **cycle**: `value(x)` is defined
// by an equation mentioning `value(x)`. These pin that an operator inside one still
// gets a type — and, more precisely, *why* it needs no cycle machinery to do so.
//
// Narrowing consumes a bound at the moment it is recorded, not a resolved type, so an
// obligation never enters the recurrence at all. The base it needs is on the
// mutable variable's **seed**, which is an ordinary lower bound of the value variable and
// reaches the operand positions like any other. That holds even when *both* operands
// are the cycle (`x := x * x`), where a rule that resolved its operands would have
// nothing to work from.
//
// The loop-carried accumulator is covered end-to-end in
// `compilation_pipeline::mutability`; these are the harder shapes no test reached —
// both operands cyclic, a cycle crossing a call boundary, mutual recursion between
// mutable variables, and a non-`Int` base.
#[rstest]
// One cyclic operand, the shape every accumulator has.
#[case::self_add(indoc! {r#"
    x := 0
    x := x + 1
    x
"#}, "Int")]
// **Both** operands cyclic: only the seed offers a base.
#[case::self_multiply(indoc! {r#"
    x := 2
    x := x * x
    x
"#}, "Int")]
#[case::self_subtract(indoc! {r#"
    x := 10
    x := x - x
    x
"#}, "Int")]
// Nested, so an inner operator's output is itself an operand of an outer one.
#[case::nested(indoc! {r#"
    x := 0
    x := (x + 1) * (x + 2)
    x
"#}, "Int")]
#[case::deeply_nested(indoc! {r#"
    x := 1
    x := ((x + x) * (x + x)) + ((x * x) + (x + x))
    x
"#}, "Int")]
// Routed through user functions, so the cycle crosses a call boundary — and the
// obligations are the *freshened* copies of the callee's.
#[case::through_functions(indoc! {r#"
    def f(a):
        a + 1
    def g(a):
        a * 2
    x := 0
    x := f(x) + g(x)
    x
"#}, "Int")]
#[case::through_nested_calls(indoc! {r#"
    def f(a):
        a + 1
    x := 0
    x := f(f(x))
    x
"#}, "Int")]
// Two mutable variables each defined in terms of the other: the cycle spans two equations.
#[case::mutual(indoc! {r#"
    x := 0
    y := 0
    x := y + 1
    y := x + 1
    x
"#}, "Int")]
#[case::three_way(indoc! {r#"
    x := 0
    y := 0
    z := 0
    x := z + 1
    y := x + 1
    z := y + 1
    z
"#}, "Int")]
// A non-`Int` base, so the answer comes from the operands rather than a hardcoded row.
#[case::string_accumulator(indoc! {r#"
    s := "a"
    s := s + "b"
    s
"#}, "String")]
// A comparison cycle: its output is `Bool` for every instance, so it is settled
// at birth and the cycle costs it nothing. Nothing else in the suite writes one.
#[case::self_comparison(indoc! {r#"
    b := True
    b := (b == True)
    b
"#}, "Bool")]
#[case::conditional(indoc! {r#"
    x := 0
    x := x + 1 if x == 0 else x - 1
    x
"#}, "Int")]
fn a_mut_var_that_reads_itself_still_gets_a_type(#[case] code: &str, #[case] base: &str) {
    assert_eq!(mut_var_value_type(code).to_string(), base);
}

/// A definition whose requirements no single type satisfies is rejected **with no call
/// site** — it is ill-typed for every possible argument, so there is nothing to wait for.
///
/// Two mechanisms cover this between them, and the split follows how the program's
/// occurrences share variables. Where one variable carries several requirements (a
/// single-parameter lambda), intersecting the accepted sets rejects directly. Where the
/// occurrences sit on *different* variables (a multi-parameter lambda destructures its
/// tuple parameter, so each use is its own projection), no intersection sees the
/// conflict — the requirement is instead written back as a bound, and the collision is
/// an ordinary one. Neither mechanism subsumes the other; `neither_degenerates` needs
/// the first and `multi_arg` needs the second.
#[rstest]
#[case::two_traits_disjoint("f = \\a -> (a + 1, a + \"s\")")]
#[case::neither_degenerates("f = \\a -> (a // a, a + \"s\")")]
#[case::orderable_vs_addable("f = \\a -> (a < 1, a + \"s\")")]
#[case::negatable_vs_addable("f = \\a -> (-a, a + \"s\")")]
#[case::three_way("f = \\a -> (a + 1, a + \"s\", a and True)")]
#[case::multi_arg("f = \\a, b -> (a + 1, a + \"s\")")]
#[case::multi_arg_def(indoc! {r#"
    def f(a, b):
        (a + 1, a + "s")
"#})]
// A requirement against an ordinary bound, which comparing requirements cannot see:
// `and` is a monomorphic scheme, and an annotation is a plain bound.
#[case::monomorphic_operator("f = \\a -> (a and True, a + 1)")]
#[case::annotation(indoc! {r#"
    def f(x: Int):
        x + "s"
"#})]
// The requirement travels through a call: `f`'s instantiated obligation is watched by
// `x`, where it meets the one `x + "a"` placed.
#[case::across_a_call(indoc! {r#"
    f = \x -> x + 1
    def g(x):
        a = x + "a"
        f(x)
"#})]
// Only unsatisfiable transitively: `a + 1` pins `a`, which leaves `a + b` one row and
// so pins `b`, which `b + "s"` then contradicts. Nothing is wrong with any single
// requirement, and no *variable* carries two — the conflict exists only at the place.
#[case::transitively("f = \\a, b -> (a + b, a + 1, b + \"s\")")]
#[case::transitively_def(indoc! {r#"
    def f(a, b):
        (a + b, a + 1, b + "s")
"#})]
// Two transitive hops: `a + 1` pins `a`, so `a + b` pins `b`, so `b + c` pins `c`,
// which `c + "s"` contradicts.
#[case::two_hops("f = \\a, b, c -> (a + b, b + c, a + 1, c + \"s\")")]
// The place reached by a field selection rather than a tuple position.
#[case::record_field(indoc! {r#"
    def f(r):
        (r.x + 1, r.x + "s")
"#})]
#[case::tuple_field(indoc! {r#"
    def f(p):
        (p.0 + 1, p.0 + "s")
"#})]
// A requirement on a function's *result*, reached through the call rather than a field.
#[case::higher_order("f = \\g -> (g(1) + 1, g(1) + \"s\")")]
// The two requirements meet only through an intervening binding.
#[case::through_a_let(indoc! {r#"
    def f(a):
        c = a
        (c + 1, a + "s")
"#})]
fn a_definition_no_argument_satisfies_is_rejected(#[case] defs: &str) {
    assert!(
        !infer_program_err(&dead_code(defs)).is_empty(),
        "no type satisfies every requirement here, so no call site could ever make it \
         well-typed",
    );
}

/// The rejection above is reported as its **own** error, naming every requirement and
/// what each still accepts.
///
/// This is what distinguishes it from `NoTraitInstance`, and the distinction is the reason
/// the variant exists: nothing *arrived*, so there is no offending type to show and a
/// message shaped around one would have to invent it. The conflicting demands are the
/// only facts there are, so they are what the message carries — and each requirement
/// names its trait, so a conflict spanning two of them reads as such.
///
/// (The span this resolves to is `unsatisfiable_operand_carries_resolved_span`, in
/// `src/ccl/context.rs`, where the lowering projection is in scope.)
#[rstest]
#[case::one_trait("f = \\a -> (a + 1, a + \"s\")", &["Addable", "Int", "String"])]
#[case::two_traits("f = \\a -> (a < 1, a + \"s\")", &["Orderable", "Addable", "Int", "String"])]
fn an_unsatisfiable_operand_names_the_requirements(#[case] defs: &str, #[case] expected: &[&str]) {
    let errs = infer_program_err(&dead_code(defs));
    let err = errs
        .iter()
        .find(|e| matches!(e, InferError::UnsatisfiableOperand { .. }))
        .unwrap_or_else(|| panic!("expected an UnsatisfiableOperand, got {errs:?}"));
    let rendered = format!("{err:?}");
    for want in expected {
        assert!(
            rendered.contains(want),
            "the message must name {want}, since the requirements are the only facts \
             the error has; got:\n{rendered}",
        );
    }
}

/// Each requirement states *why* its position is narrowed, by naming what the trait's
/// other operand accepts — the fact that did the narrowing.
///
/// Without it a line is a conclusion with its premise removed: "only `String` here" is
/// true because a `String` reached the operand beside it, and a reader who is not told
/// that has to reconstruct it. A **unary** trait has no beside, so it says nothing
/// rather than something vacuous.
#[test]
fn a_requirement_says_what_narrowed_it() {
    let errs = infer_program_err(&dead_code("f = \\a -> (-a, a + \"s\")"));
    let rendered = format!("{errs:?}");
    assert!(
        rendered.contains("Addable accepts only String as its operand 1 (its operand 2 is String)"),
        "a binary trait names the operand beside it; got:\n{rendered}",
    );
    assert!(
        rendered.contains("Negatable accepts only Int as its operand 1\n"),
        "a unary trait has no other operand, so the clause is omitted rather than \
         empty; got:\n{rendered}",
    );
}

/// Currying moves the requirements onto different variables and so changes the order
/// they are found in. The message must not notice.
///
/// The verdict never depended on traversal order — an intersection is commutative —
/// but the *rendering* did, so two spellings of one program produced two orderings of
/// one explanation.
#[test]
fn the_requirement_list_reads_the_same_in_both_spellings() {
    let curried = infer_program_err(&dead_code("f = \\a -> (a + 1, a + \"s\")"));
    let uncurried = infer_program_err(&dead_code("f = \\a, b -> (a + 1, a + \"s\")"));
    assert_eq!(
        format!("{curried:?}"),
        format!("{uncurried:?}"),
        "the same conflict, spelled two ways, must read identically",
    );
}

/// Functions are uncurried: a call passing another number of arguments than its function's
/// parameters is refused by that count, not as a mismatch between a value and a tuple
/// (`docs/chl-spec.md`, "3.8 Function calls").
#[rstest]
#[case::too_few("def add(a, b):\n    a + b\nadd(1)", "`add` takes 2 arguments, got 1")]
#[case::too_many(
    "def add(a, b):\n    a + b\nadd(1, 2, 3)",
    "`add` takes 2 arguments, got 3"
)]
#[case::through_another_name(
    "def add(a, b):\n    a + b\nplus = add\nplus(1)",
    "`plus` takes 2 arguments, got 1"
)]
fn a_call_supplies_every_argument(#[case] code: &str, #[case] expected: &str) {
    let errors = infer_program_err(code);
    assert!(
        errors.iter().any(|e| format!("{e:?}").contains(expected)),
        "expected `{expected}`, got {errors:?}",
    );
}

/// A requirement contradicting an *ordinary* bound is its own diagnostic, naming the
/// type the value already has beside the one the requirements agree it must be.
///
/// This is the deposit's half of the mechanism, and the half no intersection can
/// reach: a *bounded* annotation and a monomorphic operator's operand are plain
/// bounds, not requirements, so comparing requirements with each other sees nothing
/// wrong. (An *exact* annotation is a delivery instead — it puts a base on the
/// operand, so `x: Int` never reaches here and fails by narrowing.) The
/// lattice is therefore read before it is written to — otherwise the contradiction
/// only surfaces at coalesce, as two `IncompatibleBounds` (one per direction) naming
/// neither the trait nor the operator that demanded it.
#[rstest]
#[case::bounded_annotation(indoc! {r#"
    def f(x <: Int):
        x + "s"
"#}, "Int", "String")]
#[case::monomorphic_operator("f = \\a -> (a and True, a + 1)", "Bool", "Int")]
fn a_requirement_contradicting_a_bound_names_both(
    #[case] defs: &str,
    #[case] found: &str,
    #[case] required: &str,
) {
    let errs = infer_program_err(&dead_code(defs));
    assert_eq!(
        errs.len(),
        1,
        "one mistake is one diagnostic; got {} — {errs:?}",
        errs.len(),
    );
    assert!(
        matches!(errs[0], InferError::RequirementContradictsBound { .. }),
        "expected the bound-conflict variant, got {:?}",
        errs[0],
    );
    let rendered = format!("{:?}", errs[0]);
    assert!(
        rendered.contains(found) && rendered.contains(required),
        "the message must name both the type the value has ({found}) and the one it is \
         required to be ({required}); got:\n{rendered}",
    );
}

/// The controls for [`a_definition_no_argument_satisfies_is_rejected`]: requirements
/// that *do* have a common type must stay accepted.
#[rstest]
#[case::same_trait_twice("f = \\a -> (a + 1, a + 2)")]
#[case::two_traits_overlap("f = \\a -> (a + 1, a < 2)")]
#[case::annotation_agrees(indoc! {r#"
    def f(x: Int):
        x + 1
"#})]
#[case::nothing_determined("f = \\a, b -> a + b")]
#[case::a_chain_that_agrees("f = \\a, b, c -> (a + b, b + c, a + 1)")]
#[case::a_chain_determining_nothing("f = \\a, b, c -> (a + b, b + c)")]
#[case::determined_to_string("f = \\a, b -> (a + b, a + \"s\")")]
#[case::record_field_agrees(indoc! {r#"
    def f(r):
        (r.x + 1, r.x + 2)
"#})]
#[case::higher_order_agrees("f = \\g -> (g(1) + 1, g(1) + 2)")]
// A generalized binding used at two different types: each use resolves its own copy,
// so the `Int` use must not empty the `String` use's candidate set.
#[case::polymorphic_reuse(indoc! {r#"
    id = \x -> x
    f = \a, b -> (id(a) + 1, id(b) + "s")
"#})]
fn satisfiable_requirements_are_accepted(#[case] defs: &str) {
    infer_program(&dead_code(defs));
}

/// A determined operand travels: pinning one value can leave a neighbouring
/// obligation with a single row, which determines *its* other operand in turn.
///
/// Both orders are checked because the sweep visits variables in mint order. With the
/// binders one way round the cascade completes in a single pass; reversed, `b` is
/// visited before `a` is pinned and only the second round can close it. Ordering the
/// binders must not change the type, which is what makes the fixpoint load-bearing
/// rather than defensive.
#[rstest]
#[case::in_order("f = \\a -> \\b -> (a + 1, a < b)")]
#[case::reversed("f = \\b -> \\a -> (a + 1, a < b)")]
// The same program uncurried. A multi-parameter lambda passes its parameters through a
// tuple, so `a`'s occurrences are separate variables; the answer must not depend on
// that, which is what makes the unit a place rather than a variable.
#[case::uncurried("f = \\a, b -> (a + 1, a < b)")]
#[case::uncurried_through_an_operand("f = \\a, b -> (a + b, a + 1)")]
fn a_determined_operand_cascades(#[case] defs: &str) {
    let ty = infer_program(&yielding_f(defs)).to_string();
    assert!(
        !ty.contains('?'),
        "both parameters are determined — `a` by `+ 1`, then `b` because that leaves \
         `Orderable` one row — so no position should still be open; got {ty}",
    );
}

/// A cycle must not hide a conflict: the seed and the write have to agree, and the
/// obligation sees both as ordinary bounds.
#[test]
fn a_cycle_does_not_hide_an_operand_conflict() {
    assert!(
        !infer_program_err(indoc! {r#"
            x := 0
            x := x + "a"
            x
        "#})
        .is_empty(),
        "a conflict reachable only through a cyclic operand must still be a diagnostic"
    );
}

/// The requirement travels with the function, so applying it at a type no
/// instance accepts is rejected at the call site.
#[test]
fn a_generalized_function_rejects_a_use_its_trait_forbids() {
    let errs = infer_program_err(indoc! {r#"
        f = \a, b -> a - b
        f("x", "y")
    "#});
    assert!(
        errs.iter().any(
            |e| matches!(e, InferError::NoTraitInstance { trait_, .. } if trait_ == "Subtractable")
        ),
        "expected NoTraitInstance for Subtractable, got {errs:?}"
    );
}

// ---------------------------------------------------------------------------
// Let binding / scoping tests
// ---------------------------------------------------------------------------

/// A binding propagates its value's type unchanged, singleton and all — `x = 2`
/// makes `x` *the* `2`. The chain case shows the other half: `y + x` joins two
/// singletons, and a join intersects refinements, so the sum is plain `Int`.
#[rstest]
#[case::simple(indoc::indoc! {r#"
    x = 2
    x"#}, int_lit(2))]
#[case::chain(indoc::indoc! {r#"
    x = 2
    y = x
    y + x"#}, int())]
fn test_let(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_program(code), expected);
}

// ---------------------------------------------------------------------------
// Never-called definitions
// ---------------------------------------------------------------------------

/// Close a program over definitions nothing calls: `defs` followed by the program
/// value they are dead with respect to.
///
/// Every case that uses this carries the definitions alone, so a one-line definition
/// stays a plain string and only a genuinely multi-line one reaches for `indoc!`. A
/// case that needs a *live* use of one of its definitions binds it (`live = f(1)`)
/// rather than ending the program with it — a monomorphic binding's RHS is walked
/// whether or not the binding is read, so the use specializes exactly as a trailing
/// call would.
fn dead_code(defs: &str) -> String {
    format!("{}\n1", defs.trim_end())
}

/// Close a program over definitions and yield `f`, so the program's type *is* `f`'s
/// and a test can assert on what was inferred for the definition itself.
///
/// The counterpart to [`dead_code`] for tests that read a type rather than a verdict,
/// and it keeps the same discipline: the trailing line lives here, not in every case.
fn yielding_f(defs: &str) -> String {
    format!("{}\nf", defs.trim_end())
}

/// A function nobody calls is still typechecked. Monomorphization drops such a
/// definition as dead code, but it resolves it first, which is what makes the
/// errors only *resolution* sees reachable in it.
///
/// Every case here is a body whose demands are jointly unsatisfiable while no
/// single demand is a conflict on its own, so emission — which visits the body
/// whether or not it is called — records them all without judging. `a` is asked to
/// be a tuple *and* a record; a parameter to be `Int` *and* `String`. Only reading
/// the bounds together rejects it, and that is resolution's job.
///
/// The cases fan out over *how the demand reaches the definition*, because the walk
/// has to descend the same way a live specialization's walk does: through a call
/// chain of dead definitions, into a lambda handed to a callee, and into a
/// definition nested inside another (dead *or* live) one.
#[rstest]
#[case::conflicting_projections("f = \\a -> (a.0, a.foo)")]
#[case::conflicting_projections_nested("f = \\r -> (r.x.0, r.x.foo)")]
#[case::conflicting_projections_curried("f = \\a -> \\b -> a.0 + a.foo")]
#[case::monomorphic_param_at_two_types("f = \\g -> g(1) + g(\"s\")")]
#[case::through_a_call_in_dead_code(indoc! {r#"
    g = \x -> x + 1
    f = \a -> g("s")
"#})]
#[case::through_a_two_level_dead_chain(indoc! {r#"
    g = \x -> x + 1
    h = \y -> g(y)
    f = \a -> h("s")
"#})]
#[case::through_a_three_level_dead_chain(indoc! {r#"
    a1 = \x -> x + 1
    a2 = \y -> a1(y)
    a3 = \z -> a2(z)
    f = \q -> a3("s")
"#})]
#[case::lambda_argument_to_a_dead_callee(indoc! {r#"
    apply = \k -> k(1)
    f = \a -> apply(\x -> x + "s")
"#})]
#[case::lambda_argument_to_a_live_callee(indoc! {r#"
    apply = \k -> k(1)
    f = \a -> apply(\x -> x + "s")
    live = apply(\x -> x + 1)
"#})]
#[case::nested_in_a_dead_definition(indoc! {r#"
    def f(a):
        h = \y -> (y.0, y.foo)
        1
"#})]
#[case::nested_in_a_live_definition(indoc! {r#"
    def g(x):
        h = \y -> (y.0, y.foo)
        x
    live = g(1)
"#})]
#[case::nested_call_out_of_a_dead_definition(indoc! {r#"
    g = \x -> x + 1
    def f(a):
        h = \b -> g("s")
        h(2)
    live = g(5)
"#})]
#[case::shadowed_by_a_later_binding(indoc! {r#"
    f = \a -> a.0 + a.foo
    f = 3
"#})]
// The last three are each ill-typed and each caught by a different mechanism, which
// is why they are listed together.
//
// An *exact* annotation is a **delivery**: `x: Int` puts a base on the operand rather
// than a bound above it, so the obligation narrows to `{(Int, Int)}` and `"s"` empties
// it — no call site and no sweep needed.
//
// The other two deliver nothing and are reached by the requirement sweep instead.
// `conflicting_operand_types` puts two requirements on `a` — `a + 1` fixes it at
// `Int`, `a + "s"` at `String` — satisfiable alone and not together, so neither
// narrows and the sweep's intersection is empty. `bounded_annotated_param` is the
// exact case's twin: `x <: Int` bounds the operand from above *without* putting a
// base on it, so narrowing has nothing to consume, and the sweep is what reads the
// requirement against the bound already recorded there.
#[case::annotated_param(indoc! {r#"
    def f(x: Int):
        x + "s"
"#})]
#[case::conflicting_operand_types("f = \\a -> (a + 1, a + \"s\")")]
#[case::bounded_annotated_param(indoc! {r#"
    def f(x <: Int):
        x + "s"
"#})]
fn a_never_called_function_is_still_typechecked(#[case] defs: &str) {
    assert!(
        !infer_program_err(&dead_code(defs)).is_empty(),
        "an ill-typed definition must be rejected whether or not it is called"
    );
}

/// The complement, and the guard against the walk over-rejecting: typechecking a
/// never-called definition is not the same as demanding it be *monomorphic*. Its
/// quantified variables have no use-site bounds, so it resolves under-determined —
/// which inference tolerates, and which no later pass sees, because the definition
/// is dropped either way.
///
/// The cases are the constructs whose types a live use-site pin would normally
/// settle — a collection parameter's element type and domain, a comprehension's
/// `FunKind`, an induction accumulator, a generator's feed, a mutable variable —
/// each of which must resolve to *under-determined*, not to a conflict, when
/// nothing calls the definition.
#[rstest]
#[case::generic_identity("f = \\a -> a")]
#[case::higher_order("f = \\g -> g(1)")]
#[case::curried("f = \\a -> \\b -> a + b")]
#[case::multi_param("f = \\a, b -> a * b + 1")]
#[case::record_param("f = \\r -> (r.name, r.age + 1)")]
#[case::tuple_param("f = \\t -> t.0 + t.1")]
#[case::collection_param("f = \\xs -> [x + 1 for x in xs]")]
#[case::filter_over_param("f = \\xs -> [x for x in xs if x > 0]")]
#[case::aggregate_over_param("f = \\xs -> sum([x for x in xs])")]
#[case::groupby_over_param("f = \\xs -> groupby(xs, \\x -> x)")]
#[case::calls_a_generic(indoc! {r#"
    g = \x -> x
    f = \a -> g(a)
"#})]
#[case::annotated_param(indoc! {r#"
    def f(x: Int):
        x + 1
"#})]
#[case::induction_loop(indoc! {r#"
    def f(a):
        s := 0
        for i in [1, 2, 3]:
            s := s + i
        saved = s
        saved
"#})]
#[case::generator(indoc! {r#"
    def f(a):
        for x in [1, 2]:
            yield x
"#})]
#[case::mut_param(indoc! {r#"
    def f(x: Mut(Int)):
        x := 1
        saved = x
        saved
"#})]
#[case::equal_length_conditional_collections(indoc! {r#"
    def f(a):
        if a > 0:
            [1, 2]
        else:
            [3, 4]
"#})]
fn a_never_called_generic_function_is_accepted(#[case] defs: &str) {
    assert_eq!(infer_program(&dead_code(defs)), int_lit(1));
}

/// A live use that shares a specialization a dead definition minted keeps it in the
/// program. `k(0)`'s clone walk checks the dead `f`, whose call `g(1)` mints `g`'s clone
/// unreferenced; the trailing `g(1)` shares that clone, so the clone's binding is spliced.
#[test]
fn a_live_use_sharing_a_dead_definitions_specialization_splices_it() {
    let code = indoc! {r#"
        g = \x -> x + 1
        def k(n):
            def f(a):
                g(1)
            n
        once = k(0)
        g(1)
    "#};
    let mut lctx = LoweringContext::for_value();
    let mut expr = lower_uniquified(code, &mut lctx);
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    infer(&mut expr, &mut ictx).expect("inference failed");
    let mut bound = HashSet::new();
    let mut e = &expr;
    while let TypedExprNode::Let { binding, body, .. } = &e.node {
        bound.insert(binding.name.clone());
        e = body;
    }
    let TypedExprNode::Apply { function, .. } = &e.node else {
        panic!("the program value is the call `g(1)`: {e:?}");
    };
    let TypedExprNode::Var(name) = &function.node else {
        panic!("the call names `g`'s specialization: {function:?}");
    };
    assert!(
        bound.contains(name),
        "the specialization the live call shares is bound in the program"
    );
}

/// A never-called definition that reads a *source* is checked against the source's
/// element type, and accepted when it uses it consistently. The rejection case is
/// the discriminating one: its live counterpart — same body, with `f(1)` appended —
/// fails identically, so the walk is reporting the definition's own conflict rather
/// than anything a caller would have supplied.
#[rstest]
#[case::consistent_use("f = \\a -> [x + 1 for x in nums()]", false)]
#[case::aggregate("f = \\a -> sum([x for x in nums()])", false)]
#[case::element_type_conflict("f = \\a -> [x + \"s\" for x in nums()]", true)]
#[case::via_a_derived_binding(indoc! {r#"
    ys = [x for x in nums()]
    f = \a -> [y + "s" for y in ys]
"#}, true)]
fn a_never_called_function_over_a_source_is_typechecked(
    #[case] defs: &str,
    #[case] rejected: bool,
) {
    let code = dead_code(defs);
    let sources = &[("nums", int())][..];
    if rejected {
        assert!(!infer_program_with_sources_err(&code, sources).is_empty());
    } else {
        assert_eq!(infer_program_with_sources(&code, sources), int_lit(1));
    }
}

/// Every generalized definition is checked alone exactly once, whether or not a use
/// registered a specialization of it. Here `g` is dead code, and its walk reaches the use
/// `f(q)`, whose instantiation fails to resolve, so it registers nothing. `f`'s record/tuple
/// key conflict is reported once, at the first read of `a`. The sites of `g` whose types
/// carry the failed instantiation (`f`, `q`, and the lambda) raise the same defect, which is
/// `f`'s, so they report nothing.
///
/// The exact count is the assertion: a second walk of `f` would add a report, and the
/// cascade at `g` another.
#[test]
fn a_definition_whose_use_failed_is_checked_alone_once() {
    let errs = infer_program_err(&dead_code(indoc! {r#"
        f = \a -> (a.0, a.foo)
        g = \q -> f(q)
    "#}));
    assert_eq!(errs.len(), 1, "one defect, reported once: {errs:?}");
}

/// A dead definition nested inside a *live* generalized one sits inside each of that
/// binding's clones, so it is discard-walked once per specialization. Walking it per
/// clone is right — its body can reference the enclosing parameter, so it can be
/// ill-typed at one instantiation and fine at another — but the *diagnostics* must not
/// multiply: a dead helper inside a function used at five types is one bug, not
/// fifteen.
///
/// The count is therefore held fixed while the number of enclosing specializations
/// varies. `h` is dead inside `g`, and `g` is live at one, two, and three distinct
/// types.
#[rstest]
#[case::one_enclosing_specialization("live1 = g(1)")]
#[case::two_enclosing_specializations(indoc::indoc! {r#"
    live1 = g(1)
    live2 = g("s")"#})]
#[case::three_enclosing_specializations(indoc::indoc! {r#"
    live1 = g(1)
    live2 = g("s")
    live3 = g(True)"#})]
fn one_defect_does_not_multiply_by_the_enclosing_specialization_count(#[case] uses: &str) {
    let code = dead_code(&format!(
        "{}\n{uses}",
        indoc! {r#"
            def g(x):
                h = \y -> (y.0, y.foo)
                x
        "#}
        .trim_end()
    ));
    let errs = infer_program_err(&code);
    assert_eq!(
        errs.len(),
        1,
        "one defect in a dead helper, however many clones of its enclosing \
         definition contain it: {errs:?}"
    );
}

/// The same distinction reached by the other route: a use that *fails to resolve* its
/// instantiation reports and returns before minting, so it too leaves the memo empty
/// without the definition being dead. Here the domain join inside `f` is unsupported.
///
/// The defect is the unboxed domain join
/// ([type-inference.md, "The domain join needs `box`"](../src/ccl/design/type-inference.md#the-domain-join-needs-box)),
/// which `f`'s body commits and its one use meets. A **second** report is what this
/// guards against: it would be the dead-code walk running over a definition that is not
/// dead, having read an empty memo as "never instantiated".
#[test]
fn a_failed_use_does_not_get_its_definition_re_walked() {
    let errs = infer_program_err(indoc! {r#"
        def f(a):
            if a > 0:
                [1, 2]
            else:
                [3]
        f(1)
    "#});
    assert_eq!(
        errs.len(),
        1,
        "one defect, reported once — a definition whose use failed must not also be \
         walked as dead code: {errs:?}"
    );
}

// ---------------------------------------------------------------------------
// Unary operator tests
// ---------------------------------------------------------------------------

/// `-2` folds to the literal `-2` at lowering, so it is a literal like any other and
/// carries its own singleton. `not True` does not fold — a unary operator computes a
/// *new* value, and its result takes no refinement from its operand.
#[rstest]
#[case::neg("-2", int_lit(-2))]
#[case::not("not True", bool_ty())]
fn test_unary_op(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_program(code), expected);
}

// ---------------------------------------------------------------------------
// List literal and comprehension tests
// ---------------------------------------------------------------------------

#[test]
fn test_list_literal() {
    // A list literal is a **data** function (collection domain).
    assert_eq!(
        infer_program("[1, 2, 3]"),
        Type::data_fun(Type::UIntRange(3), int())
    );
}

#[test]
fn test_conditional_collection_forms_sigma() {
    // `box` introduces the sum; the control-flow join then relates two sums by
    // width and is lossless, keeping both domains (never a lossy meet-domain
    // function). `box([1, 2])` is `Σ (σ : [0..2]). (σ ⤇ Int)`, `box([1, 2, 3])`
    // is `Σ (σ : [0..3]). (σ ⤇ Int)`, so the join is `Σ (σ : [0..2, 0..3]).
    // (σ ⤇ Int)` — the witness is the runtime branch discriminant (see
    // type-inference.md §4.6). Without the `box`es the arms are plain data
    // functions and their join is the domain conflict, which is the point of
    // making introduction a term.
    // Compared modulo binder identity: the inferred sum and this hand-built one are two
    // derivations, so their binders differ by construction while the types are the same.
    assert_eq!(
        infer_program("box([1, 2]) if True else box([1, 2, 3])").without_witness_binders(),
        boxed_collection_sum(vec![Type::UIntRange(2), Type::UIntRange(3)], int())
            .without_witness_binders()
    );
}

#[test]
fn test_conditional_collection_heterogeneous_domains_rejected() {
    // A conditional over a list literal and a **registered source** has two
    // unrelated domains (`0..3` and `source(mysrc)`), so it rejects for the same
    // reason. This is the regression for the source-categorization invariant: a
    // registered source is a `Data` collection, and were it miscategorized as a
    // `Compute` function the join would become an honest domain meet and
    // *succeed*, silently discarding one branch's rows. The rejection is the
    // evidence the kind is right (`register_source_type` constructs the `Data`
    // function; the kind is intrinsic, not caller-supplied).
    let errs =
        infer_program_with_sources_err("[1, 2, 3] if True else mysrc()", &[("mysrc", int())]);
    let rendered = format!("{errs:?}");
    assert!(
        rendered.contains("Collection domains have no common answer"),
        "expected the domain-join rejection, got:\n{rendered}"
    );
    // **Both** domains are named. The merged position is neither of them where a meet had
    // to combine the two, so a diagnostic that reports the position names a domain the
    // program never wrote.
    assert!(
        rendered.contains("{Int where _ >= 0 and _ < 3}") && rendered.contains("Source(mysrc)"),
        "expected both conflicting domains named, got:\n{rendered}"
    );
}

/// The same two domains, **boxed**: `box` is what makes the join sayable, so the arms
/// keep both domains as a sum instead of colliding. The source-categorization invariant
/// is the same one — a `Compute` source would take the contravariant meet here too.
#[test]
fn test_conditional_collection_heterogeneous_domains() {
    // A conditional over a list literal and a **registered source** joins their
    // (different-kind) domains losslessly into the Σ — `0..3` and
    // `source(mysrc)`. This only holds because a registered source is a `Data`
    // collection: were it miscategorized as a `Compute` function, the join
    // would take the contravariant meet and collide at coalesce. Regression for
    // that source-categorization invariant (`register_source_type` constructs the
    // `Data` function; the kind is intrinsic, not caller-supplied).
    // Modulo binder identity: two derivations, so the binders differ by construction.
    assert_eq!(
        infer_program_with_sources(
            "box([1, 2, 3]) if True else box(mysrc())",
            &[("mysrc", int())],
        )
        .without_witness_binders(),
        boxed_collection_sum(
            vec![Type::UIntRange(3), Type::DataSource("mysrc".into())],
            int()
        )
        .without_witness_binders()
    );
}

#[test]
fn test_conditional_collection_same_domain_collapses() {
    // Idempotence: when both arms share a domain, the Sigma collapses back
    // to a plain data function — no spurious 2-choice Sigma (`join_domains`
    // dedups the shared domain).
    assert_eq!(
        infer_program("[1, 2] if True else [3, 4]"),
        Type::data_fun(Type::UIntRange(2), int())
    );
}

#[test]
fn test_conditional_record_arms_join_by_field_intersection() {
    // `emit_case` types arms by the lattice join, so two record arms with
    // differing fields no longer fail; they join to the common-field
    // intersection at positive polarity. `{a, b} if c else {a, c}` → `{a: …}`.
    // The surviving field joins like any other merge point: both arms deposit
    // the same `1`, so its singleton survives — width-narrowing to the common
    // fields is orthogonal to which witnesses each shared field keeps. Pins the
    // widening so a future change to record-arm polarity can't silently alter
    // which conditionals type-check. (design/type-inference.md, Case-arm
    // lattice joins)
    assert_eq!(
        infer_program("(a=1, b=2) if True else (a=1, c=3)").to_string(),
        "{a: Int@1}"
    );
    // Arms disagreeing on the shared field keep the field but not the witness.
    assert_eq!(
        infer_program("(a=1, b=2) if True else (a=7, c=3)").to_string(),
        "{a: Int}"
    );
}

// A `Collection(T) = Σ D. D ⤇ T` has an opaque (Σ-witness) domain, so it may
// only be consumed *uniformly* (a var-domain consumer that works at any domain).
// A consumer demanding a **concrete** domain (`Array(N)`) must be rejected — the
// collection is not known to have that domain. This is the `TypeKind::Type` Σ-elim
// presenting the sum itself as the consumed domain: a concrete domain is not `<:` a
// sum. (Regression for the soundness hole where a `Collection` was silently accepted
// as a fixed-domain `Array`.)
#[test]
fn test_collection_consumed_at_concrete_domain_is_rejected() {
    // `f`'s `c` is genuinely `Collection(int)`; `g` demands `Array(3)`.
    let base = indoc::indoc! {r#"
        def g(a: Array(3, Int)):
            sum(a)
        def f(c: Collection(Int)):
            g(c)
        "#};
    assert!(!infer_program_err(&format!("{base}f([1,2])")).is_empty());
    assert!(!infer_program_err(&format!("{base}f([1,2,3,4])")).is_empty());
}

// A conditional (`Enumerated` Σ) collection may likewise not be consumed at a
// concrete domain: its arms flow individually into the consumer and a too-small
// arm fails the contravariant edge (`consumer_domain <: arm_domain`).
#[test]
fn test_conditional_collection_consumed_at_concrete_domain_is_rejected() {
    // Arms `{[0,1], [0,2]}` (2- and 3-element); a concrete `Array(N)` consumer is
    // rejected because some arm cannot supply domain N.
    let base = indoc::indoc! {r#"
        def g(a: Array(3, Int)):
            sum(a)
        "#};
    assert!(
        !infer_program_err(&format!("{base}g(box([1,2]) if True else box([3,4,5]))")).is_empty()
    );
    // Even a `sum`-only, var-domain consumer accepts the same conditional.
    assert_eq!(
        infer_program("sum(box([1,2]) if True else box([3,4,5]))"),
        int()
    );
}

/// A conditional collection reaching a UDF parameter, bare and under each annotation
/// that should accept it.
///
/// The arms' domains arrive as atoms on the parameter's one domain position rather than
/// as two function shapes, and reading that position is `denoted_domains` — the single
/// reading shared by coalesce's materialization and the domain lattice. Both consumers
/// have to agree, because an annotation adds a second contribution at the same position
/// (`Described(Any)` for `Collection`, `Described(UIntRanges)` for `List`) and so routes
/// the merge through `order_by_kind`/`domain_kind` instead of through materialization.
/// While that path could read only a candidate holding *one* atom, the two joined
/// domains had "no shape", the kinds came out unrelated, and the merge conflicted.
#[test]
fn conditional_collection_into_a_udf_param() {
    let c = "box([1, 2]) if True else box([1, 2, 3])";
    for param in ["c", "c: Collection(Int)", "c: List(Int)"] {
        assert_eq!(
            infer_program(&indoc::formatdoc!(
                r#"
                def f({param}):
                    sum(c)
                f({c})"#
            )),
            int(),
            "a conditional collection must reach `{param}`"
        );
    }
    // A **filtered** arm reaches this route too, and the parameter agrees with a `let`:
    // the candidates travel as a sum, and a candidate whose domain is inferred resolves
    // because candidates cross a level boundary invariantly.
    let filtered = "box([x for x in [1, 2, 3] if x > 1]) if True else box([1, 2])";
    for program in [
        indoc::formatdoc!(
            r#"
            def f(c):
                sum(c)
            f({filtered})"#
        ),
        indoc::formatdoc!(
            r#"
            x = {filtered}
            sum(x)"#
        ),
    ] {
        assert_eq!(
            infer_program(&program),
            int(),
            "the filtered arms survive: {program}"
        );
    }
    // A filtered arm reaching a `List` parameter is refused in `sums.rs`
    // (`a_filtered_candidate_reaching_a_list_position_is_refused`).
}

#[test]
fn test_collection_uniform_consumers_accepted() {
    // Uniform (var-domain) consumers accept a `Collection` at any domain.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: Collection(Int)):
                sum(c)
            f(box([1,2,3]))"#}),
        int()
    );
    // Identity round-trips the sum unchanged — the close re-pairs the domain the
    // annotation opened.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: Collection(Int)):
                c
            f"#})
        .to_string(),
        "(Σ (σ : Type). (σ ⤇ Int) ⇒ Σ (σ : Type). (σ ⤇ Int))"
    );
    // A comprehension over a `Collection` is keyed by its witness, `σ₁(c)`, which the call
    // discharges to the argument's: one candidate.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: Collection(Int)):
                [x + 1 for x in c]
            f(box([1,2,3]))"#})
        .to_string(),
        "(0..3 ⤇ Int)"
    );
}

// `List` goes through the *same* open-and-close as `Collection` above — the kind is the
// only difference. Nothing leaks: elimination names the consumed sum's witness and the
// close re-binds it, so no free witness escapes into a consumer's result.
#[test]
fn test_list_map_is_keyed_by_its_argument() {
    // Identity round-trips the sum (compaction re-pairs the opened domain).
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: List(Int)):
                c
            f"#})
        .to_string(),
        "(Σ (σ : UIntRanges). (σ ⤇ Int) ⇒ Σ (σ : UIntRanges). (σ ⤇ Int))"
    );
    // `map` (domain-preserving) is keyed by the parameter's witness, `σ₁(c)`, which the call
    // discharges to the argument's: one candidate.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: List(Int)):
                [x + 1 for x in c]
            f(box([1,2,3]))"#})
        .to_string(),
        "(0..3 ⤇ Int)"
    );
    // `sum` (collapsing) → the scalar element type; the domain collapses away.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: List(Int)):
                sum(c)
            f(box([1,2,3]))"#}),
        int()
    );
}

/// **[Interim]** `Map(𝐾, 𝑉) <: Collection(𝑉)` holds today, and this pins that state rather
/// than a property. The edge is a consequence of `Type` being ⊤ structurally rather than by
/// a row per kind (`src/ccl/design/type-inference.md`, "Type kind containment"), so nothing
/// in the kind lattice withholds it and a map handed to a `Collection(𝑉)` slot is read as
/// its values.
///
/// The edge is decided against: `Map` becomes a nominal builtin related only to itself
/// (`src/ccl/design/collections.md`, "Telling `Set` and `Map` apart [Decided]"). Nothing in
/// [`Type`] carries a nominal type yet, so the decision is not implemented. When it is, the
/// first assertion turns into a rejection pointing at `values(m)`; the `List` assertion is not
/// interim, being the same structural arm at a positional kind, where no nominal type arises.
///
/// [`test_map_consumption_is_kind_blind_interim`] pins the other route into a map's values.
#[test]
fn test_a_map_widens_to_collection_interim() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
                def f(c: Collection(Int)):
                    sum(c)
                def g(m: Map(Int, Int)):
                    f(m)
                g"#})
        .to_string(),
        "(Σ (σ : LosslessSubtypesOf(Int)). (σ ⤇ Int) ⇒ Int)"
    );
    // A positional collection widens by the same arm, so the edge is kind-blind rather
    // than keyed-specific.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(c: Collection(Int)):
                sum(c)
            def g(l: List(Int)):
                f(l)
            g"#})
        .to_string(),
        "(Σ (σ : UIntRanges). (σ ⤇ Int) ⇒ Int)"
    );
}

/// A `FullMap` lookup needs no proof of presence, and this pins the **rule** on a function
/// nothing can call.
///
/// `FullMap(Int, Int)` claims a value for every `Int`, and no producer has an unrefined
/// base type as its domain — a list literal's is a `UIntRange`, a group-by's is the
/// present-key refinement — so the annotation has no inhabitants. That is a fact about this
/// key type rather than the annotation form: `FullMap(_, Int)` is satisfied by a list
/// literal (`full_map_annotations_are_satisfiable`). The lookup itself is unreachable for
/// two unrelated reasons, a keyed domain needing the key to acquire its membership
/// refinement and a range domain needing `UIntRange` to stop relating only by equality
/// (`src/ccl/design/collections.md`, "Lookup: membership discharge").
#[test]
fn full_map_lookup_needs_no_membership_proof() {
    let f = "def f(m: FullMap(Int, Int)):\n";
    assert_eq!(
        infer_program(&indoc::formatdoc!(
            r#"
            {f}    m
            f"#
        ))
        .to_string(),
        "((Int ⤇ Int) ⇒ (Int ⤇ Int))",
        "the annotation is a data function, not a sum"
    );
    // The lookup yields the payload, refined by the extraction, not an Option.
    let found = infer_program(&indoc::formatdoc!(
        r#"
        {f}    m[1]!
        f"#
    ));
    assert_eq!(
        found.codomain().expect("function").peel_refinements(),
        &Type::Base(BaseType::Int)
    );
    // Total does not mean unchecked: the key still has to be a key.
    assert!(
        !infer_program_err(&indoc::formatdoc!(
            r#"
            {f}    m["a"]!
            f"#
        ))
        .is_empty(),
        "a String key must not reach an Int-keyed full map"
    );
    // The storefront shape — totality earned by refining the key type — keeps the
    // refinement on the domain rather than erasing it into a witness.
    assert!(
        infer_program(indoc::indoc! {r#"
            def f(m: FullMap({Int where _ > 0}, Int)):
                m
            f"#})
        .to_string()
        .contains("{Int | __elem > 0} ⤇ Int"),
        "a refined key type is the domain"
    );
}

/// Eliding a FullMap domain lets a literal satisfy the annotation at a binding or call.
/// This tests concrete range domains, not whether a full unrefined Int domain is inhabited.
#[test]
fn full_map_annotations_are_satisfiable() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            x: FullMap(_, Int) = [1,2,3]
            x"#})
        .to_string(),
        "(0..3 ⤇ Int)",
        "a binding takes the producer's own domain"
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(m: FullMap(_, Int)):
                sum(m)
            f([1,2,3])"#}),
        int(),
        "and so does a parameter, at a call site"
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def f(m: Array(3, Int)):
                sum(m)
            f([1,2,3])"#}),
        int(),
        "control: Array is the same shape with the range written out"
    );
}

/// A literal image can establish a group's presence for a key in that image.
/// See `src/ccl/design/collections.md`, "Lookup: membership discharge".
#[test]
fn literal_group_keys_are_proven_present() {
    for program in [
        indoc::indoc! {r#"
            g = groupby([1,1,2,2,3], \x -> x)
            sum(g(1))"#},
        indoc::indoc! {r#"
            g = groupby([1,1,2,2,3], \x -> x)
            sum(g(1)) + sum(g(2)) + sum(g(3))"#},
        indoc::indoc! {r#"
            g = groupby([1,1,2,2,3], \x -> x)
            sum([sum(x) for x in g]) + sum(g(2))"#},
    ] {
        assert_eq!(infer_program(program), int(), "{program}");
    }
}

/// A key outside the finite image cannot prove the group present.
#[test]
fn absent_group_keys_are_rejected() {
    for program in [
        indoc::indoc! {r#"
            g = groupby([1,1,2,2,3], \x -> x)
            sum(g(9))"#},
        indoc::indoc! {r#"
            groups = groupby([1, 2, 3], \x -> x)
            groups(0)"#},
        indoc::indoc! {r#"
            groups = groupby([1, 2, 3], \x -> x)
            apply0 = \g -> g(0)
            apply0(groups)"#},
    ] {
        let errs = infer_program_err(program);
        assert!(
            errs.iter()
                .map(|e| format!("{e:?}"))
                .any(|m| m.contains("where _ in ")),
            "the rejection must name the present-key domain the key fails to carry, \
             got {errs:?} for {program}"
        );
    }
}

/// FullMap(_, _) preserves the group-by domain at either annotation strength. Consuming the
/// groups under either is run in `a_keyed_annotation_compiles_and_runs`.
/// See `src/ccl/design/collections.md`, "`groupby`'s exact type".
#[test]
fn a_groupby_is_a_full_map_at_either_strength() {
    let gb = "groupby([1,2], \\v -> v)";
    // Bounded: `g` keeps the initializer's type, so the group-by's own binder survives.
    let bounded = infer_program(&indoc::formatdoc!(
        r#"
        g <: FullMap(_, _) = {gb}
        g"#
    ))
    .to_string();
    assert!(
        bounded.starts_with("((__gb_k: {Int | ") && bounded.contains("collection_contains"),
        "a group-by satisfies FullMap and keeps its present-key domain, got {bounded}"
    );
    // Exact: `g` binds at the annotation, whose binder the filled codomain names.
    let exact = infer_program(&indoc::formatdoc!(
        r#"
        g: FullMap(_, _) = {gb}
        g"#
    ))
    .to_string();
    assert!(
        exact.starts_with("((__map_k: {Int | ") && exact.contains("== __map_k"),
        "the exact form binds at the annotation's binder, got {exact}"
    );
    // And it is usable, not merely inhabited: consuming the groups sums them.
    assert_eq!(
        infer_program(&indoc::formatdoc!(
            r#"
                g: FullMap(_, _) = {gb}
                sum([sum(v) for v in g])"#
        )),
        int(),
        "an exact keyed annotation is consumable"
    );
    assert!(
        !infer_program_err(&indoc::formatdoc!(
            r#"
            g <: FullMap(Int, _) = {gb}
            g"#
        ))
        .is_empty(),
        "the bare key type is not the present-key domain, so it must not match"
    );
}

/// An **exact** keyed annotation fills its codomain from the initializer, and the fill
/// lands under the *annotation's* binder — so a reference to the initializer's binder is
/// respelled on the way in ([`Subst::aligned`], the alignment `constrain_go` draws its
/// codomain edge under).
///
/// Copying the codomain unaligned binds nothing: `Type::fun_like` closes over the
/// annotation's binder, which reaches no reference spelled as the initializer's, leaving
/// that name free in a stored type (`src/ccl/design/type-inference.md`, "The invariant").
/// That is unobservable in the result — both spellings *print* a bound-looking binder —
/// so this asserts the name the predicate carries, which is the one that differs.
///
/// A group-by is the only producer that reaches it: the fill needs a codomain that
/// references the binder at all, which takes a dependent collection.
#[test]
fn an_exact_keyed_annotation_aligns_the_filled_binder() {
    for ann in ["FullMap(_, _)", "Map(_, _)"] {
        let gb = if ann.starts_with("Map") {
            "box(groupby([1,2,3], \\x -> x))"
        } else {
            "groupby([1,2,3], \\x -> x)"
        };
        let ty = infer_program(&indoc::formatdoc!(
            r#"
            g: {ann} = {gb}
            g"#
        ))
        .to_string();
        assert!(
            ty.contains("== __map_k"),
            "`{ann}` must fill its codomain at its own binder, got {ty}"
        );
        assert!(
            !ty.contains("__gb_k") && !ty.contains("__box_k"),
            "no initializer binder may survive the fill, got {ty}"
        );
    }
}

/// A keyed annotation's **key type** is checked, not just the shape of the domain's
/// refinement: an `Int`-keyed `groupby` does not satisfy `Map(String, _)`.
///
/// The annotation is the **bounded** form so that what this pins is the subtyping edge:
/// a bound leaves `g` its own type and checks the edge, while an exact annotation binds
/// `g` at the annotation and fills `𝑉` from the initializer instead
/// ([`an_exact_keyed_annotation_aligns_the_filled_binder`] covers that path). A *written*
/// `𝑉` is one type with no binder to name, so a group-by's dependent codomain fails it
/// either way.
#[test]
fn keyed_entry_checks_the_annotated_key_type() {
    let gb = "box(groupby([1,2,3], \\x -> x))";
    assert!(
        !infer_program_err(&indoc::formatdoc!(
            r#"
            g <: Map(String, Collection(Int)) = {gb}
            g"#
        ))
        .is_empty(),
        "an Int-keyed group-by must not satisfy Map(String, _)"
    );
    // The same rejection with the value slot **elided**, which is the shape that reaches
    // the key-parameter obligation rather than failing on the value edge first. It is
    // what pins the key-type *equality*: the domain's membership predicate names the key
    // morphism, and `__elem` is *applied* to it, so the shared scheme variable receives
    // the base as a lower bound only. Without the [`Type::SharedHole`] equating the base
    // with the morphism's codomain, `String` and `Int` would join instead of conflicting
    // and this annotation would be accepted.
    assert!(
        !infer_program_err(&indoc::formatdoc!(
            r#"
            g <: Map(String, _) = {gb}
            g"#
        ))
        .is_empty(),
        "an Int-keyed group-by must not satisfy Map(String, _) with the value elided"
    );
    // Positive control: the right key type still reaches the annotation. The value type
    // is left elided — a group is a bare data function, and `Collection(Int)` is a sum
    // only a term can enter, so naming one there would be a second, unrelated rejection.
    let ty = infer_program(&indoc::formatdoc!(
        r#"
        g <: Map(Int, _) = {gb}
        g"#
    ))
    .to_string();
    // The key type, not a binder spelling: a reference to the type's own function is
    // stored as an index and rendered at whichever binder the type carries
    // (`src/ccl/design/type-inference.md`, "A binder reference is stored in one of two
    // forms"), so asserting the spelling would pin a display choice.
    assert!(
        ty.contains("Int") && ty.contains(": σ) ⤇ "),
        "the matching key type must still reach the annotation, got {ty}"
    );
}

/// `Set(𝐾)` lowers to `Map(𝐾, unit)` — a map whose payload is the single
/// `unit` a present key carries (`src/ccl/design/collections.md`, "The six collection
/// types"). The annotation is the only surface naming one here; the `set(…)` constructor
/// that *produces* one arrives later in the stack, so this pins the lowering arm on the
/// parameter form, which needs no producer.
///
/// The key type is carried rather than elided, which is what makes the arm more than a
/// shape: `Set(String)` and `Set(Int)` are different annotations.
#[test]
fn a_set_annotation_is_a_unit_valued_map() {
    let int_keyed = infer_program(indoc::indoc! {r#"
        def f(s: Set(Int)):
            s
        f"#})
    .to_string();
    assert!(
        int_keyed.contains("LosslessSubtypesOf(Int)") && int_keyed.contains("⤇ Unit"),
        "`Set(Int)` is a map over `Int` whose values are `unit`, got {int_keyed}"
    );
    let str_keyed = infer_program(indoc::indoc! {r#"
        def f(s: Set(String)):
            s
        f"#})
    .to_string();
    assert!(
        str_keyed.contains("LosslessSubtypesOf(String)"),
        "`Set(String)` must carry its own key type, got {str_keyed}"
    );
    let elided = infer_program(indoc::indoc! {r#"
        def f(s: Set(_)):
            s
        f"#})
    .to_string();
    assert!(
        elided.contains("⤇ Unit"),
        "an elided key leaves the payload stated, got {elided}"
    );
    // A list is `Int`-valued, so it is no set of `Int`s at either annotation strength.
    for code in [
        indoc::indoc! {r#"
        s: Set(Int) = [1,2,3]
        s"#},
        indoc::indoc! {r#"
        s <: Set(Int) = [1,2,3]
        s"#},
    ] {
        assert!(
            !infer_program_err(code).is_empty(),
            "an `Int`-valued collection must not satisfy `Set(Int)`: {code}"
        );
    }
}

/// **[Interim]** `sum(m)` type-checks today and sums a map's values, and this pins that
/// state rather than a rule. `Σ`-elimination (`Σ <: Fun`) is kind-blind, and it is the same
/// arm that makes `sum(xs)` work for a `List` and `[f(g) for g in groupby(…)]` work for a
/// group-by, so the map takes it too.
///
/// Direct consumption is the second route into a map's values, beside the widening
/// [`test_a_map_widens_to_collection_interim`] pins, and the nominal `Map` closes both: it has
/// no edge to a structural collection
/// (`src/ccl/design/collections.md`, "Telling `Set` and `Map` apart [Decided]"). This route is
/// the [Interim] "`for`-in binds the codomain for every kind" state rather than a second
/// subtyping hole: closing it means giving `Map` its own `Iterable` instance, chosen by its
/// nominal head
/// (`src/ccl/design/collections.md`, "The collection type is declared, not read off the shape").
/// When the operation layer lands this assertion flips to a rejection pointing at
/// `values(m)`.
#[test]
fn test_map_consumption_is_kind_blind_interim() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def g(m: Map(Int, Int)):
                sum(m)
            g"#})
        .to_string(),
        "(Σ (σ : LosslessSubtypesOf(Int)). (σ ⤇ Int) ⇒ Int)"
    );
}

#[test]
fn test_aggregate_over_scalar_lambda_is_rejected() {
    // Summing a plain lambda: a bare `λ` is a compute function, built concrete
    // `Compute` (kind is a provenance property, not a domain guess). `sum`
    // demands a `Data` collection to iterate, so the argument constraint is
    // `(Int ⇒ Int) <: (?  ⤇ Int)` — a concrete kind mismatch, rejected up front
    // in `constrain_fun_kind` (emission), never routed through a kind var.
    // Regression that a compute function supplied where a collection is demanded is a
    // clean error, not a silent miskind or a debug panic.
    let errs = infer_program_err(indoc::indoc! {r#"

            f = \i -> i + 1
            sum(f)"#});
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::TypeMismatch { ctx, .. }
                if ctx.contains("compute function") && ctx.contains("data collection")
        )),
        "expected a compute-where-data-required rejection, got {errs:?}"
    );
}

// A `def`/lambda parameter's type annotation is a **checking-mode declaration**
// that lowering must carry to the lambda so inference enforces it at the call
// site — mirroring variable ascription (`x: T = e`). Regression for a
// long-standing lowering gap: lowering attached only `Mut(…)`
// annotations and dropped every other one, so a `def` param was inferred purely
// from its body and any argument was accepted.
#[test]
fn test_def_param_annotation_enforced() {
    // A scalar annotation is enforced at the call site: an identity body infers
    // nothing on its own, so without the annotation any argument was accepted.
    // The parameter binds *at* `Int` (exact), so the argument's singleton does not
    // flow through it — that erasure is what makes an annotated parameter a
    // monomorphization boundary (see `test_exact_param_shares_one_specialization`).
    assert_eq!(
        infer_program(indoc! {r#"
        def g(a: Int):
            a
        g(1)
    "#}),
        int()
    );
    // The bounded form keeps it: `a` is inferred, bounded above by `Int`.
    assert_eq!(
        infer_program(indoc! {r#"
        def g(a <: Int):
            a
        g(1)
    "#}),
        int_lit(1)
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
        def g(a: Int):
            a
        g("x")"#})
        .is_empty()
    );
    // A `List(Int)` annotation enforces the element type through the annotation.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def g(a: List(Int)):
                sum(a)
            g(box([1, 2, 3]))"#}),
        int()
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            def g(a: List(Int)):
                sum(a)
            g(box(["a", "b"]))"#})
        .is_empty()
    );
    // An unannotated param still infers purely from use.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        def g(a):
            a
        g("x")"#}),
        str_lit("x")
    );
}

/// A Σ-typed parameter in a **multi-parameter** function, consumed. This needs all
/// three of the uncurried **tuple** param, a **Σ**, and a **consumption** — the
/// controls below isolate that — and it is what the single domain carrier buys: the
/// opened sum and the concrete tuple-field type reach one variable through the same
/// slot, where the merge reconciles them, instead of arriving as two independent
/// contributions that coalesce rejects as incompatible lower bounds.
#[test]
fn sigma_param_in_a_multi_param_function_is_consumable() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int), b: Int):
                    sum(a) + b
                f(box([1,2]),3)"#}),
        int()
    );
    // The single-Σ diagnosis, pinned so a future fix cannot pass for the wrong
    // reason: two Σ params must work too, and the controls must keep working.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int), b: List(Int)):
                    sum(a) + sum(b)
                f(box([1,2]),box([3,4,5]))"#}),
        int()
    );
}

/// A `List` parameter under a **domain-preserving** consumer, where the demand's
/// domain variable rides into the result rather than collapsing under a scalar. This
/// is the other half of the domain meet: the comprehension's fresh domain variable
/// meets the annotation's `UIntRanges`, and the sum is what survives — so the
/// result is a `List`, not a function over an unresolved domain.
#[test]
fn list_param_under_a_domain_preserving_consumer() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int)):
                    [x + 1 for x in a]
                sum(f(box([1,2])))"#}),
        int()
    );
    // Two consumers of one `List` param — a uniform one and a domain-preserving
    // one — so the annotation's kind meets two separate demands.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int)):
                    sum([x + 1 for x in a]) + sum(a)
                f(box([1,2]))"#}),
        int()
    );
}

/// The controls for the pin above — these pass today and must keep passing, since
/// they are what localize the failure to "tuple param + Σ + consumption".
#[test]
fn sigma_param_controls_single_and_unconsumed() {
    // Single Σ param, consumed.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int)):
                    sum(a)
                f(box([1,2]))"#}),
        int()
    );
    // Plain data function (not a Σ) alongside a scalar, consumed.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: Array(2,Int), b: Int):
                    sum(a) + b
                f([1,2],3)"#}),
        int()
    );
    // Σ present in a multi-param function but never consumed.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int), b: Int):
                    b
                f(box([1,2]),3)"#}),
        int()
    );
}

#[test]
fn test_multiarg_def_param_annotation_enforced() {
    // Each tupled parameter's annotation is enforced independently, and each
    // bounds its param rather than replacing it, so the caller's singleton
    // survives (see `test_def_param_annotation_enforced`).
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            def g(a: Int, b: String):
                a
            g(1, "x")"#}),
        int()
    );
    // Per-position modes inside the one tupled annotation: `a` exact, `b` bounded.
    assert_eq!(
        infer_program(indoc! {r#"
            def g(a <: Int, b: String):
                a
            g(1, "x")
        "#}),
        int_lit(1)
    );
    // Wrong type on `a` is rejected.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
        def g(a: Int, b: String):
            a
        g("x", "y")"#})
        .is_empty()
    );
    // Wrong type on `b` is rejected.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
        def g(a: Int, b: String):
            a
        g(1, 2)"#})
        .is_empty()
    );
    // Fully unannotated params still infer from use.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        def g(a, b):
            a + b
        g(1, 2)"#}),
        int()
    );
}

#[test]
fn test_list_comp_identity() {
    // [x for x in [1, 2]] — element type inferred from inner list
    assert_eq!(
        infer_program("[x for x in [1, 2]]"),
        Type::Fun {
            binder: cambra::ccl::FunBinder::None,
            fun_kind: cambra::ccl::FunKind::Data(None),
            domain: Box::new(Type::UIntRange(2)),
            codomain: Box::new(int()),
            capabilities: cambra::ccl::capabilities::Capabilities::none(),
        }
    );
}

#[test]
fn test_list_comp_arithmetic_body() {
    // [x + 1 for x in [1, 2]]
    assert_eq!(
        infer_program("[x + 1 for x in [1, 2]]"),
        Type::Fun {
            binder: cambra::ccl::FunBinder::None,
            fun_kind: cambra::ccl::FunKind::Data(None),
            domain: Box::new(Type::UIntRange(2)),
            codomain: Box::new(int()),
            capabilities: cambra::ccl::capabilities::Capabilities::none(),
        }
    );
}

#[test]
fn test_list_comp_two_gens() {
    // [x + y for x in [1, 2] for y in [10, 20]] — assert the full type.
    let ty = infer_program("[x + y for x in [1, 2] for y in [10, 20]]");
    assert_eq!(
        ty,
        Type::Fun {
            binder: cambra::ccl::FunBinder::None,
            fun_kind: cambra::ccl::FunKind::Data(None),
            domain: Box::new(Type::Tuple(vec![Type::UIntRange(2), Type::UIntRange(2)])),
            codomain: Box::new(int()),
            capabilities: cambra::ccl::capabilities::Capabilities::none(),
        },
        "got {ty}"
    );
}

#[test]
fn test_list_comp_with_filter() {
    // [x for x in [1, 2, 3] if x > 1] — codomain is Int
    let ty = infer_program("[x for x in [1, 2, 3] if x > 1]");
    assert_eq!(
        ty.codomain(),
        Some(int()),
        "expected codomain Int, got {ty}"
    );
}

#[test]
fn test_list_comp_non_bool_filter_rejected() {
    // [x for x in [1, 2, 3] if x] — the filter `x` is an Int, not a Bool.
    // The `if` guard lowers to a refinement predicate (a closed function
    // `D ⇒ Bool`); inference must reject the non-Bool predicate body rather
    // than silently accepting it.
    let errs = infer_program_err("[x for x in [1, 2, 3] if x]");
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::TypeMismatch { .. })),
        "expected a TypeMismatch from the non-Bool filter, got {errs:?}"
    );
}

// ---------------------------------------------------------------------------
// Aggregate tests
// ---------------------------------------------------------------------------

#[rstest]
#[case::sum("sum([1, 2, 3])", BaseType::Int)]
#[case::max("max([1, 2, 3])", BaseType::Int)]
#[case::min("min([1, 2, 3])", BaseType::Int)]
fn test_aggregate(#[case] code: &str, #[case] expected: BaseType) {
    assert_eq!(infer_program(code), Type::Base(expected));
}

// ---------------------------------------------------------------------------
// Tuple tests
// ---------------------------------------------------------------------------

#[test]
fn test_tuple() {
    assert_eq!(
        infer_program(r#"(1, "a")"#),
        Type::Tuple(vec![int_lit(1), str_lit("a")])
    );
}

#[test]
fn test_tuple_index() {
    assert_eq!(infer_program(r#"(1, "a").0"#), int_lit(1));
}

// ---------------------------------------------------------------------------
// Type annotation tests
// ---------------------------------------------------------------------------

/// An **exact** annotation (`x: T`) binds the variable *at* `T`: the value must be
/// admitted by it, and anything more precise the value carried is discarded — so
/// annotating a literal at its base widens it. The **bounded** form (`x <: T`) is
/// the one that keeps the value's own type; see `test_bounded_annotation_keeps_the_inferred_type`.
///
/// A `_` position declares nothing and is completed from the initializer, which is
/// what makes `x: _ = e` equivalent to `x = e`.
#[rstest]
#[case::literal(
    indoc::indoc! {r#"

        x: Int = 2
        x
        "#},
    int()
)]
#[case::bounded_literal(
    indoc::indoc! {r#"

        x <: Int = 2
        x
        "#},
    int_lit(2)
)]
#[case::expr(
    indoc::indoc! {r#"

        x: Int = 1 + 2
        x
        "#},
    int()
)]
#[case::wildcard(
    indoc::indoc! {r#"

        x: _ = 2
        x
        "#},
    int_lit(2)
)]
#[case::wildcard_str(
    indoc::indoc! {r#"

        x: _ = "hi"
        x
        "#},
    str_lit("hi")
)]
fn test_ann_assign_ok(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_program(code), expected);
}

#[test]
fn test_ann_assign_mismatch() {
    // x: String = 2; x — mismatch: annotation says String but value is Int
    let err = infer_program_err(
        indoc::indoc! {r#"

            x: String = 2
            x
            "#}
        .trim(),
    );
    assert!(
        err.iter()
            .any(|e| matches!(e, InferError::AnnotationMismatch { .. })),
        "expected AnnotationMismatch, got {err:?}"
    );
}

// ---------------------------------------------------------------------------
// Data source tests
// ---------------------------------------------------------------------------

#[test]
fn test_source_list_comp_element_type() {
    // [x for x in mysource()] with mysource registered as String
    let ty = infer_program_with_sources(
        "[x for x in mysource()]",
        &[("mysource", Type::Base(BaseType::String))],
    );
    assert_eq!(
        ty.codomain(),
        Some(string()),
        "expected codomain String, got {ty}"
    );
}

/// A `List(_)` annotation is a value-witness Σ (`Σ n. {Int where _ >= 0 and _ < n} ⤇ V`).
/// Injecting a concrete collection into it tests **membership in the witness's type kind** —
/// does the injecting domain realize the length witness (is it a range)? — which is a
/// predicate on a shape, not a subtype constraint. When the injecting collection is
/// *computed* (a comprehension), its domain is an inference variable at emit time and
/// has no shape to read, so the requirement is recorded as a **kinding constraint** on
/// that variable and decided where its position materializes. See
/// `src/ccl/design/type-inference.md`, "Membership is decided at materialization".
#[test]
fn test_comprehension_enters_a_list_annotation() {
    // The comprehension's domain resolves to `0..3` — a range — which realizes
    // the length witness, so the deferred entry is discharged.
    let ty = infer_program(indoc::indoc! {r#"

            x: List(Int) = box([y + 1 for y in [1, 2, 3]])
            x"#});
    // Modulo binder identity: two derivations, so the binders differ by construction.
    assert_eq!(
        ty.without_witness_binders(),
        Type::sum_over(TypeKind::UIntRanges, None, int(),).without_witness_binders(),
        "the discharged comprehension enters the annotation's own kind"
    );
    // An **exact** annotation binds `x` at the type written, so what comes back is
    // `List(Int)` itself — every index range, not the one domain this initializer
    // happens to have. What the discharge decides is whether the initializer may enter
    // it at all; `test_source_comprehension_rejected_by_list_annotation` is the same
    // program over a source, which may not. The narrowing reading is the **bounded**
    // form's (`x <: List(Int)`), pinned by
    // `list_param_meets_a_concrete_demand_at_the_narrower_domain`.
}

/// The dual of the above: a comprehension over a **source** resolves its domain to
/// `source(_)`, which is not a `UIntRange` and so does not inhabit the `List` kind. The
/// domain is already concrete where the annotation is checked, so Σ-width rejects it there
/// rather than recording a constraint for coalesce to fail on. A regression guard that the
/// kind is a genuine check and not a blanket accept.
#[test]
fn test_source_comprehension_rejected_by_list_annotation() {
    let errs = infer_program_with_sources_err(
        indoc::indoc! {r#"

            x: List(Int) = box([y + 1 for y in mysrc()])
            x"#},
        &[("mysrc", int())],
    );
    // The rejection's variant depends on which edge sees the concrete domain
    // first — the annotation subsumption, or the Σ-width kind containment on
    // the demand the annotation deposited. Both name the annotation against
    // `source(mysrc)`; what the guard holds is that the kind check is genuine.
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::AnnotationMismatch { .. } | InferError::TypeMismatch { .. }
        )),
        "expected the annotation to reject the source-domain collection, got {errs:?}"
    );
}

/// `a ++ b` (`Copair`) infers its domain as
/// `Type::Variant({_0: …, _1: …})` (the runtime genuinely
/// discriminates by operand) and its codomain as the *join* of branch
/// element types. For homogeneous unions the join collapses to the
/// common element type so consumers like `Sum` can constrain it
/// directly; heterogeneous unions surface `IncompatibleBounds` at
/// coalesce time (see `test_copair_heterogeneous_rejected`).
/// Pretty-printing flattens the synthetic `_N` domain tags so the
/// surface still reads as a bare union.
#[test]
fn test_copair_produces_variant_typed_domain() {
    let ty = infer_program_with_sources(
        "src1() ++ src2()",
        &[
            ("src1", Type::Base(BaseType::Int)),
            ("src2", Type::Base(BaseType::Int)),
        ],
    );
    let Type::Fun {
        domain: dom,
        codomain: cod,
        ..
    } = &ty
    else {
        panic!("expected Fun, got {ty}");
    };
    // Domain is a Variant with two anonymous positional (Index) tags.
    if let Type::Variant(tags, _) = &**dom {
        assert_eq!(tags.len(), 2, "expected 2-tag variant domain, got {ty}");
        assert!(
            tags.iter().all(|(k, _)| matches!(k, FieldKey::Index(_))),
            "expected anonymous positional Index tags, got {tags:?}"
        );
    } else {
        panic!("expected Variant domain, got {ty}");
    }
    // Codomain is the joined element type — Int, not a Variant.
    assert_eq!(
        **cod,
        Type::Base(BaseType::Int),
        "expected Int codomain (join of two Int branches), got {ty}"
    );
}

/// Heterogeneous `Copair` (`Int ++ String`) leaves the codomain
/// join with two incompatible lower-bound atoms, which
/// `coalesce_compact` rejects with `IncompatibleBounds`. Pinning this
/// behavior makes the rule explicit: there is no trait machinery yet
/// for "summable / joinable across distinct base types", so
/// heterogeneous unions are not value-typeable.
#[test]
fn test_copair_heterogeneous_rejected() {
    let errs = infer_program_with_sources_err(
        "src1() ++ src2()",
        &[
            ("src1", Type::Base(BaseType::Int)),
            ("src2", Type::Base(BaseType::String)),
        ],
    );
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::IncompatibleBounds { .. })),
        "expected IncompatibleBounds error, got {errs:?}"
    );
}

// ---------------------------------------------------------------------------
// GroupBy + aggregate tests
// ---------------------------------------------------------------------------

// A group-by's key type is its key function's codomain, and the lowering says so
// **directly** rather than leaving it to be recovered through the partition
// predicate's `==`.
//
// `__gb_k`'s only occurrence in the lowered shape is as an operand of that
// comparison, so without a stated relation its type can only arrive backwards
// along the operand requirement that relates a comparison's two sides — making a
// group-by's key inference depend on an operator's internals. One
// `Type::SharedHole` states it, carried by the key application and by the key binder's
// own domain; these cases pin that the key resolves to the key function's result type
// and not to the collection's element type. Asserted on the **base** of that domain: the
// domain itself is `{K | __elem ▷ (𝑚 ▷ collection_contains)}`, the present-key domain this group-by
// mints, and which keys are present is a different fact from what type they are.
//
// The relation is **not** visible in `test_lower_groupby`'s snapshots, because
// `symbolic` does not render annotations. These are the tests that cover it.
#[rstest]
#[case("groupby([1, 2, 3], \\x -> x)", int())]
#[case("groupby([(a=1, b=\"w\"), (a=2, b=\"e\")], \\r -> r.b)", string())]
fn test_groupby_key_type_comes_from_the_key_function(#[case] code: &str, #[case] key_ty: Type) {
    let ty = infer_program(code);
    let Type::Fun { domain, .. } = &ty else {
        panic!("a group-by is a function from key to partition, got {ty}");
    };
    assert_eq!(
        strip_refinements(domain),
        key_ty,
        "wrong key type for {code}"
    );
}

/// The bare type under any refinement layers — the local stand-in for
/// `ccl_utils::strip_refinements`, which is crate-private.
fn strip_refinements(ty: &Type) -> Type {
    let mut cur = ty;
    while let Type::Refinement(inner, _) = cur {
        cur = inner;
    }
    cur.clone()
}

/// The key type of the group-by in `code`'s result, which is expected to be a
/// tuple of two group-bys — one per instantiation / occurrence under test.
fn groupby_key_types(code: &str) -> (Type, Type) {
    let ty = infer_program(code);
    let Type::Tuple(parts) = &ty else {
        panic!("expected a pair of group-bys, got {ty}");
    };
    let key_of = |t: &Type| match t {
        // The **base** of the present-key domain; see
        // `test_groupby_key_type_comes_from_the_key_function`.
        Type::Fun { domain, .. } => strip_refinements(domain),
        other => panic!("a group-by is a function from key to partition, got {other}"),
    };
    (key_of(&parts[0]), key_of(&parts[1]))
}

// A `SharedHole` id states an identity, and that identity is scoped to the one
// lowered construct that minted it. Sharing is the whole point of the marker, so
// over-sharing is its characteristic failure — and it has two shapes, one per
// case here. Both collapse the two key types into a single variable, so both
// surface the same way: not as a wrong key type but as an `Int | String`
// collision that rejects the program outright.
//
//   - **Across instantiations of one construct.** A `def` is lowered once, so
//     its body carries one id however many times it is called. What keeps the
//     instantiations apart is not the marker but ordinary generalization:
//     `normalize_annotation` resolves the id to an inference variable minted at
//     the current level, and from then on freshening treats it like any other
//     quantified variable. The `def` here is the case that would notice if it
//     did not — e.g. if the variable were minted at level 0 and so never
//     generalized (the level caveat on `InferCtx::shared_holes`).
//   - **Across distinct constructs.** The id → variable memo lives on the
//     inference context, so every group-by in a program shares one table; ids
//     minted per construct must stay distinct within a lowering.
#[rstest]
#[case::polymorphic_def(indoc! {r#"
    def by_key(c, f):
        groupby(c, f)
    ints = by_key([1, 2, 3], \x -> x)
    strs = by_key([(a=1, b="w"), (a=2, b="e")], \r -> r.b)
    (ints, strs)
"#})]
#[case::two_occurrences(indoc! {r#"
    ints = groupby([1, 2, 3], \x -> x)
    strs = groupby([(a=1, b="w"), (a=2, b="e")], \r -> r.b)
    (ints, strs)
"#})]
fn test_groupby_key_relation_is_per_occurrence(#[case] code: &str) {
    assert_eq!(groupby_key_types(code), (int(), string()), "for {code}");
}

/// A lookup at the wrong key type is refused, and **membership is the reason**.
///
/// The key-type edge (`key_ty <: ⟨domain⟩`, contravariant) is directional, and a
/// directional edge can go slack without a resolution test noticing. It is not what
/// catches this today: the group-by's domain is the present-key domain, so a bare key
/// fails to carry the membership refinement before its base type is ever compared. This
/// pins the rejection that fires, so a change in which check catches it shows up here
/// rather than passing silently.
///
/// The key-type edge gets its own failure to stand on once a lookup discharges membership
/// (`src/ccl/design/collections.md`, "Lookup: membership discharge"). Until then the
/// `String` key type is unenforced at a lookup, and no test claims otherwise.
#[test]
fn a_lookup_at_the_wrong_key_type_is_refused_for_membership() {
    let errs = infer_program_err(indoc! {r#"
        groups = groupby([(a=1, b="w"), (a=2, b="e")], \r -> r.b)
        groups(1)
    "#});
    let msgs: Vec<String> = errs.iter().map(|e| format!("{e:?}")).collect();
    assert!(
        msgs.iter().any(|m| m.contains("where _ in ")),
        "the rejection must name the present-key domain the key fails to carry, got {errs:?}"
    );
    // The domain renders with its `String` base, so the hint is what says membership,
    // not the key type, refused the key.
    assert!(
        msgs.iter()
            .any(|m| m.contains("is not known to lie in the collection's domain")),
        "the key type is not yet what refuses this; if it is, the doc comment above and \
         the membership assertion are both stale: {errs:?}"
    );
}

/// **Dependent application discharges the binder to the argument.** The headline case
/// the Pi-type + substitution machinery unlocks: a function whose *result type mentions
/// its parameter*, applied at a concrete value, must have that value substituted into the
/// result — before it, the predicate kept the unbound binder.
///
/// The vehicle is a filtered comprehension over the parameter, which is dependent for the
/// ordinary reason (the body's type mentions `k`) and needs **no membership proof**. A
/// group-by key lookup would not serve: it couples this machinery to whether a bare key can
/// be shown present in a `Map`, an unrelated question that the proven operator
/// answers "no" by design (`src/ccl/design/collections.md`, "Lookup: membership
/// discharge").
#[test]
fn dependent_application_discharges_the_binder() {
    let f = "f = \\k -> [x for x in [1,2,3] if x == k]\n";
    // The function is genuinely dependent: its codomain refinement mentions the binder.
    assert!(
        infer_program(&format!("{f}f"))
            .to_string()
            .starts_with("((k: Int) ⇒ "),
        "the vehicle must be a dependent function"
    );
    assert_predicate_discharged(&infer_program(&format!("{f}f(0)")), "k");
}

/// O3 (**higher-order** dependent application): apply a dependent function through a
/// function-typed *parameter* whose type is still an inference variable at emit time.
/// `apply0`'s parameter `g` is a var when `g(0)` is emitted, so `apply` cannot peek its Pi
/// binder to build the identity correspondence — the discharge `[k ↦ 0]` must instead be
/// resolved at coalesce, once `g` resolves to the dependent function.
///
/// `apply0(f)` must therefore land on exactly what the *direct* `f(0)` yields.
#[test]
fn higher_order_dependent_application_discharges_the_binder() {
    let f = "f = \\k -> [x for x in [1,2,3] if x == k]\n";
    let direct = infer_program(&format!("{f}f(0)"));
    let through = infer_program(&indoc::formatdoc!(
        r#"
        {f}apply0 = \g -> g(0)
        apply0(f)"#
    ));
    assert_predicate_discharged(&through, "k");
    assert_eq!(
        through, direct,
        "applying through a function-typed parameter must give the same type as applying \
         directly"
    );
}

/// Shared assertion for the two discharge tests: `ty` is a data function whose domain
/// refinement mentions the discharged argument `0` and no longer references `binder`.
fn assert_predicate_discharged(ty: &Type, binder: &str) {
    let Type::Fun { domain: dom, .. } = ty else {
        panic!("expected a refined data function, got {ty}");
    };
    let [r] = dom.refinements() else {
        panic!("expected a singly-refined domain, got {ty}");
    };
    let pred = cambra::ccl::symbolic::symbolic(&r.predicate);
    assert!(
        !pred.contains(binder),
        "binder `{binder}` should be discharged, but the predicate still has it: {pred}"
    );
    assert!(
        pred.contains('0'),
        "discharged predicate should mention the argument 0: {pred}"
    );
}

/// `set(xs)` infers `{K | __elem ▷ (𝑚 ▷ collection_contains)} ⤇ unit` — this
/// site's key domain, deduplicated, each key mapped to `unit` (the
/// `Set(K) = Map(K, unit)` payload). The function is **Data** (`⤇`): a `set` *is* a
/// data collection, so its
/// outer lambda is stamped `Data` by provenance at lowering (like a
/// comprehension), which is what lets it inject into a nominal `Set(K)`.
#[test]
fn set_infers_deduped_keyed_unit_collection() {
    assert_eq!(
        infer_program("set([1,2,3])").to_string(),
        "({Int | __elem ▷ ([1, 2, 3] ▷ collection_contains)} ⤇ Unit)"
    );
}

/// `box(set(xs))` reaching the nominal `Set(K)` annotation. A `Set(K)` is
/// `Σ (𝐷 : LosslessSubtypesOf(K)). 𝐷 ⤇ unit`, and entering a sum is a term — so the `box` is required
/// and the annotation is then **kind containment**: this site's concrete key domain is
/// one of the domains `LosslessSubtypesOf(K)` ranges over. That works only because the constructor
/// stamps its own iteration binder with the present-key domain at lowering
/// (`present_key_domain`): containment reads the domain's *shape*, and it runs at
/// constraint-emission time, so a key domain that only became concrete at coalesce would
/// fall through to a mismatch. Regression guard for exactly that.
#[test]
fn set_injects_into_nominal_set_annotation() {
    // The **bounded** form keeps the one-candidate sum the `box` built: this site's
    // concrete key domain is the sole candidate. An exact `x: Set(Int)` binds `x` at the
    // annotation instead and gives back the abstract `LosslessSubtypesOf` sum, as
    // [`map_injects_into_nominal_map_annotation`] shows.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            x <: Set(Int) = box(set([1,2,3]))
            x"#})
        .to_string(),
        "Σ (σ : [{Int | __elem ▷ ([1, 2, 3] ▷ collection_contains)}]). (σ ⤇ Unit)"
    );
    // The **key type** flows too: it is a kind *parameter*, so the edge relates it
    // rather than ignoring it — and it survives the `box`, which reaches the annotation
    // by the cross-form width edge rather than the same-form one.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x <: Set(String) = box(set([1,2,3]))
            x"#})
        .is_empty(),
        "an Int-keyed set must not satisfy Set(String)"
    );
    // The codomain still flows: a `Set(Int)` is not a `Map(Int, Int)`.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x <: Map(Int, Int) = box(set([1,2,3]))
            x"#})
        .is_empty(),
        "a set's `unit` codomain must not satisfy Map(Int, Int)"
    );
}

/// A map's key domain is the image of the first component of each entry, and its codomain comes
/// from the second component. For literal rows the membership predicate holds the projected keys
/// as a list.
#[test]
fn map_infers_a_key_domain_over_the_value() {
    assert_eq!(
        infer_program("map([(1, 10), (2, 20)])").to_string(),
        "({Int | __elem ▷ ([1, 2] ▷ collection_contains)} ⤇ Int)"
    );
}

/// `box(map(kvs))` reaching the nominal `Map(K, V)` annotation, the `map` half of
/// [`set_injects_into_nominal_set_annotation`]. Both the key type and the codomain are
/// related by the edge, so neither a wrong key type nor a `Set`'s `unit` codomain
/// satisfies it.
#[test]
fn map_injects_into_nominal_map_annotation() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            x: Map(Int, Int) = box(map([(1, 10), (2, 20)]))
            x"#})
        .to_string(),
        "Σ (σ : LosslessSubtypesOf(Int)). (σ ⤇ Int)"
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x <: Map(String, Int) = box(map([(1, 10), (2, 20)]))
            x"#})
        .is_empty(),
        "an Int-keyed map must not satisfy Map(String, Int)"
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x <: Set(Int) = box(map([(1, 10), (2, 20)]))
            x"#})
        .is_empty(),
        "a map's value codomain must not satisfy Set(Int)"
    );
}

/// An undischarged group-by partition stores the key reference as a de Bruijn
/// index and displays it as the key binder's name. The two spellings are the
/// representation's contract end to end: identity is decided on the index, and
/// the reader sees the name (`src/ccl/design/type-inference.md`, "A binder
/// reference is stored in one of two forms" and "Display opens what it
/// descended through").
#[test]
fn test_groupby_partition_stores_an_index_and_renders_the_binder() {
    let ty = infer_program("groupby([1, 2, 3], \\x -> x)");
    let Type::Fun {
        binder: cambra::ccl::FunBinder::Whole(key_binder),
        codomain,
        ..
    } = &ty
    else {
        panic!("a group-by is a dependent function from key to partition, got {ty}");
    };
    let Type::Fun { domain: dom, .. } = &**codomain else {
        panic!("expected the partition function inside the key function, got {ty}");
    };
    let [r] = dom.refinements() else {
        panic!("expected a singly-refined partition domain, got {ty}");
    };
    // Stored: the reference is a bound index, not a free name. Read off the
    // term, because the *rendering* deliberately spells it as the binder.
    let TypedExprNode::BinOp { right, .. } = &r.predicate.node else {
        panic!("expected the dependent refinement, got {ty}");
    };
    let TypedExprNode::Var(reference) = &right.node else {
        panic!("expected a variable reference, got {ty}");
    };
    assert_eq!(
        reference.pi_bound_index(),
        Some(0),
        "the stored refinement must reference the key binder as an index: {ty}"
    );
    assert!(
        cambra::ccl::subst::type_free_vars(&ty).is_empty(),
        "no free name for the key binder may survive in the stored type: {ty}"
    );
    // Read: the reference spells as the binder, and no bare index survives
    // into a rendering — whole type or refinement on its own.
    let rendered = ty.to_string();
    assert!(
        rendered.contains(&format!("== {key_binder}")),
        "the rendered type must spell the reference as the binder: {rendered}"
    );
    assert!(
        !rendered.contains('#'),
        "no index may survive into a rendered type: {rendered}"
    );
    let refinement = dom.to_string();
    assert!(
        !refinement.contains('#'),
        "a refinement rendered detached from its function still spells the binder, \
         off the reference's own hint: {refinement}"
    );
}

// ---------------------------------------------------------------------------
// Case / if expression tests
// ---------------------------------------------------------------------------

#[rstest]
#[case::int(
    indoc::indoc! {r#"

        if True:
            1
        else:
            0
        "#},
    BaseType::Int
)]
#[case::string(
    indoc::indoc! {r#"

        if True:
            "yes"
        else:
            "no"
        "#},
    BaseType::String
)]
#[case::with_let(
    indoc::indoc! {r#"

        x = 5
        if x > 3:
            10
        else:
            0
        "#},
    BaseType::Int
)]
#[case::elif_chain(
    indoc::indoc! {r#"

        if True:
            1
        elif False:
            2
        else:
            3
        "#},
    BaseType::Int
)]
fn test_if_else(#[case] code: &str, #[case] expected: BaseType) {
    assert_eq!(infer_program(code), Type::Base(expected));
}

#[rstest]
#[case::int("1 if True else 0", BaseType::Int)]
#[case::string(r#""yes" if True else "no""#, BaseType::String)]
fn test_ternary(#[case] code: &str, #[case] expected: BaseType) {
    assert_eq!(infer_program(code), Type::Base(expected));
}

/// Arms of different types are rejected — as two incompatible lower-bound atoms
/// on the arms' join variable, which `coalesce_compact` reports as
/// `IncompatibleBounds`. A `Case`'s type is the join of its arms (they flow
/// one-way into one variable), so a collision surfaces at coalesce rather than
/// eagerly at the arm relation — the same place a heterogeneous list literal or
/// `Copair` reports it (see `test_copair_heterogeneous_rejected`).
#[test]
fn test_if_else_arm_type_mismatch() {
    let err = infer_program_err(
        indoc::indoc! {r#"

            if True:
                1
            else:
                "oops"
            "#}
        .trim(),
    );
    assert!(
        err.iter()
            .any(|e| matches!(e, InferError::IncompatibleBounds { .. })),
        "expected IncompatibleBounds, got {err:?}"
    );
}

// ---------------------------------------------------------------------------
// Edge cases: Self-application, unapplied lambdas, etc.
// ---------------------------------------------------------------------------

#[test]
fn test_self_application_types() {
    // `\x -> x(x)` is the MLsub poster child `(α ∧ (α ⇒ β)) ⇒ β`. With
    // both Apply edges one-way there is no var⇄var cycle, so it types
    // cleanly: the unconstrained `α` leg drops and the lambda infers as
    // `(?a ⇒ ?b) ⇒ ?c`, carrying unresolved `Infer` vars like any other
    // unapplied lambda. *Misusing* a self-applicator still errors — see
    // `self_application_rejected_without_panic` in `infer/solve.rs`.
    let ty = infer_program("\\x -> x(x)");
    assert!(
        matches!(&ty, Type::Fun { domain: d, .. } if matches!(&**d, Type::Fun { .. })),
        "expected a function-domained function type, got {ty:?}"
    );
}

/// An unapplied lambda is typed as precisely as its operators' requirements allow —
/// **both** ends — and no more.
///
/// `\x -> x + 1` carries `Addable(𝐴, Int ⇝ 𝑂)`. `Int` in the second position leaves
/// only the `Addable(Int, Int ⇝ Int)` row, and a single surviving row determines the
/// first position as much as the associated one: the parameter is `Int` because
/// nothing else could ever be passed. So it is deposited as an *upper* bound and the
/// domain closes.
///
/// The polarity is the point. An upper bound states what may flow *in*, which is
/// exactly what the requirement says; it invents no value, so a parameter the program
/// genuinely leaves unconstrained stays open — `open_both_ends` is that case, where
/// three rows survive and neither operand is pinned.
///
/// How much closes is a fact about today's table, not a stable property: adding
/// `Addable(Float, Int ⇝ Float)` would leave two rows disagreeing on both the operand
/// and the output, reopening both. Hence per-case expectations rather than a rule.
#[rstest]
#[case::comparison("f = \\x -> x > 1", Some(int()), bool_ty())]
#[case::arithmetic("f = \\x -> x + 1", Some(int()), int())]
#[case::arithmetic_string("f = \\x -> x + \"s\"", Some(string()), string())]
fn test_lambda_unapplied(
    #[case] defs: &str,
    #[case] expected_domain: Option<Type>,
    #[case] expected_codomain: Type,
) {
    let ty = infer_program(&yielding_f(defs));
    let Type::Fun {
        domain, codomain, ..
    } = &ty
    else {
        panic!("expected a function type, got {ty}");
    };
    assert_eq!(
        **codomain, expected_codomain,
        "the operator's trait determines the result",
    );
    match expected_domain {
        Some(expected) => assert_eq!(
            **domain, expected,
            "a single surviving instance determines the operand too",
        ),
        None => assert!(
            matches!(**domain, Type::Undetermined(_)),
            "an operand no single row determines stays open, got {domain}",
        ),
    }
}

/// The other half of [`test_lambda_unapplied`]: with every row still standing, a
/// requirement determines nothing and both operands stay open.
#[test]
fn an_undetermined_operand_stays_open() {
    let ty = infer_program(&yielding_f("f = \\a, b -> a + b"));
    let Type::Fun { domain, .. } = &ty else {
        panic!("expected a function type, got {ty}");
    };
    let Type::Tuple(params) = &**domain else {
        panic!("expected a tuple domain, got {domain}");
    };
    assert!(
        params.iter().all(|p| matches!(p, Type::Undetermined(_))),
        "`a + b` leaves every Addable row standing, so neither operand is pinned; \
         got {domain}",
    );
}

#[test]
fn test_generic_identity() {
    // f = \x -> x; f -> Fun(?a, ?b)
    // inference allows unconstrained parameters to remain unresolved.
    let ty = infer_program(indoc::indoc! {r#"
        f = \x -> x
        f"#});
    if let Type::Fun {
        domain: dom,
        codomain: cod,
        ..
    } = ty
    {
        assert!(matches!(*dom, Type::Undetermined(_)));
        assert!(matches!(*cod, Type::Undetermined(_)));
    } else {
        panic!("expected Fun type, got {ty}");
    }
}

// ---------------------------------------------------------------------------
// Subtyping / variance coverage
// ---------------------------------------------------------------------------

/// Tuple index propagation: `t[0]` flows the element's type out of a
/// heterogeneous tuple, exercising the partial-tuple / projection rule.
#[test]
fn test_tuple_index_heterogeneous() {
    assert_eq!(infer_program(r#"(1, "a").0"#), int_lit(1));
    assert_eq!(infer_program(r#"(1, "a").1"#), str_lit("a"));
}

/// An unconstrained identity applied to a concrete value must resolve all
/// inference variables — no `Type::Infer` should survive in the result.
#[test]
fn test_unconstrained_identity_applied_resolves() {
    // bind via Let so `f(5)` is a named call (lowering doesn't yet
    // support a lambda-literal in call position).
    let ty = infer_program(indoc::indoc! {r#"
        f = \x -> x
        f(5)"#});
    assert_eq!(ty, int_lit(5));
}

/// A refined comprehension carries its filter predicate as a refinement on
/// the inferred function's domain. The refinement now rides the constraint
/// lattice natively — `emit_lambda` lifts it onto the domain and
/// `constrain_subtype`/`coalesce` propagate it — rather than being
/// re-stitched by a post-pass. This pins that the inferred domain still
/// surfaces the refinement end-to-end through inference.
#[test]
fn test_filtered_comprehension_has_refinement_on_domain() {
    let ty = infer_program("[x for x in [1, 2, 3] if x > 1]");
    if let Type::Fun {
        domain: dom,
        codomain: cod,
        ..
    } = &ty
    {
        assert!(
            matches!(&**dom, Type::Refinement(_, _)),
            "expected Refinement-wrapped domain, got {ty}"
        );
        assert_eq!(**cod, int(), "expected codomain Int, got {ty}");
    } else {
        panic!("expected Fun type, got {ty}");
    }
}

/// Infer `code` and run the post-inference consistency wall over the result,
/// returning the program's type. The wall's failures are compiler bugs, not user
/// errors — `compile_program` panics on them — so a rule that types a program
/// must also survive its own re-run in Check mode.
fn infer_and_check(code: &str) -> Type {
    let mut lctx = LoweringContext::for_value();
    let mut expr = lower_uniquified(code.trim(), &mut lctx);
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    let ty = infer(&mut expr, &mut ictx).expect("inference failed");
    crate::ccl::infer::check_pre_channelize(
        &expr,
        &ictx.instances,
        crate::ccl::infer::CheckMode::Full,
    )
    .expect("post-inference consistency wall must accept the inferred tree");
    ty
}

#[test]
fn inference_and_check_use_the_programs_instance_table() {
    let ty = infer_and_check(indoc! {r#"
        type Money = Int
        instance Equatable(Money, Money)
        Money::new(1) == Money::new(2)
    "#});
    assert_eq!(ty.peel_refinements(), &Type::Base(BaseType::Bool));
}

/// A `Case` whose arms are *collections* survives the consistency wall, and the
/// restriction **both** arms establish survives with it: two identical filtered
/// comprehensions join to that same filtered domain, not to the bare `0..3`.
///
/// A collection carries its domain as a refinement on its `Fun` *domain*, where
/// subtyping is contravariant — which is why the arms must reach the node's type
/// by a join rather than by relating each arm to a *stripped* sibling: stripping
/// one side of a domain edge demands `[0, N] <: {[0, N] | p}` and rejects two arms
/// that are the same expression, and stripping both discards a domain that no
/// branch widens.
///
/// The arms' refinements differ in the uid of the term lambda their filter
/// introduces — `λ x#3 → x#3 > 1` against `λ x#6 → x#6 > 1`, one per lowering —
/// so the join rests on refinement identity being α-invariant
/// (`eq_term_modulo_ty_slots`). Comparing that binder by name splits the refinement
/// set and a `Data` domain then reports two domains that do not join.
#[test]
fn test_case_with_filtered_comprehension_arms_passes_consistency_wall() {
    let ty = infer_and_check(indoc::indoc! {r#"

            xs = [1, 2, 3]
            c = 1 > 0
            if c:
                [x for x in xs if x > 1]
            else:
                [x for x in xs if x > 1]
            "#});
    let Type::Fun {
        domain, codomain, ..
    } = &ty
    else {
        panic!("expected a collection type, got {ty}");
    };
    assert!(
        matches!(&**domain, Type::Refinement(..)),
        "the filter both arms establish must survive the join, got {ty}"
    );
    assert_eq!(**codomain, int(), "expected an Int codomain, got {ty}");
}

/// The same relation, one construct over: a `List`'s elements join into a shared
/// variable exactly as a `Case`'s arms do, so a list *of* filtered comprehensions
/// has to clear the wall too. The reconcile compares the rule-derived type to the
/// recorded one modulo refinements, and a join variable holds its operands' real
/// (refined) types in its bounds — where erasing the two compared types cannot
/// reach them.
#[test]
fn test_list_of_filtered_comprehensions_passes_consistency_wall() {
    let ty = infer_and_check(indoc::indoc! {r#"

            xs = [1, 2, 3]
            [[x for x in xs if x > 1]]
            "#});
    let Type::Fun {
        domain, codomain, ..
    } = &ty
    else {
        panic!("expected a collection type, got {ty}");
    };
    assert_eq!(
        **domain,
        Type::UIntRange(1),
        "expected a 1-element list, got {ty}"
    );
    assert!(
        matches!(&**codomain, Type::Fun { domain: d, .. } if matches!(&**d, Type::Refinement(..))),
        "the element's filtered domain must survive, got {ty}"
    );
}

/// A `Case`'s type is the **join** of its arms, so a refinement survives exactly
/// when every arm establishes it. Two arms that are the same literal *are* that
/// literal; two different ones are only their base.
#[rstest]
#[case::same_literal(indoc::indoc! {r#"
    c = 1 > 0
    5 if c else 5"#}, int_lit(5))]
#[case::different_literals(indoc::indoc! {r#"
    c = 1 > 0
    1 if c else 2"#}, int())]
#[case::inside_a_tuple(indoc::indoc! {r#"
    c = 1 > 0
    (1, 2) if c else (3, 4)"#}, Type::Tuple(vec![int(), int()]))]
#[case::at_depth(
    indoc::indoc! {r#"
        c = 1 > 0
        ((1, 2), 3) if c else ((4, 5), 6)"#},
    Type::Tuple(vec![Type::Tuple(vec![int(), int()]), int()])
)]
fn test_case_arms_join(#[case] code: &str, #[case] expected: Type) {
    assert_eq!(infer_and_check(code), expected);
}

/// Arms whose domains differ, both refinements of the *same* source domain. Two
/// data-collection arms join to a Σ over their candidate domains, so each arm's
/// filter is retained on its own candidate — neither picked (which would claim
/// positions the other branch does not produce) nor met into a single domain
/// (which would claim one domain satisfying both filters). Refinement is not a
/// special case here: the candidates are ordinary distinct domains, so this is
/// the same Σ formation as two structurally unrelated domains.
#[test]
fn test_case_arms_with_different_filters_become_sigma_candidates() {
    let ty = infer_and_check(indoc::indoc! {r#"

            xs = [1, 2, 3]
            c = 1 > 0
            if c:
                box([x for x in xs if x > 1])
            else:
                box([x for x in xs if x < 3])
            "#});
    let Some([w]) = ty.sum() else {
        panic!("expected a conditional collection (a sum), got {ty}");
    };
    let TypeKind::Enumerated(candidates) = w.type_kind() else {
        panic!("expected an enumerated type-witness, got {ty}");
    };
    assert_eq!(candidates.len(), 2, "expected both arms' domains, got {ty}");
    // Each candidate is the source domain under exactly one filter: its own arm's, and
    // only that one.
    for c in &candidates {
        let Type::Refinement(base, _) = c else {
            panic!("expected a filtered candidate domain, got {ty}");
        };
        assert_eq!(
            **base,
            Type::UIntRange(3),
            "expected the source domain under the filter, got {ty}"
        );
    }
    assert_ne!(
        candidates[0], candidates[1],
        "the two arms' filters must stay distinct, got {ty}"
    );
}

/// The same arms **consumed**, unboxed. The consumer's domain is a variable both arms' domains
/// reach, and neither takes the other's filter, so the arms keep their own domains and the join
/// reports them (`src/ccl/design/type-inference.md`, "A variable base takes a guarded bound").
#[rstest]
#[case::literal_sources(
    indoc! {"
        c = 1 > 0
        sum([x for x in [1, 2, 3] if x > 1] if c else [x for x in [1, 2, 3] if x > 2])
    "}
)]
#[case::one_source(
    indoc! {"
        xs = [1, 2, 3]
        c = 1 > 0
        sum([x for x in xs if x > 1] if c else [x for x in xs if x > 2])
    "}
)]
#[case::let_bound_arms(
    indoc! {"
        xs = [1, 2, 3]
        c = 1 > 0
        a = [x for x in xs if x > 1]
        b = [x for x in xs if x > 2]
        sum(a if c else b)
    "}
)]
#[case::in_a_definition(
    indoc! {"
        def f(c: Bool) => Int:
            xs = [1, 2, 3]
            sum([x for x in xs if x > 1] if c else [x for x in xs if x > 2])
        f(1 > 0)
    "}
)]
#[case::max(
    indoc! {"
        xs = [1, 2, 3]
        c = 1 > 0
        max([x for x in xs if x > 1] if c else [x for x in xs if x > 2])
    "}
)]
fn consumed_arms_with_different_filters_have_no_join(#[case] code: &str) {
    let rendered = format!("{:?}", infer_program_err(code));
    assert!(
        rendered.contains("Collection domains have no common answer")
            && rendered.contains("> 1")
            && rendered.contains("> 2"),
        "expected the domain-join rejection naming both filters, got:\n{rendered}"
    );
}

/// Arms that reach the conditional as a definition's parameters meet at one domain variable,
/// whose merge unions their filters. The report names the two domains the program wrote, not
/// that union.
#[test]
fn arms_passed_as_parameters_are_reported_with_their_own_domains() {
    let rendered = format!(
        "{:?}",
        infer_program_err(indoc! {"
            def f(c: Bool, a, b) => Int:
                sum(a if c else b)
            xs = [1, 2, 3]
            f(1 > 0, [x for x in xs if x > 1], [x for x in xs if x > 2])
        "})
    );
    let domains = rendered
        .split("Conflicting Domains: ")
        .nth(1)
        .and_then(|rest| rest.lines().next())
        .unwrap_or_else(|| panic!("expected the domain-join rejection, got:\n{rendered}"));
    let written: Vec<&str> = domains.split(" vs ").collect();
    assert_eq!(written.len(), 2, "two domains, got: {domains}");
    assert!(
        written
            .iter()
            .any(|d| d.contains("> 1") && !d.contains("> 2"))
            && written
                .iter()
                .any(|d| d.contains("> 2") && !d.contains("> 1")),
        "each domain as the program wrote it, got: {domains}"
    );
}

/// Consumed arms under one filter are one domain, and join: written inline, bound by `let`, or
/// passed as a definition's parameters. Each comprehension over `xs` reads one shared
/// A-normalization temp, so the two filters are one predicate. Two `Indexable::values` reads of
/// `xs` share one temp in the same way.
#[rstest]
#[case::inline(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 0
    sum([x for x in xs if x > 1] if c else [x for x in xs if x > 1])
"})]
#[case::let_bound(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 0
    a = [x for x in xs if x > 1]
    b = [x for x in xs if x > 1]
    sum(a if c else b)
"})]
#[case::parameters(indoc! {"
    def f(c: Bool, a, b) => Int:
        sum(a if c else b)
    xs = [1, 2, 3]
    f(1 > 0, [x for x in xs if x > 1], [x for x in xs if x > 1])
"})]
#[case::values(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 0
    a = [x for x in summon(Indexable(_))::values(xs) if x > 1]
    b = [x for x in summon(Indexable(_))::values(xs) if x > 1]
    sum(a if c else b)
"})]
fn consumed_arms_with_one_filter_join(#[case] code: &str) {
    assert_eq!(infer_program(code), int());
}

/// An arm over a filtered comprehension ranges over the filtered domain, and a sibling over the
/// unfiltered source does not, though the filters the two arms add are one. The join refuses
/// them, naming each arm's whole domain: the inner filter stays with its own arm.
#[rstest]
#[case::same_outer_filter(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 2
    t = 1 > 0
    sum([y for y in [x for x in xs if x > 1] if t] if c else [x for x in xs if t])
"})]
#[case::let_bound_inner(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 2
    ys = [x for x in xs if x > 1]
    sum([y for y in ys if y < 3] if c else [x for x in xs if x < 3])
"})]
#[case::inline_inner(indoc! {"
    xs = [1, 2, 3]
    c = 1 > 2
    sum([y for y in [x for x in xs if x > 1] if y < 3] if c else [x for x in xs if x < 3])
"})]
fn an_inner_filter_stays_with_its_own_arm(#[case] code: &str) {
    let rendered = format!("{:?}", infer_program_err(code));
    let domains = rendered
        .split("Conflicting Domains: ")
        .nth(1)
        .and_then(|rest| rest.lines().next())
        .unwrap_or_else(|| panic!("expected the domain-join rejection, got:\n{rendered}"));
    let written: Vec<&str> = domains.split(" vs ").collect();
    assert_eq!(written.len(), 2, "the two arms' domains, got: {domains}");
    assert!(
        written.iter().filter(|d| d.contains("> 1")).count() == 1,
        "the inner filter on one arm's domain only, got: {domains}"
    );
}

// ---------------------------------------------------------------------------
// Defer / Feed / Define typing rules (pre-channelize trees)
// ---------------------------------------------------------------------------
//
// These tests run inference on lowered-but-NOT-channelized trees, exercising
// the `Defer`/`Feed`/`Define` typing rules directly: a defer binding types
// as a feed history `feed(δ ⤇ value)`, feeds contribute `Fun(δ, elem)` channel
// shapes into it, defines set the whole collection outright, and reads discharge
// transparently through the feed place as that collection. A channel's *domain* is a
// rigid nominal `Type::ChanDom(d)` minted at the `let d: Feed(_)` site, so
// reads type concretely against that name at inference (no `Infer` residue);
// `channelize` later substitutes the assembled channel domain for `ChanDom`.

/// Destructure `ty` as a feed history `feed(domain ⤇ value)` and return the
/// channel's element type `value`; panics otherwise. A feed reads as its whole
/// collection, so its element type is the history's `value` slot directly (there is
/// no separate scalar payload to peel — scalar `<<=` is rejected by typing).
fn feed_value(ty: &Type) -> Type {
    ty.codomain()
        .unwrap_or_else(|| panic!("expected a collection value read, got {ty}"))
}

#[test]
fn test_defined_defer_is_feed_of_collection() {
    // `<<=` sets the whole channel; its RHS must be a collection (a `Fun`),
    // so the feed's element type is the collection's element.
    let ty = infer_program(indoc::indoc! {r#"
        x: Feed(_)
        x <<= [1,2,3]
        x"#});
    assert_eq!(feed_value(&ty), int());
}

#[test]
fn test_scalar_define_is_rejected() {
    // A scalar `<<=` RHS is disallowed — `<<=` only accepts collections
    // (`Fun`s), so an `Int` fails to align with the channel's collection type.
    let errs = infer_program_err(indoc::indoc! {r#"
        x: Feed(_)
        x <<= 1
        x"#});
    assert!(
        !errs.is_empty(),
        "a scalar defined into a feed channel must be a type error"
    );
}

#[test]
fn test_fed_defer_is_feed_of_channel() {
    let ty = infer_program(indoc::indoc! {r#"
        x: Feed(_)
        [x << i for i in [1,2,3]]
        x"#});
    assert_eq!(feed_value(&ty), int());
}

#[test]
fn test_scalar_feeds_join_in_channel() {
    let ty = infer_program(indoc::indoc! {r#"
        x: Feed(_)
        x << 1
        x << 2
        x"#});
    assert_eq!(feed_value(&ty), int());
}

#[test]
fn test_defined_defer_reads_through_aggregate() {
    // A collection define sets the channel outright; `sum` reads the feed as
    // that collection and aggregates it to a scalar.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        x: Feed(_)
        x <<= [1,2,3]
        sum(x)"#}),
        int()
    );
}

#[test]
fn test_fed_defer_reads_through_aggregate() {
    // `sum` consumes the feed as its read view `(α ⤇ γ)`.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        x: Feed(_)
        x << 1
        x << 2
        sum(x)"#}),
        int()
    );
}

#[test]
fn test_defer_chain_flattens_feeds() {
    // `x <<= y` sets x's channel to y's whole read view. A feed reads through to
    // that view, so x gets y's collection directly (a single feed layer, not
    // nested); channelize later binds x to y's channel.
    let ty = infer_program(indoc::indoc! {r#"
        x: Feed(_)
        y: Feed(_)
        x <<= y
        y <<= [0, 1]
        x"#});
    assert_eq!(feed_value(&ty), int());
}

#[test]
fn test_heterogeneous_feeds_error() {
    let errs = infer_program_err(indoc::indoc! {r#"
        x: Feed(_)
        x << 1
        x << "s"
        x"#});
    assert!(
        !errs.is_empty(),
        "Int and String feeds into one defer must collide"
    );
}

#[test]
fn test_feed_through_param_flows_back_to_caller() {
    // ParamAsTarget: g feeds its parameter. The call edge
    // `Feed(ρ_x) <: c` meets the feed's `c <: Feed(ρ_f)` upper bound,
    // and invariance carries g's contribution back into ρ_x — so the
    // String contribution collides with the direct Int feed.
    let errs = infer_program_err(indoc::indoc! {r#"

            def g(c: Feed(_)):
              c << "s"
              c
            x: Feed(_)
            g(&x)
            x << 1
            x"#});
    assert!(
        !errs.is_empty(),
        "a String fed through g's parameter must collide with the Int fed directly"
    );
}

#[test]
fn test_feed_through_param_compatible_types_ok() {
    // Same shape with compatible contributions: both land in ρ_x as Int.
    let ty = infer_program(indoc::indoc! {r#"

            def g(c: Feed(_)):
              c << 100
            x: Feed(_)
            g(&x)
            x << 1
            x"#});
    assert_eq!(feed_value(&ty), int());
}

#[test]
fn test_plain_value_to_feeding_param_errors() {
    // `g(5)` where g feeds its parameter: a plain value reaches a parameter that borrows.
    let errs = infer_program_err(indoc::indoc! {r#"

            def g(c: Feed(_)):
              c << 1
              c
            g(5)"#});
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::Place {
                defect: PlaceDefect::BorrowMissing,
                ..
            }
        )),
        "a value passed to a feeding parameter must report the missing borrow, got {errs:?}"
    );
}

#[test]
fn test_unbound_feed_target_errors() {
    let errs = infer_program_err("x << 1");
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::UnboundVariable(n) if n == "x")),
        "feeding an unbound name must report UnboundVariable, got {errs:?}"
    );
}

#[test]
fn test_generalized_defer_function_specializes_per_element_type() {
    // A defer minted inside a generalized function instantiates a fresh
    // feed place (and element type) per call site — monomorphize then
    // specializes per resolved Feed type.
    let ty = infer_program(indoc::indoc! {r#"

            def make(v):
              x: Feed(_)
              x << v
              saved = x
              saved
            a = make(1)
            b = make("s")
            (a, b)"#});
    let Type::Tuple(elems) = &ty else {
        panic!("expected a pair of collection values, got {ty}");
    };
    // The contributed value's type flows into the channel whole, so each feed's
    // element type is the literal that was fed to it.
    assert_eq!(feed_value(&elems[0]), int_lit(1));
    assert_eq!(feed_value(&elems[1]), str_lit("s"));
}

// ---------------------------------------------------------------------------
// Projection (`.`) vs. lookup (`[…]`)
// ---------------------------------------------------------------------------

/// `.` projects a product and `[…]` looks up a collection. The spellings are disjoint,
/// so lowering never has to guess which operation a bracket was — a guess it has no
/// types to make, and the wrong one for `xs[0]`, the commonest subscript anyone writes
/// (`docs/chl-spec.md`, "3.9 Subscript and attribute access").
#[test]
fn dot_projects_and_brackets_look_up() {
    // Both keyings project, on the shapes that have them. Projection *selects* an
    // element rather than computing one, so the element's own singleton survives.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = (1, "a")
        t.0"#}),
        int_lit(1)
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = (1, "a")
        t.1"#}),
        str_lit("a")
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        r = (a=1, b=2)
        r.b"#}),
        int_lit(2)
    );

    // A tuple is a heterogeneous product, not a finite function, so it has no domain to
    // look up in — however the index is spelled, literal or not.
    for program in [
        indoc::indoc! {r#"
        t = (1, "a")
        t[0]!"#},
        indoc::indoc! {r#"
        t = (1, 2)
        i = 0
        t[i]!"#},
    ] {
        let errs = infer_program_err(program);
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::ExpectedFunction { .. })),
            "a tuple has no domain to look up in: `{program}` gave {errs:?}"
        );
        assert!(
            errs.iter().any(|e| format!("{e:?}").contains("`.0`")),
            "the rejection must name the projection spelling: {errs:?}"
        );
    }
}

/// The two keyings are one operation differing only in the key, so they compose freely
/// in either order and to any depth.
#[test]
fn positional_and_named_projection_compose() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        r = (p=(1, "a"))
        r.p.1"#}),
        str_lit("a")
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = ((a=1), 2)
        t.0.a"#}),
        int_lit(1)
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = ((1, 2), 3)
        t.0.1"#}),
        int_lit(2)
    );
}

/// The brace *type* forms and `.` agree on keying: `{T, U}` is a tuple type, projected
/// positionally; `{name: T}` is a record type, projected by name.
///
/// Both are **exact** annotations (`x: T`), so each binds its variable *at* the declared
/// type and the literals' singletons are discarded — the projection yields the declared
/// field type rather than the value that went in (`test_ann_assign_ok` pins that rule
/// directly). The keying is what is at issue here, not the precision.
#[test]
fn brace_type_annotations_project_by_their_keying() {
    assert_eq!(
        infer_program(indoc! {r#"
        t: {Int, Bool} = (1, True)
        t.0
    "#}),
        int()
    );
    assert_eq!(
        infer_program(indoc! {r#"
        r: {a: Int} = (a=1)
        r.a
    "#}),
        int()
    );
    // A *one*-element tuple type carries the trailing comma, like the `(e,)` term.
    assert_eq!(
        infer_program(indoc! {r#"
        t: {Int,} = (1,)
        t.0
    "#}),
        int()
    );
    // A one-*field* record type needs no comma — `a: Int` already marks the form.
    assert_eq!(
        infer_program(indoc! {r#"
        r: {a: Int,} = (a=1)
        r.a
    "#}),
        int()
    );
}

/// The empty product is `Unit`, and it is the *only* empty product: `{}` in an
/// annotation, an empty tuple term, and an empty record term all land on the same
/// type, so no two passes can disagree about which empty spelling a node has
/// (`docs/chl-spec.md`, "6.6 The empty product is unit").
#[test]
fn the_empty_product_is_unit() {
    let unit = Type::Base(BaseType::Unit);
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        x: {} = ()
        x"#}),
        unit
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        x = ()
        x"#}),
        unit
    );
    // `{}` really constrains: a non-unit value against it is an annotation error.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x: {} = 1
            x"#})
        .is_empty(),
        "`{{}}` is the unit type, so an `Int` must not satisfy it"
    );
}

/// A projection whose target's type is still a *variable* where the projection is
/// emitted: the node states a requirement — "a product with this key" — rather than
/// deciding a shape, so an inferred parameter recovers its shape from the call site, and
/// an argument with no such key is rejected there.
#[test]
fn projection_through_an_inferred_parameter() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        def f(x):
            x.1
        f((1, 2))"#}),
        int_lit(2)
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        def f(r):
            r.a
        f((a=7))"#}),
        int_lit(7)
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            def f(x):
                x.0
            f(1)"#})
        .is_empty(),
        "an `Int` has no positions to project"
    );
}

/// The diagnostics for a projection that cannot land say what the shape actually has.
///
/// Both failures otherwise report a shape the program never had, because a positional
/// requirement is an open tuple of every position up to the one asked for (`.99` demands
/// 100 positions) and a named one is a one-field record — partial shapes that read as
/// internal machinery next to the value's own type.
#[test]
fn projection_diagnostics_name_the_shape() {
    // Past the end of a tuple: the position asked for, and the width there is.
    let errs = infer_program_err(indoc::indoc! {r#"
        t = (1, 2, 3)
        t.99"#});
    let msg = format!("{:?}", errs[0]);
    assert!(
        msg.contains("No position .99") && msg.contains("3 positions"),
        "expected the requested position and the tuple's width, got: {msg}"
    );

    // Wrong keying: a record has names and a tuple has positions, which is the whole
    // content of the failure and what the bare shapes do not say.
    for program in [
        indoc::indoc! {r#"
        r = (a=1)
        r.0"#},
        indoc::indoc! {r#"
        t = (1, 2, 3)
        t.b"#},
    ] {
        let errs = infer_program_err(program);
        assert!(
            errs.iter()
                .any(|e| format!("{e:?}").contains("keyed by field *name*")),
            "expected the record/tuple keying hint for `{program}`, got {errs:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// LetRec typing (direct construction — no surface syntax emits LetRec yet)
// ---------------------------------------------------------------------------

/// Direct-construction tests for the [`TypedExprNode::LetRec`] typing rule:
/// every binding's declared type is bound over the whole group (mutual
/// recursion), each binding body checks against its declaration, and the
/// node synthesizes the letrec body's type. Constructed as raw `Expr`s
/// because nothing in the pipeline emits `LetRec` yet (the unified phase of
/// `src/ccl/design/mutability.md` lands it later).
mod letrec_typing {
    use cambra::ccl::Occurrence;
    use cambra::ccl::infer::{TypeInferenceContext, infer};
    use cambra::ccl::{
        ArithmeticKind, BinOpKind, BindingTransparency, Builtin, Expr, Lit, Type, TypedBinding,
        TypedExprNode,
    };
    use cambra::interpreter::BaseType;

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    /// `get_prev_seq((history, position, default))` — the tupled-argument
    /// application convention (same as `FinalOrDefault`).
    fn get_prev_seq(history: Expr, position: Expr, default: Expr) -> Expr {
        Expr::apply(
            Expr::tuple(vec![history, position, default]),
            Expr::builtin(Builtin::GetPrevSeq),
        )
    }

    fn typed_binding(name: &str, ty: Type) -> TypedBinding {
        TypedBinding {
            parameter_mode: Default::default(),
            occurrence: Occurrence::mint(),
            name: name.into(),
            ty,
            user_annotation: None,
            transparency: BindingTransparency::Transparent,
            site: None,
        }
    }

    /// The design's induction-recurrence shape typechecks end-to-end through
    /// `infer` + the strict `typecheck` wall:
    /// `letrec cnt : [0,3] ⇒ Int = λ r → get_prev_seq((cnt, r, 0)) + 1 in cnt`.
    /// The body's self-reference resolves against the group scope at the
    /// declared type, and the guard builtin's polymorphic scheme pins
    /// `ι = [0,3]`, `ν = Int`.
    #[test]
    fn guarded_single_binding_letrec_typechecks() {
        // The recurrence carrier is a *data collection* (`⤇`): `cnt` is indexed
        // by the iteration domain `0..3` and read back through `get_prev_seq`,
        // whose history argument demands `Data`. Declaring it `Compute`
        // (`Type::fun`) is the miskind the kind edge catches at the recurrence's
        // introduction.
        let cnt_ty = Type::data_fun(Type::UIntRange(3), int());
        let def = Expr::lambda(
            "r",
            Occurrence::mint(),
            Type::UIntRange(3),
            Expr::binop(
                get_prev_seq(Expr::var("cnt"), Expr::var("r"), Expr::lit(Lit::int(0))),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::lit(Lit::int(1)),
            ),
        );
        let mut expr = Expr::letrec(
            vec![(typed_binding("cnt", cnt_ty.clone()), def)],
            Expr::var("cnt"),
        );

        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ty = infer(&mut expr, &mut ctx).expect("inference succeeds");
        assert_eq!(
            ty, cnt_ty,
            "the letrec's type is its body's (a read of cnt)"
        );
        crate::ccl::infer::typecheck(&expr, &ctx.instances, crate::ccl::infer::CheckMode::Full)
            .expect("strict typecheck passes");

        // The shape is also well-formed by the guardedness check.
        let TypedExprNode::LetRec { bindings, .. } = &expr.node else {
            panic!("letrec node preserved");
        };
        assert_eq!(bindings[0].0.ty, cnt_ty, "binder slot resolved in place");
        cambra::ccl::letrec::check_letrec_causal(bindings).expect("causal group");
    }

    /// A binding body whose type conflicts with its declared binding type is
    /// rejected: `letrec x : Int = "s" in x`.
    #[test]
    fn conflicting_declared_binding_type_is_rejected() {
        let mut expr = Expr::letrec(
            vec![(
                typed_binding("x", int()),
                Expr::lit(Lit::String("s".into())),
            )],
            Expr::var("x"),
        );
        infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(crate::ccl::lower::std_instances()),
        )
        .expect_err("String body against an Int declaration must fail");
    }

    /// Mutual scope: binding A's body references B and vice versa — both
    /// resolve against the group scope (the whole group is bound before any
    /// body is emitted), and the letrec body sees both.
    #[test]
    fn mutual_two_binding_scope_resolves() {
        let mut expr = Expr::letrec(
            vec![
                (typed_binding("a", int()), Expr::var("b")),
                (typed_binding("b", int()), Expr::var("a")),
            ],
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::var("b"),
            ),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ty = infer(&mut expr, &mut ctx).expect("mutually referencing bindings resolve");
        assert_eq!(ty, int());
        crate::ccl::infer::typecheck(&expr, &ctx.instances, crate::ccl::infer::CheckMode::Full)
            .expect("strict typecheck passes");
    }
}

/// A conditional collection reaching a **collapsing** consumer through a variable — a
/// `let` binding or a UDF parameter — rather than directly. The arms' domains then
/// arrive as bounds on one domain position instead of as two function shapes meeting, and
/// reading that position as a *join* rather than a collision is what makes it work
/// (`denoted_domains`, in `src/ccl/infer/solver/compact.rs`).
#[test]
fn conditional_collection_consumed_through_a_variable() {
    let c = "box([1, 2]) if True else box([1, 2, 3])";
    // Through a `let`.
    assert_eq!(
        infer_program(&indoc::formatdoc!(
            r#"

                x = {c}
                sum(x)"#
        )),
        int()
    );
    // Through a UDF parameter.
    assert_eq!(
        infer_program(&indoc::formatdoc!(
            r#"

                def f(c):
                    sum(c)
                f({c})"#
        )),
        int()
    );
    // Directly, which reaches the consumer as two function shapes and was already fine —
    // kept so a regression cannot hide behind the cases above.
    assert_eq!(infer_program(&format!("sum({c})")), int());
}

/// **Domain-preserving** consumption of a conditional collection — a comprehension,
/// which carries the domain into its own result rather than collapsing it.
///
/// Directly over the `Case` and through a **variable** alike, the comprehension iterates
/// the source where it stands: `crate::ccl::comprehension` encodes a `Case` source like
/// any other, and A-normalization names it. The distribution over the witness happens at
/// the type level, and the sum has to survive it: the comprehension's result ranges over
/// whichever domain the source took, which is the same sum again.
///
/// No `Type::Sigma` exists at constraint time here — a Σ is built only by an annotation
/// and by coalesce — so the arms arrive as two `Fun` *lower bounds* on one variable, and
/// the consumer's `apply` records `?v <: (__arg: ?d) ⇒ ?r`. What makes this work is that
/// the closure step unions those lower bounds' domains into the sum and relates the domain
/// edge once, instead of relating each candidate pointwise and demanding `?d` lie below both.
///
/// Every route agrees, including a **UDF parameter** — where the consumer's demand is
/// recorded while typing the body, before any candidate exists. Constraint order does not
/// matter because the join is not a snapshot taken when the demand arrives: a variable's
/// denotation is read from its lower bounds at the moment its own outgoing edge is drawn,
/// which is after the arguments have landed.
#[test]
fn domain_preserving_consumption_of_a_conditional_collection() {
    let c = "box([1, 2]) if True else box([1, 2, 3])";

    for program in [
        // Directly over the `Case`.
        format!("[y + 1 for y in {c}]"),
        // Through a `let` — candidates recorded before the demand.
        indoc::formatdoc!(
            r#"

                x = {c}
                [y + 1 for y in x]"#
        ),
        // Through a UDF parameter — demand recorded before the candidates.
        indoc::formatdoc!(
            r#"

                def f(c):
                    [y + 1 for y in c]
                f({c})"#
        ),
        // And with the argument itself `let`-bound, so the sum crosses two variables.
        indoc::formatdoc!(
            r#"

                def f(c):
                    [y + 1 for y in c]
                x = {c}
                f(x)"#
        ),
    ] {
        assert_eq!(
            projected_candidates(&infer_program(&program)),
            ranges(&[2, 3]),
            "domain-preserving consumption is keyed by the sum's witness: {program}"
        );
    }
}

/// The binder slot records the type the binder is **bound at**, which for an
/// annotated `let` is not its initializer's type.
///
/// This is the property the `Mut` discipline and the transaction-mutable variable scan
/// read, and it is the reason neither has to consult `user_annotation` (which
/// inference clears) as a proxy. Each case below is one where the two types
/// differ, so a slot filled from the initializer would give the wrong answer.
mod binder_slot_records_the_bound_at_type {
    use super::*;
    use cambra::ccl::{Expr, TypedBinding};

    /// The `Let` binder for `name`, after lowering + inference.
    fn binder_of(code: &str, name: &str) -> TypedBinding {
        // Via `walk_binders`, so a mutable variable introduction (`MutDecl`) is found as
        // readily as a `let` — and so this helper cannot go stale against a new
        // binder-bearing node.
        fn find(expr: &Expr, name: &str, out: &mut Option<TypedBinding>) {
            expr.walk_binders(|b| {
                if b.name.base() == name {
                    *out = Some(b.duplicate());
                }
            });
            expr.walk_children(|c| find(c, name, out));
        }
        let mut lctx = LoweringContext::for_value();
        let mut expr = lower_uniquified(code, &mut lctx);
        infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(lctx.take_instances()),
        )
        .expect("inference failed");
        let mut out = None;
        find(&expr, name, &mut out);
        out.unwrap_or_else(|| panic!("no binder named `{name}`"))
    }

    /// A mutable variable introduction binds at the **history**, though its initializer
    /// is a plain value.
    #[test]
    fn mut_var_introduction_binds_at_the_history() {
        let b = binder_of(
            indoc! {r#"
            a: Mut(Int) := 0
            a
        "#},
            "a",
        );
        assert!(
            b.ty.mut_value_type().is_some(),
            "mutable variable binder bound at {} — expected a history",
            b.ty
        );
        assert!(
            matches!(
                b.ty,
                Type::History {
                    history_kind: HistoryKind::Overwrite,
                    ..
                }
            ),
            "a `:=` introduction binds at an Overwrite history"
        );
    }

    /// A deref-copy binds at the **value type**, though its initializer is a
    /// history. Reading the initializer's type here made `y` an alias of the
    /// mutable variable in the type system.
    #[test]
    fn deref_copy_binds_at_the_value_type() {
        let b = binder_of(
            indoc! {r#"
                a: Mut(Int) := 0
                b: Int = a
                b
            "#},
            "b",
        );
        assert_eq!(b.ty, int(), "deref-copy binder bound at {}", b.ty);
    }

    /// A bare `_` declares nothing, so `b: _ = a` binds exactly where `b = a`
    /// does: at the mutable variable's *value*. Such an initializer reads through before
    /// any annotation is consulted, so `_` needs no special handling — and a `Let`
    /// cannot bind a mutable variable at all.
    #[test]
    fn a_let_never_binds_a_mut_var() {
        for code in [
            indoc! {r#"
                a: Mut(Int) := 0
                b = a
                b
            "#},
            indoc! {r#"
                a: Mut(Int) := 0
                b: _ = a
                b
            "#},
        ] {
            let b = binder_of(code, "b");
            assert_eq!(b.ty, int(), "`{code}` bound `b` at {}", b.ty);
        }
    }

    /// Inference consumes annotations: none survives it.
    #[test]
    fn annotations_do_not_survive_inference() {
        for (code, name) in [
            (
                indoc! {r#"
                    a: Mut(Int) := 0
                    b: Int = a
                    b
                "#},
                "b",
            ),
            (
                indoc! {r#"
                x: _ = 5
                x
            "#},
                "x",
            ),
            (
                indoc! {r#"
                y: Int = 5
                y
            "#},
                "y",
            ),
        ] {
            let b = binder_of(code, name);
            assert!(
                b.user_annotation.is_none(),
                "annotation survived inference on `{name}`: {:?}",
                b.user_annotation
            );
        }
    }

    /// Including annotations that ride a **type slot** rather than a child.
    ///
    /// `groupby` stamps the relation tying its key parameter to its key function
    /// onto a node inside the cast target's refinement predicate — a position no
    /// `walk_children` reaches. Clearing that walked only children left the
    /// annotation live exactly where a type walk was the only way to find it, and
    /// the post-inference wall, walking children too, called the tree clean.
    #[test]
    fn annotations_do_not_survive_inference_inside_a_refinement() {
        fn surviving(expr: &Expr, visited: &mut HashSet<PredicateId>, out: &mut Vec<String>) {
            if expr.user_annotation.is_some() {
                out.push(cambra::ccl::symbolic::symbolic(expr));
            }
            expr.walk_binders(|b| {
                if b.user_annotation.is_some() {
                    out.push(b.name.to_string());
                }
            });
            expr.walk_type_slots(|ty| {
                walk_refined_predicates(ty, visited, &mut |predicate, visited| {
                    surviving(predicate, visited, out);
                });
            });
            expr.walk_children(|child| surviving(child, visited, out));
        }

        let mut lctx = LoweringContext::for_value();
        let mut expr =
            lower_uniquified("[sum(g) for g in groupby([1, 1, 2], \\x -> x)]", &mut lctx);
        infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(lctx.take_instances()),
        )
        .expect("inference failed");

        let mut out = Vec::new();
        surviving(&expr, &mut HashSet::new(), &mut out);
        assert!(out.is_empty(), "annotations survived inference: {out:?}");
    }
}

/// A mismatch names the demand as `expected` and the value as `found`, in that
/// direction.
///
/// `constrain_subtype(lhs, rhs)` means `lhs <: rhs`, so the left side is the value
/// that flowed in and the right side is the demand it failed. The two were printed
/// the wrong way round — `x: Mut(Int) := "s"` reported *expected String, found Int*
/// — which the neutral field names `type_a`/`type_b` made easy to miss.
#[test]
fn a_mismatch_names_the_demand_as_expected() {
    let rendered = |code: &str| format!("{:?}", infer_program_err(code));

    // A mutable variable's seed: the bound/annotation is the demand, the seed is the value.
    let seed = rendered(indoc! {r#"
        x: Mut(Int) := "s"
        x
    "#});
    assert!(
        seed.contains("expected Int, found String"),
        "the annotation is the demand and the seed is the value, got: {seed}"
    );

    // An argument against a declared parameter, the same way round.
    let arg = rendered(indoc! {r#"
        def f(a: Int):
            a
        f("x")
    "#});
    assert!(
        arg.contains("expected Int, found String"),
        "the parameter is the demand and the argument is the value, got: {arg}"
    );
}

/// A mismatch that names *one* offending type prints only that type.
///
/// A missing field and an unaccepted variant tag are faults in a single type, not a
/// relation between two, so there is no demand to name. They previously borrowed the
/// second slot with a `Type::Hole`, which rendered as a bare `_` on whichever side
/// the formatter happened to put it.
///
/// A missing field now has its own `InferError::MissingField`, so it states the fault
/// in its own words; what is pinned here is the property both share — no invented
/// demand — rather than either one's wording.
#[test]
fn a_single_type_fault_prints_no_demand() {
    let missing = format!(
        "{:?}",
        infer_program_err(indoc! {r#"
        r = (a=1)
        r.b
    "#})
    );
    assert!(
        missing.contains(".b") && missing.contains("{a: {Int where _ == 1}}"),
        "expected a fault naming the absent field and the record, got: {missing}"
    );
    assert!(
        !missing.contains("expected _") && !missing.contains("found _"),
        "a single-type fault must not invent a demand, got: {missing}"
    );
}

/// A mutable variable mention in an operand position yields its **value type**, never the
/// place type — and it does so because the emitting rule derefs, not because subtyping
/// says a mutable variable is a subtype of its value.
///
/// `cnt + 1` is the case that pins the placement: `+` is `∀α. α → α → α`, so the
/// operand meets a *fresh inference variable*. While the deref lived in the subtyping
/// relation this worked only because that arm was ordered before the `Infer` arms — and
/// that same ordering is what made a borrowed argument indistinguishable from
/// a read, since it too meets a fresh variable.
#[test]
fn a_mut_var_read_yields_its_value_in_a_value_position() {
    assert_eq!(
        infer_program(indoc! {r#"
        x := 5
        x + 1

    "#}),
        int()
    );
    // The value still has to satisfy the operand's demand: what reaches the operator's
    // obligation is `String`, the *value* the read yielded, so the implementation table
    // rejects it at that operand position. A place type arriving here instead would offer no
    // base at all and the obligation would have nothing to reject.
    let errs = format!(
        "{:?}",
        infer_program_err(indoc! {r#"
        x := 5
        x + "s"

    "#})
    );
    assert!(
        errs.contains("Addable") && errs.contains("String"),
        "a read's value type is still checked against the operator, got: {errs}"
    );
}

/// A **tail** position denotes its continuation's value, so a program ending in a bare
/// read of its mutable variable denotes that mutable variable's value rather than the place.
///
/// The type a node reports and the type its rule derives have to agree, and a tail's
/// rule emits its continuation in a value position (`emit_expr_stmt` / `emit_mut_decl`).
/// A lift that copied the continuation's type verbatim would re-stamp the node with the
/// place type the read just looked through, and the wall that re-runs the rule would then be
/// asked to accept a value against a place type — which is not a subtyping fact.
#[test]
fn a_tail_read_denotes_the_mut_vars_value() {
    assert_eq!(
        infer_program(indoc! {r#"
        a := 0
        a := a + 5
        a
    "#}),
        int()
    );
    // Through an intervening statement too — that is the spine link the lift follows.
    assert_eq!(
        infer_program(indoc! {r#"
        a := 0
        a := a + 5
        b = 1
        a
    "#}),
        int()
    );
    // With no write at all the value is the seed's singleton, and the tail reports
    // *that* — still the value, not the place.
    assert_eq!(
        infer_program(indoc! {r#"
        a := 7
        a
    "#})
        .to_string(),
        "Int@7"
    );
}

/// A `Case` arm is a **value** position: rule 2 keeps `Mut` out of every composite and a
/// join is one, so a conditional over two mutable variables denotes the join of their *values*.
/// A place type surviving the join would be a `Mut` with no traceable writer — and it would
/// reach positions rule 2 exists to keep it out of, which is what the tuple here pins.
#[test]
fn a_conditional_over_two_mut_vars_denotes_their_values() {
    // `Int` in the first slot is the join of the two mutable variables' values (`1` ⊔ `2`); a
    // surviving place type would render `Mut(…)` there. The literal keeps its singleton.
    assert_eq!(
        infer_program(indoc! {r#"
            x := 1
            y := 2
            (x if True else y, 0)
        "#})
        .to_string(),
        "(Int, Int@0)"
    );
}

/// The two binder-annotation forms: exact `x: T` binds *at* `T`; bounded `x <: T`
/// infers and only bounds.
///
/// Design: `src/ccl/design/type-inference.md`, "Annotation kinds: exact and bounded".
mod annotation_kinds {
    use super::*;
    use cambra::ccl::symbolic::symbolic;

    /// Record **width** is the clearest case: an exact annotation is the type, so a
    /// field it does not mention is not reachable through the binder; a bounded one
    /// lets the value's own wider type through.
    #[test]
    fn exact_narrows_record_width_and_bounded_does_not() {
        assert!(
            !infer_program_err(indoc! {r#"
                x: {a: Int} = (a=1, b=2)
                x.b
            "#})
            .is_empty(),
            "an exact annotation is the binder's type, so `b` is not reachable"
        );
        assert_eq!(
            infer_program(indoc! {r#"
            x <: {a: Int} = (a=1, b=2)
            x.b
        "#}),
            int_lit(2)
        );
    }

    /// Same at a parameter, which is the asymmetry that motivated the split: the
    /// two positions now read an annotation the same way.
    #[test]
    fn the_two_binder_positions_agree() {
        assert!(
            !infer_program_err(indoc! {r#"
                def f(v: {a: Int}):
                    v.b
                f((a=1, b=2))
            "#})
            .is_empty(),
            "an exact parameter is the annotation, so `v.b` is not typeable"
        );
        assert_eq!(
            infer_program(indoc! {r#"
                def f(v <: {a: Int}):
                    v.b
                f((a=1, b=2))
            "#}),
            int_lit(2)
        );
    }

    /// A literal is typed by its own value, so the two forms differ on whether the
    /// annotation discards that: only the bounded form keeps the singleton.
    ///
    /// This is the difference that matters for proofs: the index-range obligation of a
    /// proven lookup `x[i]!` discharges only when the index's type says which index it is.
    #[test]
    fn only_bounded_keeps_a_literals_singleton() {
        assert_eq!(
            infer_program(indoc! {r#"
            i: Int = 0
            i
        "#}),
            int()
        );
        assert_eq!(
            infer_program(indoc! {r#"
            i <: Int = 0
            i
        "#}),
            int_lit(0)
        );
    }

    /// A variant's **tag set** is the same contrast one level up from record width:
    /// the exact form binds the binder at the annotation's arms, so a value carrying
    /// one of them is widened to all of them; the bounded form leaves the value's own
    /// single arm — and its payload singleton — in place.
    ///
    /// The consequence is what a `match` must handle. Under the exact form the binder
    /// carries `` `none ``, so a `match` on `` `some `` alone is non-exhaustive for it;
    /// under the bounded form there is no `` `none `` to handle. The end-to-end values
    /// are in `tests/it/compilation_pipeline/variants.rs`.
    #[test]
    fn exact_widens_a_variants_tags_and_bounded_does_not() {
        assert_eq!(
            infer_program(indoc! {r#"
                x: {`some{Int} | `none} = `some(1)
                x
            "#})
            .to_string(),
            "{`none | `some{Int}}"
        );
        assert_eq!(
            infer_program(indoc! {r#"
                x <: {`some{Int} | `none} = `some(1)
                x
            "#})
            .to_string(),
            "{`some{Int@1}}",
            "the bounded form keeps the value's own arm, payload singleton included"
        );
        assert!(
            !infer_program_err(indoc! {r#"
                x: {`some{Int} | `none} = `some(1)
                match x:
                    case `some(v):
                        v
            "#})
            .is_empty(),
            "an exact annotation puts `` `none `` on the binder, which no arm handles"
        );
        assert_eq!(
            infer_program(indoc! {r#"
                x <: {`some{Int} | `none} = `some(1)
                match x:
                    case `some(v):
                        v
            "#}),
            int_lit(1)
        );
    }

    /// An unspecified position declares nothing and is completed from the
    /// initializer, so `x: _ = e` is exactly `x = e` — including when the `_` is
    /// nested inside a compound annotation.
    #[test]
    fn an_unspecified_position_is_completed_from_the_initializer() {
        let unspecified = indoc! {r#"
            x: _ = 2
            x
        "#};
        let bare = indoc! {r#"
            x = 2
            x
        "#};
        assert_eq!(infer_program(unspecified), infer_program(bare));
        assert_eq!(infer_program(unspecified), int_lit(2));
        // `List(_)` completes its element type rather than leaving a variable that
        // nothing resolves.
        assert_eq!(
            infer_program(indoc! {r#"
            x: List(_) = box([1, 2, 3])
            sum(x)
        "#}),
            int()
        );
    }

    /// An exact parameter annotation is a **monomorphization boundary**: it binds
    /// the parameter at a concrete type, so no argument's type reaches the domain
    /// and every call site shares one specialization. A bounded (or absent) one
    /// leaves the domain a variable, and the argument's singleton splits the key —
    /// one clone per literal.
    #[test]
    fn exact_param_collapses_specializations() {
        fn clones(code: &str) -> usize {
            let mut lctx = LoweringContext::for_value();
            let mut expr = lower_uniquified(code, &mut lctx);
            infer(
                &mut expr,
                &mut TypeInferenceContext::with_instances(lctx.take_instances()),
            )
            .expect("inference failed");
            symbolic(&expr).matches("let __mono").count()
        }
        let body = indoc! {r#"

                v + 1

            a = f(1)
            b = f(2)
            a

        "#};
        assert_eq!(
            clones(&format!("def f(v <: Int):{body}")),
            2,
            "a bounded param's domain is a variable, so each argument's singleton \
             splits the specialization key"
        );
        assert_eq!(
            clones(&format!("def f(v: Int):{body}")),
            1,
            "an exact param's domain is concrete, so both call sites share one clone"
        );
        // …and the collapse survives a consumer that reaches the two uses through
        // *one* operator, each result flowing into a different operand slot of the
        // enclosing `+`. Nothing about the uses differs — same function, same
        // annotation, same literal — so a split here would be two clones of
        // identical code.
        assert_eq!(
            clones(indoc! {r#"
                def f(v: Int):
                    v + 1
                f(1) + f(1)
            "#}),
            1,
            "which operand slot a use lands in is not information about the use"
        );
        // The bounded form still splits under the same consumer: there the argument
        // reaches the *domain*, which is a real difference between the clones.
        assert_eq!(
            clones(indoc! {r#"
                def f(v <: Int):
                    v + 1
                f(1) + f(2)
            "#}),
            2,
            "a bounded param still splits per argument, operator consumer or not"
        );
    }

    /// The one annotated spelling a `:=` binder accepts is exact and is a `Mut(…)`,
    /// and it means at a mutable variable what it means at any other binder: the
    /// annotation *is* the type, so it discards what the value knew beyond it.
    ///
    /// `a: Mut(Int) := 5` therefore binds the value at `Int`, while the unannotated
    /// `a := 5` keeps the seed's singleton. The rejected spellings are covered by
    /// `mut_decl_annotation_is_exact_and_is_a_mut` (they fail at lowering).
    #[test]
    fn an_exact_mut_annotation_discards_the_seeds_singleton() {
        // Compared by mutable variable *value* type. Each program ends in a bare read, and a
        // tail denotes the mutable variable's *value*, so the program type is that value type
        // directly — which also keeps the per-run domain variable, whose id differs
        // every time, out of the comparison.
        let mut_value = |code: &str| {
            let ty = infer_program(code);
            assert!(
                ty.mut_value_type().is_none(),
                "a tail read denotes the mutable variable's value, got the place type {ty}"
            );
            ty
        };
        // No writes, so the unannotated value type is the seed's singleton.
        assert_ne!(
            mut_value(indoc! {r#"
            a := 5
            a
        "#}),
            int()
        );
        assert_eq!(
            mut_value(indoc! {r#"
            a: Mut(Int) := 5
            a
        "#}),
            int()
        );
        // With a write, the value type is the join over seed and writes, so the
        // unannotated form lands on `Int` too — the annotation is not what widens it.
        assert_eq!(
            mut_value(indoc! {r#"
            a := 0
            a += 1
            a
        "#}),
            int()
        );
        // It is still a *declaration*, so the deref-copy below it is a read.
        assert_eq!(
            infer_program(indoc! {r#"
            a: Mut(Int) := 0
            b: Int = a
            b
        "#}),
            int()
        );
    }

    /// The exact annotation is a real obligation on the mutable variable, discharged
    /// against both contributions to its value type: the seed and every write.
    #[test]
    fn a_mut_vars_annotation_constrains_seed_and_writes() {
        let rejects = |code: &str, needle: &str| {
            let errs = infer_program_err(code);
            let rendered = format!("{errs:?}");
            assert!(
                rendered.contains(needle),
                "expected an error mentioning {needle:?}, got: {rendered}"
            );
        };
        rejects(
            indoc! {r#"
            a: Mut(Int) := "s"
            a
        "#},
            "initializer of mutable `a`",
        );
        rejects(
            indoc! {r#"
                a: Mut(Int) := 0
                for i in [1, 2]:
                    a := "s"
                a
            "#},
            "write to mutable variable `a`",
        );
    }
}

/// Joining a compute function with a collection has no answer, and the two can reach
/// one position without ever meeting at an edge.
///
/// `f` is a bare lambda, so `Compute`; `xs` is a list literal, so `Data`. Both
/// are `0..2 ⇒/⤇ Int` — the domains agree, so nothing rejects them before the
/// kinds are compared, and they arrive as two *lower* bounds on one variable.
/// Subtyping closure relates a lower to an upper, never a lower to a lower, so
/// neither arm is ever the left of an edge whose right is the other: the
/// constraint-time `ConstrainError::KindMismatch` cannot see this. The merge
/// does, and reports `CoalesceError::KindConflict`.
///
/// See `src/ccl/design/type-inference.md`, "Materialization".
#[test]
fn joining_a_compute_function_with_a_collection_is_a_kind_conflict() {
    let errs = infer_program_err(indoc! {r#"
        xs = [1, 2]
        f = \x -> xs(x)
        f if True else xs
    "#});
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::Unsupported(msg)
                if msg.contains("compute function") && msg.contains("data collection")
        )),
        "expected a kind conflict, got {errs:?}"
    );
}

/// Two products with no shared field are incompatible bounds: a positive join
/// intersects field sets, and the empty result is not `Unit` — unit is a base
/// type that a product reaches only through an operation that says so
/// (`docs/chl-spec.md`, "6.6 The empty product is unit"). Answering `Unit` here
/// dropped every field with nothing in the program marking the loss.
#[test]
fn products_sharing_no_field_are_incompatible_bounds() {
    let errs = infer_program_err(indoc! {r#"
        c = True
        (a=1) if c else (b=2)
    "#});
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::IncompatibleBounds { polarity: true, conflicting, .. }
                if conflicting.contains("sharing no field")
        )),
        "expected an incompatible-bounds rejection; got {errs:?}"
    );
}

/// The companion: a *non-empty* intersection still joins fieldwise, so the
/// rejection above is about the empty case and not about products at a join.
#[test]
fn products_sharing_a_field_join_on_it() {
    let t = infer_program(indoc! {r#"
        c = True
        (a=1, b=2) if c else (a=3, d=4)
    "#});
    let rendered = format!("{t}");
    assert!(
        rendered.contains("a:") && !rendered.contains("b:") && !rendered.contains("d:"),
        "the join keeps the shared field and drops the rest; got {rendered}"
    );
}

// ---------------------------------------------------------------------------
// User-written refinements: a refinement's reference to an enclosing binder
// ---------------------------------------------------------------------------

/// A user-written refinement that references an enclosing binder reaches the solver
/// with that reference intact, and the binder it names is one the tree holds.
/// These are the surface-syntax counterparts of the hand-built acceptance tests
/// in `compact.rs` and `spec_key.rs`: `{T where p}` puts a refinement on a variable
/// whose telescope has to carry the binder `p` names, the same traveler class
/// group-by's lowering produces.
///
/// The observable is the diagnostic. Every case here is rejected at the
/// subsumption step — the argument's own refinement set neither carries the
/// demanded predicate nor entails it, `n` included, since the scope pins `n`
/// above the argument — and what the assertion reads is the refinement the solver
/// arrived at.
#[rstest]
// A `let` binder is a telescope entry, and a refinement may reference one while it
// is in scope. `n` is `9`, so `7 > n` is what the solver refutes; the diagnostic
// still names the binder.
#[case::let_bound(
    indoc! {r#"
        n = 9
        def f(x: {Int where _ > n}):
            x

        f(7)
    "#},
    "{Int where _ > n}"
)]
// A predicate that projects out of the refined element keeps the projection. The
// argument pins `y` to `0`, which is what the projected demand refutes.
#[case::projection(
    indoc! {r#"
        def f(r: { {x: Int, y: Int} where _.y != 0}):
            r.x

        f((x=1, y=0))
    "#},
    "{{x: Int, y: Int} where _.y != 0}"
)]
// An output annotation referencing a parameter is rewritten to the tuple
// projection when uncurrying tuples the parameter list, and the tuple's binder
// carries the parameters' spellings, so the diagnostic names the parameter.
#[case::uncurried_output(
    indoc! {r#"
        def f(a: Int, b: Int) => {Int where _ >= a}:
            a + b

        f(1, 2)
    "#},
    "{Int where _ >= a}"
)]
fn a_user_written_refinement_keeps_its_binder_reference(
    #[case] code: &str,
    #[case] refinement: &str,
) {
    let errs = infer_program_err(code);
    assert!(
        errs.iter()
            .map(|e| format!("{e:?}"))
            .any(|msg| msg.contains(refinement)),
        "expected a diagnostic naming the refinement `{refinement}`, got {errs:?}"
    );
}

/// A refinement referencing no binder types through as itself, at both
/// polarities of the parameter it annotates. This is the control for the cases
/// above: the refinement travels the same route and closes trivially, so a failure
/// here is about refinements rather than about scope.
#[test]
fn a_refinement_referencing_no_binder_types_through() {
    let ty = infer_program(indoc! {r#"
        def f(c: {Int where _ >= 0}):
            c

        f
    "#});
    assert_eq!(
        format!("{ty}"),
        "({Int | __elem >= 0} ⇒ {Int | __elem >= 0})",
        "a closed refinement rides both the domain and the codomain unchanged"
    );
}

/// Two α-variant dependent refinements share a position. Both definitions are
/// identical character for character, so their refinements differ only in binder
/// identity — the enclosing function's reference lands as an index, and the term
/// lambda the filter introduces carries a per-lowering uid — and a join at one
/// position sees one refinement.
///
/// Before refinement identity became α-invariant this was a `Data` domain
/// conflict: `union_domains` kept the two refinements as two alternatives, and a
/// collection's domain admits no join across them.
#[test]
fn two_alpha_variant_dependent_refinements_share_a_position() {
    let ty = infer_program(indoc! {r#"
        def f(k):
            [y for y in [1, 2, 3] if y == k]

        def g(m):
            [y for y in [1, 2, 3] if y == m]

        [f, g]
    "#});
    // `0..2 ⤇ ((k: Int) ⇒ ({0..3 | …} ⤇ Int))` — the two arms met at the
    // list's element position and produced one refinement, not two stacked layers.
    let Type::Fun { codomain, .. } = &ty else {
        panic!("expected the list's collection type, got {ty}");
    };
    let Type::Fun {
        codomain: inner, ..
    } = &**codomain
    else {
        panic!("expected the dependent function as the element, got {ty}");
    };
    let Type::Fun { domain, .. } = &**inner else {
        panic!("expected the filtered collection, got {ty}");
    };
    let Type::Refinement(base, _) = &**domain else {
        panic!("the filter both arms establish must survive the join, got {ty}");
    };
    assert!(
        !matches!(&**base, Type::Refinement(..)),
        "the two α-variant refinements must dedup to one layer, got {ty}"
    );
}

/// The join above does not depend on which arm arrives first. Only the `Fun`
/// binder slot follows arrival — it is display metadata, and the refinement itself is
/// index-spelled — so the two orders agree modulo `without_pi_names`.
#[test]
fn the_alpha_variant_join_is_arrival_order_independent() {
    let program = |arms: &str| {
        indoc::formatdoc!(
            r#"
                def f(k):
                    [y for y in [1, 2, 3] if y == k]

                def g(m):
                    [y for y in [1, 2, 3] if y == m]

                {arms}
                "#
        )
    };
    assert_eq!(
        infer_program(&program("[f, g]")).without_pi_names(),
        infer_program(&program("[g, f]")).without_pi_names(),
    );
}

/// A `let` whose binder reaches the enclosing function's result refinement is
/// eliminated as that refinement leaves the binder's scope, by substituting the
/// `let`'s definition into the predicate. `m` defined as `n ^+ 1` makes the
/// refinement `{Int | __elem == n ^+ 1 + 1}`, whose only free name is the
/// parameter, which the function type binds.
///
/// Asserted as the whole type rather than as a probe over the rendering: the
/// design doc states what the type is (`src/ccl/design/type-inference.md`,
/// "`let` binders and scope exit"), and a `Display` change then reads as a diff
/// rather than as a check that silently stopped constraining anything.
///
/// TODO(refinement-let-scope): two concerns the elimination raises are open.
/// Nested `let`s compose, so the predicate grows multiplicatively and wants a
/// size bound. And a binder that cannot be eliminated should widen the type to
/// the unrefined base rather than leave the name dangling — a `:=` definiens is
/// the live case, held back from the discharge by `InferCtx::close_let_type` and
/// reported by `check_scope_valid` (`tests/it/compilation_pipeline/transactions.rs`,
/// `TODO(refined-txn-body)`).
///
/// Tuple-parameter substitution has a separate constraint: lambda elimination
/// would lift inner parameter bindings into unsupported morphism shapes. See
/// `src/ccl/design/ir.md`, "Source locations on substituted parameter projections".
#[test]
fn let_binder_does_not_escape_into_result_refinement() {
    let ty = infer_program(indoc! {r#"
        def g(n: Int):
            m = n ^+ 1
            m ^+ 1

        g
    "#});
    assert_eq!(ty.to_string(), "((n: Int) ⇒ {Int | __elem == n ^+ 1 + 1})");
}

/// The contrast: a result refinement over the **parameter** needs no
/// elimination, because the function type binds the name it closes over.
#[test]
fn a_result_refinement_over_the_parameter_is_well_scoped() {
    let ty = infer_program(indoc! {r#"
        def h(n: Int):
            n ^+ 1

        h
    "#});
    let rendered = ty.to_string();
    assert!(
        rendered.contains("__elem == n + 1"),
        "the parameter's refinement rides the function type; got {rendered}"
    );
}

/// An arm whose domain is **inferred rather than written** joins like any other, because a
/// sum's candidates cross a level boundary as an *invariant* position.
///
/// A comprehension arm is the case: its domain is a variable, and a domain's content arrives
/// as an **upper** bound (the iteration key must lie in the source's domain). `extrude`'s
/// polar one-way proxy inherits only one side, so extruding a candidate at `!pol` handed it a
/// proxy carrying lower bounds — of which a domain variable has none — and the candidate
/// materialized unresolved as `Σ (σ : [?93, 0..3]). (σ ⤇ Int)`. Candidates are matched by value, so
/// they extrude through two-way proxies (`extrude_invariant`), exactly as a `History` payload
/// does.
///
/// A refinement is *not* what matters here, which is why the unfiltered comprehension arms
/// come first: their candidates are bare variables with no refinement at all.
#[test]
fn an_arm_whose_domain_is_inferred_joins_like_a_written_one() {
    for arms in [
        // Written domains.
        "box([1, 2]) if True else box([1, 2, 3])",
        // One inferred domain: a comprehension arm, no refinement.
        "box([q + 1 for q in [1, 2]]) if True else box([1, 2, 3])",
        // Both inferred.
        "box([q + 1 for q in [1, 2]]) if True else box([q + 1 for q in [1, 2, 3]])",
    ] {
        for shape in [
            indoc::formatdoc!(
                r#"

                    x = {arms}
                    [y + 1 for y in x]"#
            ),
            indoc::formatdoc!(
                r#"

                    def f(c):
                        [y + 1 for y in c]
                    f({arms})"#
            ),
        ] {
            assert_eq!(
                projected_candidates(&infer_program(&shape)),
                ranges(&[2, 3]),
                "an inferred arm domain must resolve, not survive as a variable: {shape}"
            );
        }
    }
    // A *filtered* arm is the same rule with a refinement riding the variable, and the
    // restriction stays on its own candidate.
    let filtered = indoc::indoc! {r#"

        x = box([q for q in [1, 2, 3] if q > 1]) if True else box([1, 2])
        [y + 1 for y in x]"#};
    let ty = infer_program(filtered);
    let candidates = projected_candidates(&ty);
    assert_eq!(candidates.len(), 2, "expected both arms, got {ty}");
    assert!(
        candidates
            .iter()
            .any(|d| matches!(d, Type::Refinement(b, _) if **b == Type::UIntRange(3))),
        "the filtered arm keeps its restriction over its own domain, got {ty}"
    );
    assert!(
        candidates.contains(&Type::UIntRange(2)),
        "the unfiltered arm stays bare, got {ty}"
    );
    // Nested conditionals over inferred domains flatten the same way.
    assert_eq!(
        projected_candidates(&infer_program(indoc::indoc! {r#"
                d = 4 > 3
                x = box([q + 1 for q in [1, 2]]) if True else (box([1, 2, 3]) if d else box([1, 2, 3, 4]))
                [y + 1 for y in x]"#})),
        ranges(&[2, 3, 4])
    );
}

/// A **UDF-call** arm — the shape where the arm's own type arrives as the `applied` variable
/// dependent application mints, rather than as a data function.
///
/// This one is not closed by the join at all: the join declines a bare variable, because
/// reading a variable's denotation would mean joining *its* lower bounds transitively and
/// skipping it would risk dropping a candidate it later resolves to. It works because the
/// **solver** propagates it — the arm's collection reaches the join variable transitively as
/// an ordinary lower bound, which is what bound closure is for. The only thing that had to be
/// fixed was a *reading*: a use of a lambda parameter was being coalesced standalone, in a
/// position that has lost the contravariant-domain context its candidates are alternatives in.
#[test]
fn a_udf_call_arm_joins_through_the_bound_graph() {
    let program = indoc::indoc! {r#"
        def g(n):
            [1,2]
        def h(n):
            [1,2,3]
        x = box(g(0)) if True else box(h(0))
        [y + 1 for y in x]"#};
    assert_eq!(
        projected_candidates(&infer_program(program)),
        ranges(&[2, 3]),
        "a call-shaped arm reaches the join transitively, like any other lower bound"
    );
}

/// A use of a **lambda parameter** takes its type from the parameter slot when resolving the
/// shared variable standalone has no answer.
///
/// A binder's type is fixed by the contravariant domain of the function it binds — the reason
/// `refresh_lambda_param_slot` derives `param.ty` from the coalesced domain instead of
/// resolving the slot. A *use* of that binder carries the same variable, and reading it bare
/// loses the same context; for a data-function domain the loss is not mere imprecision, since
/// the candidate domains of a conditional collection are alternatives only when read *as a
/// domain* and collide as an untagged sum when read bare.
///
/// The read still happens, because a parent's structural recovery of a contravariant domain
/// reads it — a record-typed parameter's uses are how a projection's domain is recovered at
/// all. Which is why this is pinned together with a projection over a parameter.
#[test]
fn a_lambda_param_use_falls_back_to_the_param_slot() {
    // The collection case: without the fallback this is `Conflicting Types: 0..2 | 0..3`
    // at the `__iter_record` use inside the comprehension.
    assert_eq!(
        projected_candidates(&infer_program(indoc::indoc! {r#"

                def f(c):
                    [y + 1 for y in c]
                f(box([1,2]) if True else box([1,2,3]))"#})),
        ranges(&[2, 3])
    );
    // And the standalone read stays load-bearing: a projection's domain is recovered from a
    // record-typed parameter's uses, so those reads must still resolve.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(r):
                    r.age + 1
                f((age=3, name=7))"#}),
        int()
    );
}

/// How a conditional collection reaches each shape of consumer, mapped so a regression
/// cannot quietly narrow one of them back to a single candidate.
///
/// The condition is deliberately **non-constant**, and not because `if True` is broken —
/// it type-checks and evaluates correctly. It is that a literal condition tests less: the
/// gate `lambda_elim` synthesizes for the first arm is then the bare literal `true`, so
/// that arm's driver domain is left unrefined and the partition has one refined leg
/// instead of two. A non-constant condition exercises the shape every real conditional
/// has.
#[test]
fn a_conditional_collection_survives_every_shape_of_consumer() {
    let c = indoc::indoc! {r#"

        c = 3 > 2
        x = box([1, 2]) if c else box([1, 2, 3])
        "#};
    // One spelling, whichever way the sum was reached. `box` boxes a data function's
    // *domain*, so the join of two boxed arms lists domains, and a consumer that rebuilds
    // the sum from what it named lists the same ones.
    let sum = "Σ (σ : [0..2, 0..3]). (σ ⤇ Int)";
    // Collapsing consumers discard the domain, so they never present one to be joined.
    assert_eq!(infer_program(&format!("{c}sum(x)")), int());
    assert_eq!(infer_program(&format!("{c}max(x)")), int());
    assert_eq!(infer_program(&format!("{c}min(x)")), int());
    // The binding alone is what the `box`es built.
    assert_eq!(infer_program(&format!("{c}x")).to_string(), sum);
    // A domain-preserving consumer is keyed by the witness the sum's value carries.
    assert_eq!(
        projected_candidates(&infer_program(&format!("{c}[y + 1 for y in x]"))),
        ranges(&[2, 3])
    );
    // Equal-length arms need no `box` at all: their join is an ordinary data function,
    // so nothing is lost and there is no sum to introduce. This is the control for every
    // case above — `box` is required exactly where the domains differ.
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                c = 3 > 2
                x = [1, 2] if c else [3, 4]
                [y + 1 for y in x]"#})
        .to_string(),
        "(0..2 ⤇ Int)"
    );
    // Nothing about the join is arity-two.
    assert_eq!(
        projected_candidates(&infer_program(indoc::indoc! {r#"
                c = 3 > 2
                d = 4 > 3
                x = box([1, 2]) if c else (box([1, 2, 3]) if d else box([1, 2, 3, 4]))
                [y + 1 for y in x]"#})),
        ranges(&[2, 3, 4])
    );
    // A filtered comprehension is domain-preserving too, and its restriction rides the
    // **witness**: the filter is a fact about the domain the witness names, whichever
    // candidate that turns out to be. The candidates stay bare.
    //
    // Not on the candidates. An arm's *own* filter
    // (`box([x for x in xs if q]) if c else …`) refines a candidate as well, and that one
    // was already compiled inside the arm — so in that position the two are the same
    // shape, and no consumer can tell a filter it still owes an operator from one already
    // discharged. A single candidate can carry both at once, so comparing candidates
    // cannot recover the distinction either. On the witness it is structural.
    let filtered = infer_program(&format!("{c}[y for y in x if y > 1]"));
    assert_eq!(
        projected_candidates(&filtered),
        ranges(&[2, 3]),
        "the candidates carry no restriction, got {filtered}"
    );
    let Some(domain) = filtered.domain() else {
        panic!("a filtered collection has a domain, got {filtered}");
    };
    assert!(
        matches!(&domain, Type::Refinement(b, _) if matches!(**b, Type::WitnessProjection(_))),
        "the restriction rides the witness, got {filtered}"
    );
    // And a collapsing consumer wrapping a domain-preserving one collapses the sum.
    assert_eq!(infer_program(&format!("{c}sum([y + 1 for y in x])")), int());
}

/// Nothing is enumerable where the conditional is *written*: `f`'s arms are bare
/// parameters, so no candidate set exists at the definition. The Σ still forms, at the
/// call, which is why the sum cannot be built at `emit_case` — the candidates are a
/// property of the argument, not of the conditional.
#[test]
fn a_conditional_over_parameters_forms_its_sum_at_the_call_not_the_definition() {
    let f = indoc::indoc! {r#"

        def f(a, b, d):
            b if a else d
        "#};
    // Scalar arms: an ordinary join, no collection involved.
    assert_eq!(infer_program(&format!("{f}f(True, 1, 2)")), int());
    // Collection arms: the candidates come from the *arguments*.
    assert_eq!(
        infer_program(&format!("{f}f(True, box([1,2]), box([1,2,3]))")).to_string(),
        "Σ (σ : [0..2, 0..3]). (σ ⤇ Int)"
    );
    // And a domain-preserving consumer is keyed by its witness, exactly as over a
    // directly-bound one.
    assert_eq!(
        projected_candidates(&infer_program(&indoc::formatdoc!(
            r#"

                {f}x = f(True, box([1,2]), box([1,2,3]))
                [y + 1 for y in x]"#
        ))),
        ranges(&[2, 3])
    );
}

/// **Each specialization gets its own witness.** A generic definition that returns a
/// conditional collection is monomorphized per use, and each specialization is an
/// independent copy — so a Σ written in the definition must not have its binder shared by
/// every copy.
///
/// The freshening monomorphization already ran renames *inference variables by level*, and
/// a witness binder is neither a variable the solver solves for nor levelled, so it was not
/// reached: every specialization named the definition's witness, and whichever one resolved
/// narrowest decided what that shared binder ranged over. Both resulting types were
/// individually well-formed and `Display` writes every witness `𝜎`, so — exactly as with
/// the sibling identity properties below — only an assertion on binder identity can see it.
#[test]
fn each_specialization_of_a_generic_conditional_gets_its_own_witness() {
    // One inference, so the two binders are comparable. Distinct domains per call site,
    // deliberately: equal ones would type correctly even under sharing.
    // The sum must be written *in the definition* — that is the only shape with a
    // definition-side binder for the copies to share. (`f(a, b, d) = b if a else d` forms
    // its sum at the call instead, so it has none.) Element types differ per call so the
    // two uses really are two specializations rather than one memoized copy.
    let ty = infer_program(indoc::indoc! {r#"

            def f(a, b):
                box([b for z in [1, 2]]) if a else box([b for z in [1, 2, 3]])
            c = 3 > 2
            x = f(c, 1)
            y = f(c, True)
            (x, y)"#});
    let Type::Tuple(parts) = &ty else {
        panic!("expected a pair of the two specializations' results, got {ty}")
    };
    let [first, second] = &parts[..] else {
        panic!("expected each component to be a sum over its own call's arms, got {ty}")
    };
    let (Some([fw]), Some([sw])) = (first.sum(), second.sum()) else {
        panic!("expected each component to be a sum over its own call's arms, got {ty}")
    };
    assert_ne!(
        fw.id(),
        sw.id(),
        "each specialization binds its own witness: {ty}"
    );
}

/// **Two witnesses live at once.** A comprehension over two conditional collections is keyed
/// by both witnesses, `(σ₁(a), σ₁(b))`, so the result's index domain mentions each. This is
/// the case identity exists for: with one anonymous witness the two would merge into a single
/// position and be silently conflated.
///
/// Distinct domains on the two sources, deliberately — equal ones would type correctly
/// even under conflation, so they would not test it.
#[test]
fn two_conditional_sources_keep_their_witnesses_apart() {
    let ty = infer_program(indoc::indoc! {r#"

            c = 3 > 2
            d = 4 > 3
            a = box([1, 2]) if c else box([1, 2, 3])
            b = box([10, 20, 30, 40]) if d else box([10, 20, 30, 40, 50])
            [x + y for x in a for y in b]"#});
    // Asserted structurally, not on the rendering: the index tuple's two components are
    // the two sources' witnesses, each ranging over its own source's domains.
    assert_eq!(
        projected_kinds(&ty)
            .iter()
            .map(|k| candidates_of(k).expect("an enumerated witness"))
            .collect::<Vec<_>>(),
        [ranges(&[2, 3]), ranges(&[4, 5])],
        "the index is the pair of the two sources' witnesses: {ty}"
    );
    assert_eq!(ty.codomain(), Some(int()), "element type: {ty}");
}

/// **A comprehension is keyed by its source's witness.** A comprehension over a sum is a plain
/// collection over the witness the sum's value carries, `σ₁(x)` (`docs/chl-spec.md`, "7.4
/// `box`"), so the source and the comprehension range over one set of domains: the projected
/// binder is the source's.
#[test]
fn a_comprehension_is_keyed_by_its_sources_witness() {
    let ty = infer_program(indoc::indoc! {r#"

            c = 3 > 2
            x = box([1, 2]) if c else box([1, 2, 3])
            (x, [y + 1 for y in x])"#});
    let Type::Tuple(parts) = &ty else {
        panic!("expected (source, comprehension), got {ty}")
    };
    let [src, comp] = &parts[..] else {
        panic!("expected (source, comprehension), got {ty}")
    };
    let Some([sw]) = src.sum() else {
        panic!("the source is a sum, got {ty}")
    };
    assert_eq!(
        projected_kinds(comp),
        [sw.type_kind()],
        "the comprehension ranges over its source's candidate domains: {ty}"
    );
}

/// **One collection consumed twice is one collection.** Both comprehensions are keyed by
/// the one witness the conditional's value carries, `σ₁(x)`, so they carry one collection
/// type: the sharing half of witness identity, where
/// `two_conditional_sources_keep_their_witnesses_apart` covers the separating half.
#[test]
fn one_collection_consumed_twice_is_one_collection() {
    let ty = infer_program(indoc::indoc! {r#"

            c = 3 > 2
            x = box([1, 2]) if c else box([1, 2, 3])
            ([y for y in x], [z for z in x])"#});
    let Type::Tuple(parts) = &ty else {
        panic!("expected a pair of collections, got {ty}")
    };
    let [a, b] = &parts[..] else {
        panic!("both components are conditional collections, got {ty}")
    };
    assert_eq!(
        a, b,
        "two consumers of one collection carry one collection type: {ty}"
    );
    assert_eq!(
        projected_candidates(a),
        ranges(&[2, 3]),
        "and range over its domains: {ty}"
    );
}

/// **Two independent conditionals are two witnesses**, even at identical domains — the
/// case that would pass under conflation, so it is the one worth asserting. `box`'s scheme
/// is a single `Σ (𝜎 : [α]). 𝜎`, and instantiating it has to α-convert or every `box` in a
/// program names the binder the scheme was written with.
#[test]
fn independent_conditionals_at_equal_domains_stay_apart() {
    let ty = infer_program(indoc::indoc! {r#"

            c = 3 > 2
            d = 4 > 3
            a = box([1, 2]) if c else box([1, 2, 3])
            b = box([4, 5]) if d else box([4, 5, 6])
            (a, b)"#});
    let Type::Tuple(parts) = &ty else {
        panic!("expected a pair, got {ty}")
    };
    let [a, b] = &parts[..] else {
        panic!("both components are conditional collections, got {ty}")
    };
    let (Some([aw]), Some([bw])) = (a.sum(), b.sum()) else {
        panic!("both components are conditional collections, got {ty}")
    };
    assert_eq!(
        aw.type_kind(),
        bw.type_kind(),
        "equal candidate domains, deliberately: {ty}"
    );
    assert_ne!(
        aw.id(),
        bw.id(),
        "independent conditionals are independent choices: {ty}"
    );
}

/// Heterogeneous *element* types stay a hard rejection, at both the binding and a
/// consumer. A conditional collection joins its arms' **domains**; the shared codomain is
/// an ordinary join, and two distinct atoms there are the untagged-sum collision that the
/// solver refuses (see `coalesce`).
#[test]
fn conditional_collection_arms_must_share_an_element_type() {
    let c = indoc::indoc! {r#"

        c = 3 > 2
        x = [1, 2] if c else ["a", "b", "c"]
        "#};
    for tail in ["x", "sum(x)", "[y for y in x]"] {
        assert!(
            !infer_program_err(&format!("{c}{tail}")).is_empty(),
            "expected a rejection for heterogeneous elements: {tail}"
        );
    }
}

/// A conditional collection flowing into a `List`-annotated **parameter**. Two shapes
/// meet in the domain lattice: the annotation contributes `UIntRanges`, and the argument
/// contributes the arms' domains.
///
/// A parameter is the route where those domains land as *atoms on one position* rather
/// than as separate candidates — an un-generalized inference variable that both arms
/// deposit bounds on. Both domains here are dense prefix ranges, so kind containment holds
/// and the meet keeps the narrower side, the named candidates.
#[test]
fn conditional_collection_into_a_list_annotated_param() {
    let c = "box([1, 2]) if True else box([1, 2, 3])";
    assert_eq!(
        infer_program(&indoc::formatdoc!(
            r#"

                def f(c: List(Int)):
                    sum(c)
                f({c})"#
        )),
        int()
    );
    // A filtered arm, which is not a `List`, is refused in `sums.rs`
    // (`a_filtered_candidate_reaching_a_list_position_is_refused`).
}

/// A refinement belongs to **one candidate**, not to the sum: put the same refinement
/// shape on different arms and the two programs get genuinely different types.
///
/// This is the property a data-function join has to preserve, and the reason it is not
/// free. A `CompactType`'s `atoms` and `refinements` are independent slots, so merging two
/// candidates' *contents* collapses both programs to one bag — atoms `{0..2, 0..3}`
/// with the predicate floating loose — and neither `Σ (𝐷 : [{0..3 | 𝑝}, {0..2 | 𝑝}]). 𝐷` nor
/// `Σ (𝐷 : [0..3, 0..2]). 𝐷` is the answer. So the join must union candidates rather than merge
/// them; see `src/ccl/design/type-inference.md`, "Where the candidates come from".
#[test]
fn a_refinement_belongs_to_one_candidate_not_the_sum() {
    let refined_wider =
        infer_program("box([x for x in [1,2,3] if x > 1]) if True else box([1, 2])");
    let refined_narrower =
        infer_program("box([1, 2, 3]) if True else box([x for x in [1,2] if x > 1])");
    // Same two domains, same predicate shape — different types, because the refinement
    // rides one candidate rather than the sum.
    assert_ne!(refined_wider, refined_narrower);
    for (ty, refined, bare) in [
        (&refined_wider, Type::UIntRange(3), Type::UIntRange(2)),
        (&refined_narrower, Type::UIntRange(2), Type::UIntRange(3)),
    ] {
        let Some([w]) = ty.sum() else {
            panic!("expected a conditional collection, got {ty}");
        };
        let kind = w.type_kind();
        let candidates = candidates_of(&kind).expect("an enumerated kind lists its domains");
        assert_eq!(candidates.len(), 2, "expected both arms, got {ty}");
        assert!(
            candidates
                .iter()
                .any(|d| matches!(d, Type::Refinement(base, _) if **base == refined)),
            "the filtered arm's domain must carry the refinement, got {ty}"
        );
        assert!(
            candidates.contains(&bare),
            "the unfiltered arm's domain must stay bare, got {ty}"
        );
    }
}
/// A kinding constraint (`α :: 𝐾`) recorded on a **generalized** definition's
/// variable has to be reproduced in every instantiation. Here the annotation
/// `List(Int)` constrains a domain that is still a variable when `make` is
/// generalized, so each use site is what decides whether the constraint holds: a
/// range source realizes the length witness, a data source does not.
///
/// The regression this guards is silent *acceptance*. If instantiation dropped the
/// constraint, it would survive only on the scheme's own variable — which nothing
/// resolves — and every call site would type-check regardless of its source. See
/// `src/ccl/design/type-inference.md`, "Membership is decided at materialization".
#[test]
fn test_kinding_constraint_survives_instantiation() {
    let def = indoc::indoc! {r#"

        def make(s):
            r: List(Int) = box([y + 1 for y in s])
            r
        "#};
    assert_eq!(
        infer_program(&format!("{def}make([1,2,3])")).to_string(),
        // The exact annotation is what `r` is bound at, so the use site's answer is
        // `List(Int)` itself; what the use site decides is whether its source may enter
        // that kind at all.
        "Σ (σ : UIntRanges). (σ ⤇ Int)",
        "a range source realizes the length witness at this use site"
    );
    let errs = infer_program_with_sources_err(&format!("{def}make(mysrc())"), &[("mysrc", int())]);
    assert!(
        errs.iter().any(|e| matches!(
            e,
            InferError::TypeMismatch { ctx, .. } if ctx == "collection annotation"
        )),
        "a data source does not, and the constraint must reach this use site to say so; \
         got {errs:?}"
    );
}

// ---------------------------------------------------------------------------
// `box` — the way into a sum
// ---------------------------------------------------------------------------

/// `box(x)` is the singleton sum over `x`'s own type. The candidate position is
/// invariant, so the argument's type is pinned exactly rather than widened on the way in.
#[test]
fn box_builds_the_singleton_sum_over_its_argument() {
    assert_eq!(
        infer_program("box([1, 2, 3])").to_string(),
        "Σ (σ : [0..3]). (σ ⤇ Int)"
    );
}

/// The point of `box`: two of them at a join union their candidates, so both
/// domains survive where the unboxed conditional has no upper bound at all.
#[test]
fn two_boxes_at_a_join_keep_both_candidates() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                c: Bool = True
                box([1, 2]) if c else box([1, 2, 3])"#})
        .to_string(),
        "Σ (σ : [0..2, 0..3]). (σ ⤇ Int)"
    );
}

/// **`box` boxes a collection's domain**, so there is nothing to box about a scalar: its
/// argument type is `𝑑 ⤇ 𝑣`, and an `Int` standing there is rejected as the ordinary
/// application mismatch it is.
///
/// A sum over two scalars would buy nothing either. Its candidates share no element type,
/// so no consumer could read one out — and the arms of `1 if c else "x"` already join
/// without a `box` at all.
#[test]
fn box_rejects_a_scalar() {
    let errs = infer_program_err(indoc::indoc! {r#"

            c: Bool = True
            box(1) if c else box("x")"#});
    assert!(
        errs.iter()
            .any(|e| matches!(e, InferError::ExpectedFunction { .. })),
        "expected an application mismatch, got {errs:?}"
    );
}

/// **`Σ ⊔ 𝑇` has no answer.** A sum and a plain data function are distinct types with no
/// common upper bound — no subtyping edge relates them in either direction — so mixing a
/// boxed and an unboxed arm is rejected, at equal domains as at distinct ones. `box` both
/// arms or neither.
#[test]
fn a_box_meeting_an_unboxed_arm_is_rejected() {
    assert!(
        !infer_program_err(indoc::indoc! {r#"

                c: Bool = True
                xs = [1, 2]
                box(xs) if c else xs"#})
        .is_empty(),
        "a boxed arm joined with an unboxed one must not type"
    );
}

// ---------------------------------------------------------------------------
// Carrier characterization — the behaviour the `sigma`-slot migration must preserve
// ---------------------------------------------------------------------------
//
// These pin *observable* results for the paths that migration moves: today a sum and a
// plain data function share the `fun` slot, and the annotation-meets-consumer cases
// below are the `Σ ⊓ 𝑇` law working through that sharing. Written against behaviour
// rather than representation, so they survive the carrier changing underneath them —
// which is the point.

/// A comprehension over an abstract-collection parameter is keyed by the argument, and the
/// parameter returned unconsumed keeps the annotation's type.
///
/// The comprehension reads its source through `unbox`, so its result is a plain collection
/// over `σ₁(a)`, and the call discharges `a` to the argument, whose sum is over the one
/// candidate `0..3`. The parameter itself is bound at its **exact** annotation, which the
/// caller's `0..3` does not reach.
#[test]
fn a_comprehension_over_a_list_param_is_keyed_by_the_argument() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int)):
                    [x + 1 for x in a]
                f(box([1, 2, 3]))"#})
        .to_string(),
        "(0..3 ⤇ Int)"
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                def f(a: List(Int)):
                    a
                f(box([1, 2, 3]))"#})
        .to_string(),
        "Σ (σ : UIntRanges). (σ ⤇ Int)"
    );
}

/// A conditional collection reaching a `List(Int)` parameter: the sum's candidates each
/// have to be members of the annotation's kind. This is the cross-kind case — named
/// candidates meeting `UIntRanges` — and it is the one the migration is most likely to
/// disturb.
#[test]
fn a_conditional_collection_flows_into_a_list_param() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                c: Bool = True
                def f(a: List(Int)):
                    sum(a)
                f(box([1, 2]) if c else box([1, 2, 3]))"#}),
        int()
    );
}

/// `Collection(Int)` is the widest annotation, so everything narrower reaches it — a
/// literal, and a conditional over two domains alike.
#[test]
fn a_conditional_collection_flows_into_a_collection_param() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                c: Bool = True
                def f(a: Collection(Int)):
                    sum(a)
                f(box([1, 2]) if c else box([1, 2, 3]))"#}),
        int()
    );
}

/// A **dependent** collection — `groupby`'s result is `(__gb_k: 𝐾) ⤇ 𝑉[__gb_k]`, whose
/// codomain names its own binder — declares that binder on the **witness domain** once it
/// is `box`ed: `Σ (σ : [𝐾]). (𝑘: σ) ⤇ 𝑉[𝑘]`. That is what the binder meant, since it ranges
/// over elements of whichever domain the witness picked, and a body written `σ ⤇ 𝑉[𝑘]`
/// would leave `𝑘` free — reported as an out-of-scope binder rather than as anything about
/// sums. `box`'s scheme names the binder on both of its functions, which is what carries the
/// argument's onto it.
#[test]
fn a_boxed_dependent_collection_declares_its_binder_on_the_witness() {
    let gb = "box(groupby([1,2,3], \\x -> x))";
    let bare = infer_program(&indoc::formatdoc!(
        r#"
        g = {gb}
        g"#
    ))
    .to_string();
    // The candidate is the argument's domain *exactly* — the group-by's present-key
    // domain, refined — because `box`'s candidate position is invariant. What this pins is
    // one level up: the Pi binder is declared on the witness `σ`, not on that candidate.
    assert!(
        bare.starts_with("Σ (σ : [") && bare.contains("]). ((__box_k: σ) ⤇ "),
        "the Pi binder is declared on the witness domain, got {bare}"
    );
    assert!(
        bare.ends_with("== __box_k} ⤇ Int))"),
        "and the element type names it, got {bare}"
    );
}

/// The rejection that keeps a collection from silently narrowing: a *filtered* range is
/// a `Refinement`, not a `UIntRange`, so it is not a member of the `List` kind and the
/// length witness it would be handed does not exist.
#[test]
fn a_filtered_collection_is_not_a_list() {
    assert!(
        !infer_program_err(indoc::indoc! {r#"

                def f(a: List(Int)):
                    sum(a)
                f(box([x for x in [1, 2, 3] if x > 1]))"#})
        .is_empty()
    );
}

// ---------------------------------------------------------------------------
// Consuming a `box`ed collection
// ---------------------------------------------------------------------------

/// A single `box`ed collection consumes: `Σ (σ : [𝐷]). σ ⤇ 𝑉` is consumed by naming its
/// witness as the consumer's domain and flowing the element type through.
#[test]
fn a_boxed_collection_is_consumable() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        c: Bool = True
        sum(box([1, 2, 3]))"#}),
        int()
    );
}

/// The case the whole `box` design exists for: two `box`ed arms join to one sum over both
/// domains, and consuming *that* works.
#[test]
fn a_boxed_conditional_collection_is_consumable() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            c: Bool = True
            sum(box([1]) if c else box([2, 3]))"#}),
        int()
    );
}

/// The join keeps both arms' domains rather than collapsing to one. The element type is
/// shared across a sum's candidates, so the arms' `Int@1` and `Int` join there.
#[test]
fn a_boxed_conditional_keeps_both_candidates() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            c: Bool = True
            box([1]) if c else box([2, 3])"#})
        .to_string(),
        "Σ (σ : [0..1, 0..2]). (σ ⤇ Int)"
    );
}

/// A `box`ed conditional collection reaching a collection **annotation**: a sum over named
/// candidates meeting one over a kind that names none, which is Σ-width with nothing to
/// enumerate on the demand side.
#[rstest]
#[case("List(Int)")]
#[case("Collection(Int)")]
fn a_boxed_conditional_collection_reaches_a_collection_annotation(#[case] annotation: &str) {
    let program = indoc::formatdoc!(
        r#"
            c: Bool = True
            def g(a: {annotation}):
                sum(a)
            g(box([1]) if c else box([2, 3]))"#
    );
    assert_eq!(infer_program(&program), int(), "{program}");
}

/// A `box` behind a user function: the candidate reaching the join is an inference
/// variable, resolved through its bounds, and the arms' sums ride a scheme instantiation's
/// morphism that the join has to *force* rather than decline.
#[test]
fn a_boxed_collection_joins_through_a_user_function() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"

                c: Bool = True
                def f(xs):
                    box(xs)
                sum(f([1]) if c else f([2, 3]))"#}),
        int()
    );
}

/// **One source feeding two joins keeps their witnesses apart.** `a` reaches two different
/// conditionals; each is its own choice, so each gets its own witness, and neither borrows
/// `a`'s.
///
/// This is the separating half of the rule
/// `one_collection_consumed_twice_is_one_collection` states from the other side: a variable
/// merely *carrying* one sum onward keeps its binder, and a variable at which
/// several *meet* mints. Adopting a shared input's binder instead collapses the two into one
/// witness and the second source's domains disappear from the type — silently, since the
/// tree then fails the post-inference wall for an unrelated-looking reason.
///
/// A sharper repro than it looks: with *independent* sources the same program types
/// correctly either way (`two_conditional_sources_keep_their_witnesses_apart`), so the
/// sharing is the only variable.
#[test]
fn a_source_shared_between_two_joins_keeps_the_joins_apart() {
    let ty = infer_program(indoc::indoc! {r#"

            c = 3 > 2
            d = 4 > 3
            a = box([1, 2])
            x = a if c else box([1, 2, 3])
            y = a if d else box([1, 2, 3, 4, 5])
            [p + q for p in x for q in y]"#});
    // Two sources, two witnesses, each over its own candidates.
    assert_eq!(
        projected_kinds(&ty)
            .iter()
            .map(|k| candidates_of(k).expect("an enumerated witness"))
            .collect::<Vec<_>>(),
        [ranges(&[2, 3]), ranges(&[2, 5])],
        "the two joins keep their witnesses apart: {ty}"
    );
}

/// **A nested sum is consumed like any other collection.** Aggregating a comprehension over
/// *two* conditional sources has to reach through both binders: the consumer's demand lands
/// on the innermost body, whose domain is the index `Tuple` naming one witness per position.
///
/// This is the consumption half of `two_conditional_sources_keep_their_witnesses_apart`,
/// which pins the formation. Every rule between them assumed a sum was one binder deep — a
/// body `𝑤 ⤇ 𝑉` — and answered the demand against the bare witness, which a tuple is not.
#[test]
fn a_nested_sum_is_consumed_by_an_aggregate() {
    // Through `infer_and_check`: the rules that assumed one binder live at the
    // post-inference wall, where Check re-derives what Emit inferred, so inference alone
    // does not exercise them.
    let ty = infer_and_check(indoc::indoc! {r#"

            c = 3 > 2
            d = 4 > 3
            a = box([1, 2]) if c else box([1, 2, 3])
            b = box([10, 20]) if d else box([10, 20, 30])
            sum([x + y for x in a for y in b])"#});
    assert_eq!(
        ty,
        Type::Base(BaseType::Int),
        "aggregating over two conditional sources is an `Int`, the witnesses consumed: {ty}"
    );
}

/// **No sum stands where an *index* belongs.** A sum binds the witness of the collection it
/// is, so the only thing it may quantify is a collection. A witness reference, or a record
/// of them — the index a two-generator comprehension is applied at — is a position *inside*
/// that collection's scope, and closing one fabricates `Σ (𝐷 : 𝐾). 𝐷`: a type standing in for
/// what is a variable (`src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's kind").
///
/// The two-generator index is the shape that exposes it, because the rule that keeps an
/// index open recognised a *bare* witness and an index record is not one. The damage is
/// invisible in the program's own type and in the rendering — two projections of one record,
/// one closed and one not, print the same and differ only in where the binder sits — so it
/// is asserted over every type in the checked tree rather than at the root.
#[test]
fn no_sum_quantifies_an_index() {
    fn index_shaped(ty: &Type) -> bool {
        match ty {
            Type::WitnessRef(_) => true,
            Type::Tuple(ts) => !ts.is_empty() && ts.iter().all(index_shaped),
            Type::Record(fs) => !fs.is_empty() && fs.iter().all(|(_, t)| index_shaped(t)),
            _ => false,
        }
    }
    // A sum is a function, so an index — a bare witness tuple or record — can never be
    // one. What this guards is a function whose *codomain* is an index record: a sum
    // "quantifying an index" rather than a collection.
    fn quantifies_an_index(ty: &Type) -> bool {
        let mut found = ty.sum().is_some()
            && ty
                .codomain()
                .is_some_and(|c| matches!(c, Type::Tuple(_) | Type::Record(_)) && index_shaped(&c));
        ty.walk_children(|c| found |= quantifies_an_index(c));
        found
    }
    fn walk(expr: &Expr, out: &mut Vec<Type>) {
        expr.walk_type_slots(|ty| {
            if quantifies_an_index(ty) {
                out.push(ty.clone());
            }
        });
        expr.walk_children(|c| walk(c, out));
    }

    let mut lctx = LoweringContext::for_value();
    let mut expr = lower_uniquified(
        indoc::indoc! {r#"

            c = 3 > 2
            d = 4 > 3
            a = box([1, 2]) if c else box([1, 2, 3])
            b = box([10, 20]) if d else box([10, 20, 30])
            sum([x + y for x in a for y in b])"#}
        .trim(),
        &mut lctx,
    );
    let mut ictx = TypeInferenceContext::with_instances(lctx.take_instances());
    infer(&mut expr, &mut ictx).expect("inference failed");
    crate::ccl::infer::check_pre_channelize(
        &expr,
        &ictx.instances,
        crate::ccl::infer::CheckMode::Full,
    )
    .expect("post-inference consistency wall must accept the tree");

    let mut offenders = Vec::new();
    walk(&expr, &mut offenders);
    assert!(
        offenders.is_empty(),
        "a sum quantifies an index rather than a collection: {}",
        offenders
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    );
}

// ---------------------------------------------------------------------------
// Lookup: `Option`, its constructors, and the subscript pair
// ---------------------------------------------------------------------------

/// `Option(T)` is the nominal type `std` declares, built by `Option::some` and
/// `Option::none` (`docs/chl-spec.md`, "3.15 Variant constructors"). A structural variant
/// with the same arms is a different type, so a backtick constructor does not build one.
#[test]
fn option_is_a_nominal_type() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            x: Option(Int) = Option::some(1)
            x"#})
        .to_string(),
        "Option(Int)"
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            x: Option(Int) = Option::none
            x"#})
        .to_string(),
        "Option(Int)"
    );
    // The payload still flows: an `Option::some(String)` is not an `Option(Int)`.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x: Option(Int) = Option::some("a")
            x"#})
        .is_empty(),
        "Option::some(String) must not satisfy Option(Int)"
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            x: Option(Int) = `some(1)
            x"#})
        .is_empty(),
        "`some(1) must not satisfy Option(Int)"
    );
}

/// Tuple projection `t.0` answers the element's own type. A tuple is a heterogeneous
/// product rather than a finite function, so `t[0]` is rejected
/// ([`checked_lookup_boundaries`]).
#[test]
fn tuple_projection_keeps_the_elements_singleton() {
    // Projection selects an element rather than computing one, so the element's
    // own singleton survives the projection.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = (1, "a")
        t.0"#}),
        int_lit(1)
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = (1, "a")
        t.1"#}),
        str_lit("a")
    );
}

/// A proven lookup `c[k]!` is **application**: subscript and call are one operation,
/// evaluating a finite function at a point (`docs/chl-spec.md`, "3.9 Subscript and
/// attribute access"). It inherits the proof obligation: the index must be in the
/// collection's domain.
/// An unconstrained index is not, and that is the whole point of the pair.
///
/// Checked **at the call site**. A parameter annotation is a *bound* on the param
/// rather than its type, so an un-applied `f` still has an open index variable and
/// nothing to reject yet — same as any un-applied function over an inferred parameter.
/// Applying it is what closes the variable and fires the obligation.
#[test]
fn total_subscript_demands_a_provable_index() {
    for program in [
        // A bare `Int` is not provably a member of `0..3`.
        indoc::indoc! {r#"
            def f(a: Array(3, Int), i: Int):
                a[i]!
            f([1,2,3], 5)"#},
        // Nor is a bare key provably present in a map's key domain.
        indoc::indoc! {r#"
            def f(m: Map(Int, Int), k: Int):
                m[k]!
            f(groupby([1,2,3], \x -> x), 5)"#},
    ] {
        assert!(
            !infer_program_err(program).is_empty(),
            "an unprovable index must be rejected, not silently allowed: {program}"
        );
    }
}

/// `[…]` means **collection lookup only**, and `.0` / `.name` mean projection — disjoint
/// spellings, so lowering never has to guess which operation a subscript was.
///
/// An `Array(3, 𝑇)`'s domain is the range `0..3`. A proven lookup at an `Int` key whose
/// refinement entails the range bound answers `𝑇` (`src/ccl/design/collections.md`, "Lookup:
/// membership discharge"). `xs[0]!`, `xs[i]!` and `xs(0)` are one operation and type alike,
/// so none of them is reinterpreted as projection.
#[test]
fn subscript_is_lookup_and_dot_is_projection() {
    // Projection: both keys, on the shapes that have them.
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        t = (1, "a")
        t.0"#}),
        int_lit(1)
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            t = (1, "a")
            t.1"#})
        .to_string(),
        "String@\"a\""
    );
    assert_eq!(
        infer_program(indoc::indoc! {r#"
        r = (a=1, b=2)
        r.b"#}),
        int_lit(2)
    );

    // Subscripting a tuple is *not* projection: a tuple is a heterogeneous product,
    // not a finite function.
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            t = (1, "a")
            t[0]!"#})
        .is_empty(),
        "a tuple has no domain to look up in"
    );

    // A key a range lookup proves inside the range has the list's value type, whichever of
    // the three spellings applies it.
    for program in [
        indoc::indoc! {r#"
            xs = [10, 20, 30]
            xs[0]!"#},
        indoc::indoc! {r#"
            xs = [10, 20, 30]
            i = 0
            xs[i]!"#},
        indoc::indoc! {r#"
            xs = [10, 20, 30]
            xs(0)"#},
    ] {
        assert_eq!(
            infer_program(program).peel_refinements(),
            &Type::Base(BaseType::Int),
            "a range lookup at a key inside the range: {program}"
        );
    }
}

/// Checked lookup accepts an absent key of the correct base type, rejects a wrong-base
/// key, and does not inherit application's presence obligation.
/// See `src/ccl/design/collections.md`, "The checked lookup `𝑐[𝑘]`".
#[test]
fn a_checked_lookup_is_not_an_application() {
    let m = "m = map([(1, 10), (2, 20)])\n";
    // A key that is certainly absent still type-checks: presence is not a typing question.
    assert_eq!(
        infer_program(&format!("{m}m[9]"))
            .peel_refinements()
            .to_string(),
        "Option(Int)"
    );
    // The proven form is the pair to it, and it still demands the membership its domain
    // states — the two are different rules, not one rule with a flag.
    assert!(
        !infer_program_err(&format!("{m}m(9)")).is_empty(),
        "the proven form must still demand a membership proof"
    );
    // Only membership is waived. The key's base type is the collection's, and a `String`
    // does not become one by being looked up carefully.
    assert!(
        !infer_program_err(&format!("{m}m[\"nope\"]")).is_empty(),
        "a String key must not reach an Int-keyed map"
    );
}

/// The option's collection payload retains the group's dependent predicate at the lookup key.
#[test]
fn a_key_dependent_lookup_discharges_the_key_binder() {
    let ty = infer_program(indoc::indoc! {r#"
        g = groupby([1, 2, 3], \x -> x)
        g[1]
    "#});
    let payload = ty
        .option_payload()
        .expect("a checked lookup answers Option");
    let domain = payload.domain().expect("the option carries a collection");
    assert!(
        domain.refinements().iter().any(|r| {
            matches!(&r.predicate.node, TypedExprNode::BinOp { right, .. }
                if matches!(&right.node, TypedExprNode::Lit(lit) if *lit == Lit::int(1)))
        }),
        "the group's predicate must read the literal lookup key: {domain:?}"
    );
}

/// Tuple targets are rejected. A list's key is an `Int`, the base of its range, so a key inside
/// or outside the range types and the lookup answers an option, as a map's does under the exact
/// annotation and under a bound.
/// See `src/ccl/design/collections.md`, "The checked lookup `𝑐[𝑘]`".
#[test]
fn checked_lookup_boundaries() {
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            t = (1, "a")
            t[0]"#})
        .is_empty(),
        "expected a rejection: a tuple is not a finite function"
    );
    for program in [
        indoc::indoc! {r#"
            xs = [10, 20, 30]
            xs[0]"#},
        indoc::indoc! {r#"
            def f(m: Map(Int, Int)):
                m[1]
            f(box(map([1: 10])))"#},
        indoc::indoc! {r#"
            def f(m <: Map(Int, Int)):
                m[1]
            f(box(map([1: 10])))"#},
    ] {
        assert_eq!(
            infer_program(program)
                .option_payload()
                .expect("checked lookup returns an Option")
                .peel_refinements(),
            &int(),
            "{program}"
        );
    }
}
/// A `Set(K)` is `Map(K, unit)`, so its checked lookup answers `Option(unit)` —
/// membership as a value, which is what `k in s` will be built on. The set half of the
/// pair [`checked_lookup_on_a_map_answers_an_option_of_the_value`] completes: the two constructors
/// differ only in the codomain their collapse leaves.
#[test]
fn checked_lookup_on_a_set_is_membership_as_a_value() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            s = set([1, 2, 3])
            s[1]"#})
        .peel_refinements()
        .to_string(),
        "Option(Unit)"
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            s = set([1, 2, 3])
            s["nope"]"#})
        .is_empty(),
        "a String key must not reach an Int-keyed set"
    );
}

/// A **product** keys a collection: a `Map` or `Set` over a tuple or a record types, and the
/// key domain is that product.
///
/// The key domain is the key morphism's image, so what a key type has to be is whatever the
/// morphism produces — and a group-by's key predicate compares the two, which is the
/// `Equatable` obligation a product now answers componentwise
/// ([`products_are_equatable_componentwise`]). Nothing else about a keyed collection reads
/// the key's shape. `joins_aggregates_groupby.rs`'s `a_product_keys_a_collection` runs these
/// programs.
#[test]
fn a_product_keys_a_collection() {
    assert_eq!(
        infer_program(indoc! {r#"
            m = map([((1, 2), 10), ((3, 4), 20)])
            m[(1, 2)]
        "#})
        .peel_refinements()
        .to_string(),
        "Option(Int)"
    );
    assert_eq!(
        infer_program(indoc! {r#"
            m = map([((a=1, b=2), 10), ((a=3, b=4), 20)])
            m[(a=1, b=2)]
        "#})
        .peel_refinements()
        .to_string(),
        "Option(Int)"
    );
    assert_eq!(
        infer_program(indoc! {r#"
            s = set([(1, 2), (3, 4)])
            s[(1, 2)]
        "#})
        .peel_refinements()
        .to_string(),
        "Option(Unit)"
    );
    // The key still owes the collection's key type.
    assert!(
        !infer_program_err(indoc! {r#"
            m = map([((1, 2), 10), ((3, 4), 20)])
            m[1]
        "#})
        .is_empty(),
        "a bare Int key must not reach a pair-keyed map"
    );
    // A tuple's width is part of its type, so a wider key is not the key type: the lookup's
    // `Equatable` is answered at the map's key type, which does not take it.
    let errs = infer_program_err(indoc! {r#"
        m = map([((1, 2), 10), ((3, 4), 20)])
        m[(1, 2, 3)]
    "#});
    assert!(
        errs.iter().any(|e| format!("{e:?}").contains(
            "operand 1 is {{Int where _ == 1}, {Int where _ == 2}, {Int where _ == 3}}, but the \
             only type accepted there is {Int, Int}"
        )),
        "a 3-tuple key must not reach a pair-keyed map, got {errs:?}"
    );
}
/// A checked lookup on a `map` answers `Option` of the value type, where the same lookup on
/// a `set` answers `Option(unit)` — the two constructors differing only in the codomain their
/// collapse leaves.
#[test]
fn checked_lookup_on_a_map_answers_an_option_of_the_value() {
    assert_eq!(
        infer_program(indoc::indoc! {r#"
            m = map([(1, 10), (2, 20)])
            m[1]"#})
        .peel_refinements()
        .to_string(),
        "Option(Int)"
    );
    assert!(
        !infer_program_err(indoc::indoc! {r#"
            m = map([(1, 10), (2, 20)])
            m["nope"]"#})
        .is_empty(),
        "a String key must not reach an Int-keyed map"
    );
}

// ---------------------------------------------------------------------------
// Keyed writes: `m[k] := v`
// ---------------------------------------------------------------------------

/// A keyed write is **application on the left of the assignment**: the collection at
/// the key names the codomain the written value must satisfy, so `m[k]` means the same
/// type whether it is read or written. Both sequencing domains take one, the domain
/// being a property of the mutable variable rather than of the write.
#[rstest]
#[case::induction(indoc! {r#"
    m: Mut(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
    for x in [1, 2, 3]:
        m[x] := 99
    0
"#})]
#[case::transactional(indoc! {r#"
    m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
    for r in [1, 2, 3]:
        with begin():
            m["c"] := 3
    0
"#})]
fn a_keyed_write_types_against_the_collection(#[case] code: &str) {
    assert_eq!(infer_program(code).to_string(), "Int@0");
}

/// The key is checked against the collection's **key type** and the value against its
/// **codomain**, and the two obligations are separate: each names which half of the
/// write is wrong.
#[rstest]
#[case::wrong_key("m[7] := 3", "keyed write key of `m`")]
#[case::wrong_value("m[\"c\"] := \"nope\"", "keyed write to mutable variable `m`")]
fn a_keyed_write_checks_key_and_value_separately(#[case] write: &str, #[case] expected: &str) {
    let code = indoc::formatdoc!(
        r#"
            m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            for r in [1, 2, 3]:
                with begin():
                    {write}
            0
            "#
    );
    let errs = infer_program_err(&code);
    assert!(
        format!("{errs:?}").contains(expected),
        "expected `{expected}` in {errs:?}"
    );
}

/// Writing a key of something that is not a `Map` needs the target's type,
/// and a mutable variable's value type is still open where the rule runs. So the
/// diagnostic names the missing resolution rather than reporting a shape mismatch —
/// the same boundary the checked lookup has through a parameter
/// (`checked_lookup_boundaries`).
#[test]
fn a_keyed_write_needs_the_collection_s_type() {
    let errs = infer_program_err(indoc! {r#"
        t := 0
        for x in [1, 2, 3]:
            t[x] := 1
        0
    "#});
    assert!(
        format!("{errs:?}").contains("is not resolved yet"),
        "expected the unresolved-target diagnostic, got {errs:?}"
    );
}

/// Only a report at a node whose type carries the failed instantiation is the definition's
/// cascade. `g`'s own `r` has the same tuple/record conflict as `f`'s `a` but is unrelated
/// to the call `f(q)`, so it is reported at `g`.
#[test]
fn an_unrelated_defect_of_the_same_content_is_reported() {
    let errs = infer_program_err(&dead_code(indoc! {r#"
        f = \a -> (a.0, a.foo)
        g = \q -> (f(q), \r -> (r.0, r.foo))
    "#}));
    let at_r = errs
        .iter()
        .filter(|e| matches!(e, InferError::UnresolvedPartial { at, .. } if at == "r"))
        .count();
    assert!(at_r > 0, "`r`'s own conflict must be reported: {errs:?}");
}

#[rstest]
#[case::plain("[1, 2] == [1, 2, 3]")]
#[case::nested("[[1, 2], [3, 4]] == [[1, 2], [3, 4]]")]
#[case::product("(1, [1, 2]) == (1, [3, 4])")]
#[case::boxed("box([1, 2]) == box([1, 2, 3])")]
#[case::generic(indoc::indoc! {r#"
    def equal(a, b):
        a == b
    equal([1, 2], [3, 4])
"#})]
#[case::abstract_list(indoc::indoc! {r#"
    def equal(a: List(Int), b: List(Int)):
        a == b
    equal(box([1, 2]), box([3, 4, 5]))
"#})]
#[case::abstract_map(indoc::indoc! {r#"
    def equal(a: Map(Int, Int), b: Map(Int, Int)):
        a == b
    equal(box(map([1: 10])), box(map([2: 20])))
"#})]
fn collection_equality_types(#[case] program: &str) {
    assert_eq!(
        infer_program(program).peel_refinements().to_string(),
        "Bool"
    );
}

/// A rejection names the collections and the part of theirs that fails `Equatable`.
#[rstest]
#[case::value_types(
    "[1] == [\"a\"]",
    "the values of Array(1, Int) and the values of Array(1, String) are not comparable"
)]
#[case::positions(
    "[1] == map([\"a\": 1])",
    "the positions of Array(1, Int) and the positions of String |=> Int are not comparable"
)]
#[case::record_value_width(
    "[(x=1)] == [(x=1, y=2)]",
    "the values of Array(1, {x: Int}) and the values of Array(1, {x: Int, y: Int}) are not \
     comparable"
)]
#[case::record_key_width(
    "map([(x=1): 1]) == map([(x=1, y=2): 1])",
    "the positions of {x: Int} |=> Int and the positions of {x: Int, y: Int} |=> Int are not \
     comparable"
)]
#[case::not_collection("[1] == 1", "operand 2 is Int")]
#[case::not_collection_reverse("1 == [1]", "operand 2 is Array(1, ")]
#[case::record_mix("[1] == (x=1)", "operand 2 is {x: ")]
#[case::record_mix_reverse("(x=1) == [1]", "operand 2 is Array(1, ")]
#[case::unknown_positions(
    indoc::indoc! {r#"
        def equal(a: Collection(Int), b: Collection(Int)):
            a == b
        equal(box([1]), box([2]))
    "#},
    "the positions of Collection(Int) are not known to be comparable"
)]
fn collection_equality_rejects_incompatible_types(#[case] program: &str, #[case] expected: &str) {
    let errors = infer_program_err(program);
    assert!(
        errors
            .iter()
            .map(|e| format!("{e:?}"))
            .any(|e| e.contains("No Equatable instance for `==`") && e.contains(expected)),
        "{errors:?}"
    );
}

#[test]
fn lookup_membership_type_preserves_actual_domain() {
    let ty = infer_program(indoc! {r#"
        xs = [1, 2, 3]
        xs[1]
    "#});
    let member = ty
        .refinements()
        .iter()
        .find_map(crate::ccl::nominal::membership_judgment)
        .expect("lookup states membership equivalence");
    let TypedExprNode::Member { domain, .. } = &member.node else {
        unreachable!()
    };
    assert_eq!(*domain, Type::UIntRange(3));
}

#[test]
fn lookup_membership_unwrap_preserves_the_domain() {
    let ty = infer_program(indoc! {r#"
        xs = [1, 2, 3]
        answer = xs[1]
        (answer, answer!)
    "#});
    let Type::Tuple(ts) = ty.peel_refinements() else {
        panic!("expected tuple: {ty}")
    };
    let member = ts[0]
        .refinements()
        .iter()
        .find_map(crate::ccl::nominal::membership_judgment)
        .expect("lookup states membership equivalence");
    let TypedExprNode::Member { domain, .. } = &member.node else {
        unreachable!()
    };
    assert_eq!(*domain, Type::UIntRange(3));
}

#[test]
fn lookup_membership_does_not_treat_an_abstract_list_as_total() {
    assert!(
        !infer_program_err(indoc! {r#"
        def f(xs: List(Int)):
            (xs[0])!
        f
    "#})
        .is_empty()
    );
}

#[test]
fn lookup_membership_full_map_has_a_total_domain() {
    let ty = infer_program(indoc! {r#"
        def f(m: FullMap(Int, Int)):
            (m[1])!
        f
    "#});
    assert_eq!(
        ty.codomain().expect("function").peel_refinements(),
        &Type::Base(BaseType::Int)
    );
}

#[test]
fn lookup_absence_preserves_actual_domain() {
    let ty = infer_program(indoc! {r#"
        xs = [1, 2, 3]
        k = 3
        answer = xs[k]
        none: {Option(Int) where _.is_none()} = answer
        (answer, none)
    "#});
    let Type::Tuple(ts) = ty.peel_refinements() else {
        panic!("expected tuple: {ty}")
    };
    let member = ts[0]
        .refinements()
        .iter()
        .find_map(crate::ccl::nominal::membership_judgment)
        .expect("lookup states membership equivalence");
    let TypedExprNode::Member { domain, .. } = &member.node else {
        unreachable!()
    };
    assert_eq!(*domain, Type::UIntRange(3));
}

#[test]
fn lookup_absence_cannot_narrow_an_abstract_list() {
    assert!(
        !infer_program_err(indoc! {r#"
        def f(xs: List(Int)):
            r: {Option(Int) where _.is_none()} = xs[0]
            r
        f
    "#})
        .is_empty()
    );
}

#[test]
fn lookup_membership_inside_list_elements_stays_in_scope() {
    let ty = infer_program(indoc! {r#"
        xs = [1, 2]
        a = xs[0]
        rs = [a]
        rs[0]
    "#});
    assert!(ty.option_payload().and_then(Type::option_payload).is_some());
}

#[test]
fn lookup_absence_refuses_a_later_present_domain() {
    assert!(
        !infer_program_err(indoc! {r#"
        def f(xs):
            r: {Option(Int) where _.is_none()} = xs[0]
            r
        f([1, 2])
    "#})
        .is_empty()
    );
}

/// `names_no_variable` holds exactly when no node of the type, at any depth, is an inference
/// variable, a type parameter, a family application, a `Hole`, `SharedHole` or `BarrierHole`, or
/// an `Undetermined`.
#[rstest]
#[case::a_closed_tuple(Type::Tuple(vec![int(), Type::Tuple(vec![int()])]), true)]
#[case::a_hole_in_a_component(Type::Tuple(vec![int(), Type::Hole]), false)]
#[case::a_hole_two_tuples_down(Type::Tuple(vec![int(), Type::Tuple(vec![Type::Hole])]), false)]
fn names_no_variable_reaches_every_depth(#[case] ty: Type, #[case] expected: bool) {
    assert_eq!(ty.names_no_variable(), expected, "{ty}");
}
