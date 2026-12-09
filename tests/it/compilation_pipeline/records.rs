//! Records: literals, computed fields, field access, records inside list
//! comprehensions, and joins producing record outputs.

use crate::it::serving::PublishRows as _;
use std::collections::HashMap;
use std::sync::PoisonError;
use std::time::Duration;

use bit_set::BitSet;
use cambra::ccl::Type;
use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::tile_operators::scalar_tile_to_column_value;
use cambra::interpreter::{
    BaseType, ColumnValue, Consumer, Extent, Predicate, TestDataSource, Tile, Value,
    sort_function_by_domain, tuple_field,
};
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::*;

// ---------------------------------------------------------------------------
// Records
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    "(x=1, y=2)",
    make_record(&[("x", Value::Int(1)), ("y", Value::Int(2))])
)]
#[case(
    r#"(name="alice", age=30)"#,
    make_record(&[("name", Value::String("alice".into())), ("age", Value::Int(30))])
)]
#[case("(x=1, y=2).x", Value::Int(1))]
#[case("(x=1, y=2).y", Value::Int(2))]
#[case(r#"r = (name="bob", score=99); r.score"#, Value::Int(99))]
#[case(r#"r = (name="bob", score=99); r.name"#, Value::String("bob".into()))]
fn test_records(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Records — calling a function held in a field
// ---------------------------------------------------------------------------

// `(r.f)(x)` calls the function a record holds. The inliner resolves each call to the
// function the field names, whether the record is bound, passed as an argument, or
// returned from a call (`src/ccl/design/optimization.md`, "Functions held in products").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::bound_record(
    indoc! {"
        def inc(x):
            x + 1
        r = (f=inc, k=10)
        (r.f)(r.k)
    "},
    Value::Int(11),
)]
#[case::field_bound_before_the_call(
    indoc! {"
        def inc(x):
            x + 1
        r = (f=inc, k=10)
        g = r.f
        g(r.k)
    "},
    Value::Int(11),
)]
#[case::lambda_field(r"r = (f=\x -> x * 2,); (r.f)(21)", Value::Int(42))]
#[case::multi_argument_field(
    indoc! {"
        def add(x, y):
            x + y
        r = (f=add,)
        (r.f)(3, 4)
    "},
    Value::Int(7),
)]
#[case::field_capturing_a_binding(
    indoc! {"
        k = 100
        def addk(x):
            x + k
        r = (f=addk,)
        (r.f)(1)
    "},
    Value::Int(101),
)]
#[case::record_passed_as_an_argument(
    indoc! {"
        def inc(x):
            x + 1
        def apply_to(m, v):
            (m.f)(v) + m.k
        apply_to((f=inc, k=10), 1)
    "},
    Value::Int(12),
)]
#[case::two_records_one_consumer(
    indoc! {"
        def a(x):
            x + 1
        def b(x):
            x * 10
        def apply_to(m, v):
            (m.f)(v)
        apply_to((f=a,), 5) + apply_to((f=b,), 5)
    "},
    Value::Int(56),
)]
#[case::generic_member(
    indoc! {"
        def ident(x):
            x
        def apply_to(m):
            (m.id)(1)
        apply_to((id=ident,))
    "},
    Value::Int(1),
)]
#[case::lambda_in_a_record_argument(
    indoc! {r"
        def apply_to(m, v):
            (m.f)(v)
        apply_to((f=\x -> x * 3,), 7)
    "},
    Value::Int(21),
)]
#[case::nested_record(
    indoc! {"
        def inc(x):
            x + 1
        r = (inner=(f=inc,), k=2)
        (r.inner.f)(r.k)
    "},
    Value::Int(3),
)]
#[case::record_returned_by_a_call(
    indoc! {r"
        def mk(n):
            (f=\y -> y + n, n=n)
        m = mk(5)
        (m.f)(m.n)
    "},
    Value::Int(10),
)]
#[case::field_called_in_a_comprehension(
    indoc! {"
        def inc(x):
            x + 1
        r = (f=inc,)
        sum([(r.f)(x) for x in [1, 2, 3]])
    "},
    Value::Int(9),
)]
#[case::record_holding_a_function_and_a_collection(
    indoc! {"
        def inc(x):
            x + 1
        r = (f=inc, xs=[x * 2 for x in [1, 2, 3]])
        sum([(r.f)(x) for x in r.xs]) + sum(r.xs)
    "},
    Value::Int(27),
)]
#[case::tuple_component(
    indoc! {"
        def inc(x):
            x + 1
        t = (inc, 41)
        (t.0)(t.1)
    "},
    Value::Int(42),
)]
fn test_record_field_call(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A `Mut`-parameter function held in a field is refused. A field's call is tupled, and a
/// `Mut`-parameter `def` is curried so that its parameter stays a named binder, so the call
/// does not match the function's type. Pinned so a change to either shape surfaces here.
#[test]
fn a_mut_parameter_function_called_through_a_field_is_refused() {
    check_compile_error(
        indoc! {"
            cnt := 0
            def bump(c: Mut(Int), n):
                c += n
            r = (f=bump,)
            for x in [1, 2, 3]:
                (r.f)(cnt, x)
            cnt
        "},
        "Type mismatch for this call",
    );
}

// ---------------------------------------------------------------------------
// Records — computed fields and arithmetic
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("(x=1 + 2, y=3 * 4)", make_record(&[("x", Value::Int(3)), ("y", Value::Int(12))]))]
#[case(r#"r = (x=10, y=3); r.x - r.y"#, Value::Int(7))]
#[case(r#"r = (x=10, y=3); r.x * r.y"#, Value::Int(30))]
fn test_records_computed(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Records — list comprehensions
// ---------------------------------------------------------------------------

/// Project a field from an inline record literal in a list comprehension body.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("[(n=x, doubled=x * 2).n for x in [1, 2, 3]]", make_int_list(&[1, 2, 3]))]
#[case("[(n=x, doubled=x * 2).doubled for x in [1, 2, 3]]", make_int_list(&[2, 4, 6]))]
fn test_record_field_in_comp_body(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// List comp producing records as elements.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_comp_with_record_body() {
    let tile = sort_function_by_domain(run_pipeline("[(n=x, doubled=x * 2) for x in [1, 2, 3]]"));
    assert_eq!(
        extract_record_field(tile.clone(), "n"),
        Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
    );
    assert_eq!(
        extract_record_field(tile, "doubled"),
        Tile::Scalar(ColumnValue::Ints(vec![2, 4, 6])),
    );
}

/// List comp over an inline list of record literals — field access on the iteration variable.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    r#"[r.x for r in [(x=1, y="a"), (x=2, y="b"), (x=3, y="c")]]"#,
    make_int_list(&[1, 2, 3])
)]
#[case(
    r#"[r.y for r in [(x=1, y="a"), (x=2, y="b"), (x=3, y="c")]]"#,
    Tile::data_function(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])), Box::new(Tile::Scalar(ColumnValue::Strings(vec![
            "a".into(),
            "b".into(),
            "c".into(),
        ]))), Predicate::True, BitSet::new())
)]
fn test_comp_over_record_list(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// Filter on a record field inside a list comprehension.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_comp_filter_on_record_field() {
    let tile = sort_function_by_domain(run_pipeline(
        r#"[r.name for r in [(name="alice", age=30), (name="bob", age=17), (name="carol", age=25)] if r.age >= 18]"#,
    ));
    let Tile::DataFunction { codomain, .. } = tile else {
        panic!("expected Function");
    };
    assert_eq!(
        scalar_tile_to_column_value(*codomain),
        Tile::strings(&["alice", "carol"])
    );
}

/// Aggregate over a field extracted from a list of record literals.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_aggregate_over_record_field() {
    check_scalar(
        r#"sum([r.score for r in [(score=10), (score=20), (score=30)]])"#,
        Value::Int(60),
    );
}

// ---------------------------------------------------------------------------
// Records — joins
// ---------------------------------------------------------------------------

/// Cross-product join producing records with fields from both sides.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_join_with_record_body() {
    let tile = run_pipeline("[(a=x, b=y) for x in [1, 2] for y in [3, 4] if x + y == 5]");
    // (1,4) and (2,3) are the only pairs summing to 5.
    // Output order is determined by join domain — sort both fields together by "a" to compare.
    let Tile::Scalar(ColumnValue::Ints(a_vals)) = extract_record_field(tile.clone(), "a") else {
        panic!("expected Ints for field a")
    };
    let Tile::Scalar(ColumnValue::Ints(b_vals)) = extract_record_field(tile, "b") else {
        panic!("expected Ints for field b")
    };
    let mut pairs: Vec<(i64, i64)> = a_vals.into_iter().zip(b_vals).collect();
    pairs.sort();
    let (sorted_a, sorted_b): (Vec<i64>, Vec<i64>) = pairs.into_iter().unzip();
    assert_eq!(sorted_a, vec![1, 2]);
    assert_eq!(sorted_b, vec![4, 3]);
}

/// Hash-join (equality filter) producing a record output.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_hash_join_record_body() {
    let tile = sort_function_by_domain(run_pipeline(
        "[(left=x, right=y) for x in [1, 2, 3] for y in [2, 3, 4] if x == y]",
    ));
    // matched pairs: (2,2) and (3,3)
    assert_eq!(
        extract_record_field(tile.clone(), "left"),
        Tile::Scalar(ColumnValue::Ints(vec![2, 3]))
    );
    assert_eq!(
        extract_record_field(tile, "right"),
        Tile::Scalar(ColumnValue::Ints(vec![2, 3]))
    );
}

/// Join two data sources with named Record fields, access fields by name in the query.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_datasource_named_record_join() {
    let mut ctx = GlobalContext::default();
    let record_type = Type::Record(vec![
        ("id".into(), Type::Base(BaseType::Int)),
        ("label".into(), Type::Base(BaseType::String)),
    ]);
    let record_extent = Extent::Record(HashMap::from([
        ("id".into(), Extent::Base(BaseType::Int)),
        ("label".into(), Extent::Base(BaseType::String)),
    ]));
    let src1 = TestDataSource::new("src1", record_type.clone(), record_extent.clone());
    let src2 = TestDataSource::new("src2", record_type, record_extent);
    ctx.register_source(src1.clone());
    ctx.register_source(src2.clone());

    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (
                Value::UInt(0),
                Value::Record(HashMap::from([
                    ("id".into(), Value::Int(1)),
                    ("label".into(), Value::String("a".into())),
                ])),
            ),
            (
                Value::UInt(1),
                Value::Record(HashMap::from([
                    ("id".into(), Value::Int(2)),
                    ("label".into(), Value::String("b".into())),
                ])),
            ),
        ]);
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(1u64)));

    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (
                Value::UInt(0),
                Value::Record(HashMap::from([
                    ("id".into(), Value::Int(1)),
                    ("label".into(), Value::String("x".into())),
                ])),
            ),
            (
                Value::UInt(1),
                Value::Record(HashMap::from([
                    ("id".into(), Value::Int(3)),
                    ("label".into(), Value::String("y".into())),
                ])),
            ),
        ]);
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(1u64)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = "[(x.label, y.label) for x in src1() for y in src2() if x.id == y.id]";
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // The match is answered while both sources are open, and closing them does not bring it twice.
    let check = |tile: Tile| {
        let tile = sort_function_by_domain(tile);
        // Only (id=1, "a") × (id=1, "x") should match
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("expected Function, got {tile:?}");
        };
        let Tile::Record { mut fields, .. } = *codomain else {
            panic!("expected Record codomain");
        };
        assert_eq!(
            scalar_tile_to_column_value(fields.remove(&tuple_field(0)).unwrap()),
            Tile::strings(&["a"]),
        );
        assert_eq!(
            scalar_tile_to_column_value(fields.remove(&tuple_field(1)).unwrap()),
            Tile::strings(&["x"]),
        );
    };
    check(producer.run());
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    check(producer.run());
}

/// A conditional whose arms are records of **different width**.
///
/// The arms' join is a record-width one — `{a: Int, b: Int} ⊔ {a: Int}` is
/// `{a: Int}`, fields intersecting — and inference computes it, which is why
/// `r.a` typechecks. Taking the union's codomain from that type rather than
/// re-deriving one from the arms' extents gets the *declaration* right: the old
/// derivation answered the positional sum `{`0{a: Int, b: Int} | `1{a: Int}}`, a
/// shape no row holds and nothing downstream can project.
///
/// **Ignored**: the declaration is now right and the remaining gap is the merge
/// itself. Each arm arrives as a struct-of-arrays `Tile::Record`, and
/// `UnionProducer`'s heterogeneous path handles only `Tile::Scalar` arms — it
/// materialises one `Value` per row into a `Variants` column, which a record
/// column is not. Narrowing a wide arm's record column to the declared field set
/// is the operation the merge does not have, and whether the merge should narrow
/// at all (or the tile may stay wider than its tiling) is the open question —
/// the same one `MapResult`'s `Extent::includes` assert asks from the other side.
#[rstest]
#[timeout(Duration::from_secs(10))]
// The wide arm is taken; the narrow arm's field set is what survives in the type.
#[case(indoc::indoc! {r#"
    c = True
    r = (a=1, b=2) if c else (a=3)
    r.a"#}, 1)]
// The narrow arm is taken.
#[case(indoc::indoc! {r#"
    c = False
    r = (a=1, b=2) if c else (a=3)
    r.a"#}, 3)]
// Three arms, narrowing twice.
#[case(
    indoc::indoc! {r#"
        c = False
        d = True
        r = (a=1, b=2) if c else ((a=3, x=9) if d else (a=4))
        r.a"#},
    3
)]
#[ignore = "UnionProducer cannot merge Tile::Record arms; needs record-width narrowing"]
fn test_conditional_arms_at_different_record_widths(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::Int(expected));
}

// ---------------------------------------------------------------------------
// Products holding a collection
// ---------------------------------------------------------------------------

/// A collection component is handed back by `SelectField` as the collection it is.
///
/// The components' domains are unrelated, which is what separates a product of
/// collections from a collection of products: assembling one as the other needs
/// them to agree.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("r = (cash=10, lines=[1, 2, 3]); r.lines", &[1, 2, 3])]
#[case("r = (cash=10, lines=[1, 2, 3]); [x * 2 for x in r.lines]", &[2, 4, 6])]
#[case("t = (10, [4, 5, 6]); t.1", &[4, 5, 6])]
#[case("r = (a=[1, 2], b=[4, 5, 6]); r.a", &[1, 2])]
#[case("r = (a=[1, 2], b=[4, 5, 6]); r.b", &[4, 5, 6])]
#[case("xs = [7, 8]; r = (n=1, held=xs); r.held", &[7, 8])]
#[case("r = (n=1, inner=(k=2, deep=[7, 8])); r.inner.deep", &[7, 8])]
fn test_collection_component_of_a_product(#[case] code: &str, #[case] expected: &[i64]) {
    check_tile(code, make_int_list(expected));
}

/// The scalar components of such a product are untouched, and an aggregate over
/// a projected collection component reads it as any other collection.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("r = (cash=10, lines=[1, 2, 3]); r.cash", Value::Int(10))]
#[case("t = (10, [4, 5, 6]); t.0", Value::Int(10))]
#[case("r = (cash=10, lines=[1, 2, 3]); sum(r.lines)", Value::Int(6))]
#[case("t = (10, [4, 5, 6]); sum(t.1)", Value::Int(15))]
#[case(
    "r = (n=1, inner=(k=2, deep=[7, 8])); sum(r.inner.deep)",
    Value::Int(15)
)]
fn test_scalar_component_beside_a_collection(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The whole product value. `a` holds two elements where `b` holds three, which a
/// product of collections can and a collection of products cannot.
#[test]
fn test_product_of_collections_is_a_record_of_tables() {
    check_collection_tile(
        "r = (a=[1, 2], b=[4, 5, 6]); r",
        Tile::record(
            [
                ("a".into(), make_int_list(&[1, 2])),
                ("b".into(), make_int_list(&[4, 5, 6])),
            ]
            .into_iter()
            .collect(),
        ),
    );
}

/// A list of records holding a collection is the struct-of-arrays a record literal
/// compiles to, with the collection field a level.
///
/// The literal builds the table it denotes: `a` is one column over the two elements, and
/// `b` is a level whose groups are each element's own keys. A column has nowhere to put a
/// level, so boxing the record into one would have to materialize every `b` into a cell.
#[test]
fn test_list_of_records_holding_collections() {
    check_tile(
        "xs = [(a=1, b=[1, 2]), (a=3, b=[4, 5])]; xs",
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::record(
                [
                    ("a".into(), Tile::Scalar(ColumnValue::Ints(vec![1, 3]))),
                    (
                        "b".into(),
                        Tile::grouped(
                            vec![0, 2],
                            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 4, 5]))),
                            Predicate::False,
                            BitSet::new(),
                        ),
                    ),
                ]
                .into_iter()
                .collect(),
            )),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A component that is computed rather than written out. Holding a collection
/// means collecting one, and collecting needs something to collect, so planning
/// marks a computed component as an iteration site even though the component
/// position itself is not iterated (`planning::iterate`'s
/// `mark_component_source`). A list literal is the exception at both ends: its
/// table is built directly, with no iteration in between.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::record_comprehension("r = (n=1, xs=[y * 2 for y in [1, 2, 3]]); sum(r.xs)", Value::Int(12))]
#[case::record_filtered(
    "r = (n=1, xs=[y for y in [1, 2, 3] if y > 2]); sum(r.xs)",
    Value::Int(3)
)]
#[case::record_scalar_beside("r = (n=1, xs=[y * 2 for y in [1, 2, 3]]); r.n", Value::Int(1))]
#[case::tuple_comprehension("t = ([y * 2 for y in [1, 2, 3]], 1); sum(t.0)", Value::Int(12))]
#[case::tuple_filtered("t = ([y for y in [1, 2, 3] if y > 2], 1); sum(t.0)", Value::Int(3))]
fn test_computed_collection_component(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A partition is a component like any other. Every key of one holds a further
/// collection, so it tiles as two levels, and the component keeps both.
///
/// Held rather than read back: reading a partition's entries takes
/// `for k, v in g`, which this version does not lower. What is pinned is that
/// holding one compiles and leaves its siblings readable, bound by a `let` or not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::record_field(r"r = (n=1, g=groupby([1, 1, 2], \x -> x)); r.n", Value::Int(1))]
#[case::tuple_component(r"t = (groupby([1, 1, 2], \x -> x), 7); t.1", Value::Int(7))]
// `g`'s discharge is the partition's lambda over `__gb_k`, typed `(__gb_k: K) |=> …`, and
// composing a later substitution into a term that binds `__gb_k` applied it eagerly
// (`Subst::then`), which the capture check refused. Nothing captures: `__gb_k` is not free
// in the lambda, but `count_free`'s walk of a type does not scope the type's own binder. A
// deferred composition is built only where an occurrence is filled, and none is here. An
// `apply_expr` of that discharge under a `__gb_k` binder would still be refused, until the
// walk scopes a type's binders.
#[case::let_bound(r"g = groupby([1, 1, 2], \x -> x); t = (g, 7); t.1", Value::Int(7))]
fn a_partition_is_a_product_component_like_any_other(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A filtered component keeps the domain it binds rather than the extent it was
/// filtered from: index `2` survives `y > 2` and indices `0` and `1` do not, so the
/// field's tile is keyed by `2` alone.
///
/// Boxed into a cell, the collection would have to be read back out against something,
/// and the extent is the only thing available to read it against — which would ask
/// for keys this collection does not bind.
#[test]
fn test_a_filtered_component_keeps_the_domain_it_binds() {
    check_collection_tile(
        "r = (n=1, xs=[y for y in [1, 2, 3] if y > 2]); r",
        Tile::record(
            [
                ("n".into(), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (
                    "xs".into(),
                    Tile::data_function(
                        Tile::Scalar(ColumnValue::UInts(vec![2])),
                        Box::new(Tile::Scalar(ColumnValue::Ints(vec![3]))),
                        Predicate::True,
                        BitSet::new(),
                    ),
                ),
            ]
            .into_iter()
            .collect(),
        ),
    );
}

/// A **filter** over a projected collection component, the shape a map over one
/// does not reach.
///
/// A filter plans as `iterate ▷ (𝑠 ≫ 𝑝) ▷ restrict ≫ 𝑠`, naming its source twice:
/// once inside the predicate and once as the composition stage that reads the
/// surviving domain. That second occurrence puts the projection in function
/// position with an input, where a map leaves it at the head with none, and
/// op-conversion's `Apply` arm answers the input by looking the collection up.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::record(
    "r = (n=1, xs=[1, 2, 3, 4]); sum([z for z in r.xs if z < 4])",
    Value::Int(6)
)]
#[case::tuple("t = ([1, 2, 3, 4], 1); sum([z for z in t.0 if z < 4])", Value::Int(6))]
#[case::filtered_component(
    "r = (n=1, xs=[y for y in [1, 2, 3, 4] if y > 1]); sum([z for z in r.xs if z < 4])",
    Value::Int(5)
)]
#[case::filter_and_map(
    "r = (n=1, xs=[1, 2, 3, 4]); sum([z * 2 for z in r.xs if z < 4])",
    Value::Int(12)
)]
#[case::nothing_survives(
    "r = (n=1, xs=[1, 2, 3]); sum([z for z in r.xs if z > 99])",
    Value::Int(0)
)]
#[case::everything_survives(
    "r = (n=1, xs=[1, 2, 3]); sum([z for z in r.xs if z > 0])",
    Value::Int(6)
)]
#[case::nested_projection(
    "r = (a=(b=[1, 2, 3, 4])); sum([z for z in r.a.b if z < 3])",
    Value::Int(3)
)]
// Two filters over one component: the projection is read at two different domains.
#[case::two_filters(
    "r = (n=1, xs=[1, 2, 3, 4]); sum([z for z in r.xs if z < 4]) + sum([w for w in r.xs if w > 2])",
    Value::Int(13)
)]
fn test_filter_over_a_projected_component(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A record built per element with a constant collection component: the component is the
/// same collection at every element, broadcast over the comprehension's rows.
#[test]
fn a_per_element_record_holding_a_list_literal() {
    check_scalar(
        "xs = [1, 2]; ys = [(a=l, b=[1, 2]) for l in xs]; sum([y.a * sum(y.b) for y in ys])",
        Value::Int(9),
    );
}

/// A record built per element whose collection component reads the element is refused at
/// lowering: a list literal's elements may not vary with the enclosing binder.
#[test]
#[should_panic(expected = "a list element must be a constant, but this one varies with `x`")]
fn a_per_element_record_holding_a_computed_list_is_refused() {
    run_pipeline("xs = [1, 2]; ys = [(a=x, b=[x, x]) for x in xs]; ys");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_collection_field("[sum([1 for h in req.headers]) for req in requests()]", vec![2])]
#[case::a_projected_collection(
    "[sum([1 for h in hs]) for hs in [req.headers for req in requests()]]", vec![2]
)]
#[case::beneath_two_levels(
    "[sum([1 for h in req.headers]) for outer in [0, 1] for req in requests()]", vec![2, 2]
)]
fn a_source_opens_collection_fields(#[case] code: &str, #[case] expected: Vec<i64>) {
    use cambra::interpreter::FuncBinding;
    let source = TestDataSource::new(
        "requests",
        Type::Record(vec![(
            "headers".into(),
            Type::list_of(Type::Base(BaseType::String)),
        )]),
        Extent::Record(HashMap::from([(
            "headers".into(),
            Extent::Function {
                domain: Box::new(Extent::Base(BaseType::UInt)),
                codomain: Box::new(Extent::Base(BaseType::String)),
            },
        )])),
    );
    let headers = Value::Function(
        (0..2)
            .map(|n| FuncBinding {
                input: Value::UInt(n),
                output: Value::String("header".into()),
            })
            .collect(),
    );
    let mut ctx = GlobalContext::default();
    ctx.register_source(source.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut runner = crate::it::serving::ProgramRunner::new(compiled);
    let _ = runner.run();
    source.write().unwrap().add_data(&[(
        Value::UInt(0),
        Value::Record(HashMap::from([("headers".into(), headers)])),
    )]);
    source.write().unwrap().set_yield_predicate(Predicate::True);
    let tile = runner.run();
    let Tile::DataFunction { codomain, .. } = tile else {
        panic!("expected request-keyed output")
    };
    assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(expected)));
}

/// A projection path through records that hold collections, `r.a.zs`, is one `SelectField` along
/// both fields: each is a tile of its own beneath the rows' keys
/// (`src/ccl/design/optimization.md`, "Adjacent projections merge into a path").
#[test]
fn a_path_through_records_holding_collections_is_one_select_field() {
    use cambra::interpreter::Consumer;
    use cambra::interpreter::operator_graph::GraphNode;
    let rows = "rows = [(a=(b=1, zs=[1, 2]), d=[5]), (a=(b=2, zs=[3, 4]), d=[6])]";
    let sums = "[sum(r.a.zs) for r in rows]";
    check_sink(
        &format!("{rows}\nout = test_sink()\nout << {sums}\n"),
        "[(): [3, 7]]",
    );
    let program = LoadedProgram::test(format!("{rows}\n{sums}"));
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let compiled = compile_program(&mut GlobalContext::default(), &program, consumer)
        .unwrap_or_render(&program);
    let selections = compiled
        .operator_graph
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                node,
                GraphNode::Operator {
                    kind: "SelectField",
                    ..
                }
            )
        })
        .count();
    assert_eq!(
        selections, 1,
        "`r.a.zs` selects both fields in one operator"
    );
}
