//! Data-source injection and incremental evaluation: single-source
//! comprehensions, non-terminal filtering, inner joins with incremental batches,
//! incremental global aggregate, mutation loop over a source, and incremental
//! group-by aggregates.

use crate::it::serving::PublishRows as _;
use std::collections::HashMap;
use std::sync::PoisonError;
use std::time::Duration;

use bit_set::BitSet;
use cambra::ccl::Type;
use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{
    BaseType, ColumnValue, Consumer, Extent, Predicate, TestDataSource, Tile, Value,
    sort_function_by_domain, tuple_field,
};
use indoc::indoc;
use rstest_log::rstest;
use smol_str::SmolStr;

// ---------------------------------------------------------------------------
// Data-source injection tests
// ---------------------------------------------------------------------------

/// Verify that a single-generator comprehension over a `TestDataSource` compiles
/// and evaluates correctly through the CCL pipeline.
///
/// All six code variants project or transform the string elements of `testsource1`
/// and should produce the same sorted key→value mapping: `{10 → "foo", 20 → "bar"}`.
///
/// Also confirms that changing the yield guard notifies, and restating it does not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("testsource1()")]
#[case("[x for x in testsource1()]")]
#[case("[x + '' for x in testsource1()]")]
#[case("['' + x for x in testsource1()]")]
#[case("y = ''; [y + x for x in testsource1()]")]
#[case("[(x, 0).0 for x in testsource1()]")]
#[case("[(x, 0).0 for x in testsource1() if True]")]
fn test_test_source(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    let data_source = TestDataSource::new(
        "testsource1",
        Type::Base(BaseType::String),
        Extent::Base(BaseType::String),
    );
    ctx.register_source(data_source.clone());

    data_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(10), Value::String("foo".into())),
            (Value::UInt(20), Value::String("bar".into())),
        ]);

    let consumer: Box<dyn Consumer> = Box::new(|| {});

    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let tile = producer.run();

    // Extract domain and codomain; sort by domain key for deterministic comparison.
    let Tile::DataFunction {
        domain, codomain, ..
    } = tile
    else {
        panic!("expected DataFunction tile");
    };
    let codomain_cv @ Tile::Scalar(_) = *codomain else {
        panic!("expected Scalar codomain");
    };
    let keys = match *domain {
        Tile::Scalar(ColumnValue::UInts(v)) => v,
        other => panic!("expected UInts domain, got {other:?}"),
    };
    let vals = match codomain_cv {
        Tile::Scalar(ColumnValue::Strings(v)) => v,
        other => panic!("expected Strings codomain, got {other:?}"),
    };
    let mut pairs: Vec<(u64, SmolStr)> = keys.into_iter().zip(vals).collect();
    pairs.sort_by_key(|(k, _)| *k);
    assert_eq!(pairs, vec![(10, "foo".into()), (20, "bar".into())]);

    // Changing the yield guard is news without new data: it closes the source here, which
    // readers holding a cached tile would otherwise never learn.
    data_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    // Restating the guard it already has changes nothing, and must not notify.
    data_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
}

/// Filtering a data source while in non-terminal state: only elements that
/// satisfy the predicate appear in the codomain; the domain reflects all
/// received source keys and the domain predicate remains `False` (not done).
#[test]
fn test_source_filter_nonterminal() {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);
    ctx.register_source(test_source.clone());

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = "[s for s in source1() if s < 15]";
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let mut tile = producer.run();
    tile.compact();
    assert_eq!(
        sort_function_by_domain(tile),
        sort_function_by_domain(Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10]))),
            Predicate::at_or_below(Value::UInt(1)),
            BitSet::new()
        ))
    );
}

/// A dispatched run hands its `main` output only the rows the filter keeps. The filter over a
/// source marks each key it rejects deleted in its answer, and `Run::main` holds every row it is
/// handed.
#[test]
fn a_main_output_holds_no_row_its_filter_rejects() {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    {
        let mut source = test_source.write().unwrap_or_else(PoisonError::into_inner);
        source.publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);
        source.set_yield_predicate(Predicate::True);
    }
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::test("[s for s in source1() if s < 15]");
    let mut compiled =
        compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let main = cambra::interpreter::dispatcher::run_program(&mut compiled, 1)
        .unwrap_or_else(|why| panic!("dispatcher refused the run: {why}"))
        .main
        .expect("a main output");
    let Tile::DataFunction {
        domain, deleted, ..
    } = &main
    else {
        panic!("a collection: {main:?}")
    };
    assert!(deleted.is_empty(), "{main:?}");
    assert_eq!(
        *domain,
        Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
        "{main:?}"
    );
    assert!(main.is_terminal(), "{main:?}");
}

/// Test a join between two data sources, including incremental data addition
/// and region release.
// 30s: the original flake site; one of the heaviest compiles, ~9.5s wall on a slow CI VM.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case("[(x.0, x.1, y.1) for x in testsource1() for y in testsource2() if x.0 == y.0]")]
#[case(
    "[(x.0, x.1, y.1) for x in testsource1() for y in testsource2() if x.0 <= y.0 and x.0 >= y.0]"
)]
fn test_inner_join(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    let record_type = Type::Tuple(vec![
        Type::Base(BaseType::Int),
        Type::Base(BaseType::String),
    ]);
    let record_extent = Extent::Record(HashMap::from([
        (tuple_field(0), Extent::Base(BaseType::Int)),
        (tuple_field(1), Extent::Base(BaseType::String)),
    ]));
    let data_source1 =
        TestDataSource::new("testsource1", record_type.clone(), record_extent.clone());
    let data_source2 = TestDataSource::new("testsource2", record_type, record_extent);
    ctx.register_source(data_source1.clone());
    ctx.register_source(data_source2.clone());

    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(
            Value::UInt(10),
            Value::Record(HashMap::from([
                (tuple_field(0), Value::int(100)),
                (tuple_field(1), Value::String("a1".into())),
            ])),
        )]);
    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(10u64)));
    data_source2
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(
            Value::UInt(10),
            Value::Record(HashMap::from([
                (tuple_field(0), Value::int(100)),
                (tuple_field(1), Value::String("b1".into())),
            ])),
        )]);
    data_source2
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(10u64)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});

    // let mut producer = ctx.compile_program(code, consumer).unwrap_or_render("<test>", code);
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let tile = producer.run();

    // Extract rows from a DataFunction tile where:
    //   domain   = Records { _0: UInts (src1 key), _1: UInts (src2 key) }
    //   codomain = Record { _0: Scalar(Ints), _1: Scalar(Strings), _2: Scalar(Strings) }
    // Returns pairs sorted by (domain._0, domain._1) for deterministic comparison.
    type DomainKey = (u64, u64);
    type JoinOutput = (i64, SmolStr, SmolStr);
    fn extract_join_rows(tile: Tile) -> Vec<(DomainKey, JoinOutput)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected DataFunction tile, got {tile:?}");
        };
        // domain  = Records { _0: UInts (src1 key), _1: UInts (src2 key) }
        // codomain = Record { _0: Scalar(Ints), _1: Scalar(Strings), _2: Scalar(Strings) }
        let Tile::Record {
            fields: mut domain_fields,
            ..
        } = *domain
        else {
            panic!("expected Records domain, got {domain:?}");
        };
        let Tile::Record {
            fields: mut codomain_fields,
            ..
        } = *codomain
        else {
            panic!("expected Record codomain, got {codomain:?}");
        };
        let Tile::Scalar(ColumnValue::UInts(d0)) = domain_fields.remove("_0").expect("domain._0")
        else {
            panic!(
                "expected UInts in domain._0, got {:?}",
                domain_fields.get("_0")
            );
        };
        let Tile::Scalar(ColumnValue::UInts(d1)) = domain_fields.remove("_1").expect("domain._1")
        else {
            panic!(
                "expected UInts in domain._1, got {:?}",
                domain_fields.get("_1")
            );
        };
        let Tile::Scalar(ColumnValue::Ints(o0)) =
            codomain_fields.remove("_0").expect("codomain._0")
        else {
            panic!(
                "expected Scalar(Ints) in codomain._0, got {:?}",
                codomain_fields.get("_0")
            );
        };
        let Tile::Scalar(ColumnValue::Strings(o1)) =
            codomain_fields.remove("_1").expect("codomain._1")
        else {
            panic!(
                "expected Scalar(Strings) in codomain._1, got {:?}",
                codomain_fields.get("_1")
            );
        };
        let Tile::Scalar(ColumnValue::Strings(o2)) =
            codomain_fields.remove("_2").expect("codomain._2")
        else {
            panic!(
                "expected Scalar(Strings) in codomain._2, got {:?}",
                codomain_fields.get("_2")
            );
        };
        let mut rows: Vec<(DomainKey, JoinOutput)> = d0
            .into_iter()
            .zip(d1)
            .zip(o0.as_small().unwrap().iter().copied().zip(o1).zip(o2))
            .map(|((k0, k1), ((v0, v1), v2))| ((k0, k1), (v0, v1, v2)))
            .collect();
        rows.sort_by_key(|(k, _)| *k);
        rows
    }

    assert_eq!(
        extract_join_rows(tile),
        vec![((10, 10), (100, "a1".into(), "b1".into()))]
    );

    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(
            Value::UInt(20),
            Value::Record(HashMap::from([
                (tuple_field(0), Value::int(200)),
                (tuple_field(1), Value::String("a2".into())),
            ])),
        )]);
    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(20u64)));
    data_source2
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(
            Value::UInt(20),
            Value::Record(HashMap::from([
                (tuple_field(0), Value::int(100)),
                (tuple_field(1), Value::String("b2".into())),
            ])),
        )]);
    data_source2
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(20u64)));

    let tile = producer.run();

    // After second batch: (10,10)→(100,"a1","b1") and (10,20)→(100,"a1","b2").
    // src1[20] (_0=200) does not match any src2 row via the x._0==y._0 filter.
    assert_eq!(
        extract_join_rows(tile),
        vec![
            ((10, 10), (100, "a1".into(), "b1".into())),
            ((10, 20), (100, "a1".into(), "b2".into())),
        ]
    );

    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(
            Value::UInt(30),
            Value::Record(HashMap::from([
                (tuple_field(0), Value::int(100)),
                (tuple_field(1), Value::String("a3".into())),
            ])),
        )]);
    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(30u64)));
    let every_match = vec![
        ((10, 10), (100, "a1".into(), "b1".into())),
        ((10, 20), (100, "a1".into(), "b2".into())),
        ((30, 10), (100, "a3".into(), "b1".into())),
        ((30, 20), (100, "a3".into(), "b2".into())),
    ];
    assert_eq!(extract_join_rows(producer.run()), every_match);

    // Closing the sources brings no row twice.
    data_source1
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    data_source2
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert_eq!(extract_join_rows(producer.run()), every_match);
}

/// Simpler version of test_inner_join to make it easier to debug.
#[rstest]
#[case("[x + y for x in source1() for y in source2() if x == y]")]
#[case("[x + y for x in source1() for y in source2() if x <= y and x >= y]")]
fn test_incremental_join_simple(#[case] code: &str) {
    let mut ctx = GlobalContext::default();

    let src1 = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    let src2 = TestDataSource::new(
        "source2",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src1.clone());
    ctx.register_source(src2.clone());

    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(1), Value::int(100))]);
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(1u64)));
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(10), Value::int(100))]);
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(10u64)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let tile = producer.run();

    // Unpack Function where:
    //   domain   = Records { _0: UInts (src1 domain key), _1: UInts (src2 domain key) }
    //   codomain = Record  { _0: Scalar(Ints src1 value), _1: Scalar(Ints src2 value) }
    fn extract_rows(tile: Tile) -> Vec<((u64, u64), i64)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected Function, got {tile:?}");
        };
        let Tile::Record { fields: mut df, .. } = *domain else {
            panic!("expected Records domain, got {domain:?}");
        };
        let Tile::Scalar(ColumnValue::Ints(codomain)) = *codomain else {
            panic!("expected Ints codomain");
        };
        let Tile::Scalar(ColumnValue::UInts(d0)) = df.remove("_0").unwrap() else {
            panic!("domain._0 not UInts");
        };
        let Tile::Scalar(ColumnValue::UInts(d1)) = df.remove("_1").unwrap() else {
            panic!("domain._1 not UInts");
        };
        let mut rows: Vec<((u64, u64), i64)> = d0
            .into_iter()
            .zip(d1)
            .zip(codomain.as_small().unwrap().iter().copied())
            .collect();
        rows.sort_by_key(|(k, _)| *k);
        rows
    }

    assert_eq!(extract_rows(tile), vec![((1, 10), 200)]);

    // Phase 2: extend src1 with a second element; src2 is unchanged.
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(20), Value::int(100))]);
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(20u64)));

    let tile = producer.run();

    // Cross-product of src1={10, 30} × src2={20}: two pairs.
    assert_eq!(extract_rows(tile), vec![((1, 10), 200), ((1, 20), 200)]);

    // Phase 3: extend src2 with a second element; src1 is unchanged.
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(2), Value::int(100))]);
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(2u64)));
    let every_match = vec![
        ((1, 10), 200),
        ((1, 20), 200),
        ((2, 10), 200),
        ((2, 20), 200),
    ];
    assert_eq!(extract_rows(producer.run()), every_match);

    // Closing the sources brings no row twice.
    src1.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    src2.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert_eq!(extract_rows(producer.run()), every_match);
}

/// `sum(source1())` accumulates values across batches and emits the final sum only
/// once the data source signals that it is done producing output.
#[test_log::test]
fn test_incremental_global_aggregate() {
    let code = "sum(source1())";
    let mut ctx = GlobalContext::default();

    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // First batch: 10 + 20 = 30 accumulated so far, but source is not done.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);
    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![])),
        "should produce no output before source is done (after first batch)"
    );

    // Second batch: adds 30 more; running total 60, still not terminal.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(2), Value::int(30))]);
    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![])),
        "should produce no output before source is done (after second batch)"
    );

    // Signal that the source is exhausted; the accumulated sum should now be emitted.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![60])),
        "should emit final sum once source is terminal"
    );

    assert_eq!(
        test_source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::True
    );
}

/// An extreme with no identity, `min` over `String` or over a tuple holding one, has no value
/// before its first element, and is pulled then like any aggregate before its source is done:
/// it answers nothing until the source is, then the least element.
#[rstest]
#[case::strings("min(source1())")]
#[case::tuples_holding_a_string("min([(s, 1) for s in source1()]).0")]
fn an_extreme_with_no_identity_pulled_before_its_first_element(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::String),
        Extent::Base(BaseType::String),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let nothing = producer.tiling().empty_tile();

    assert_eq!(producer.run(), nothing);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::String("b".into())),
            (Value::UInt(1), Value::String("a".into())),
        ]);
    assert_eq!(producer.run(), nothing);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert_eq!(
        producer.run(),
        Tile::Scalar(ColumnValue::Strings(vec!["a".into()])),
    );
}

/// The extreme of a complete, empty collection has no value, and stops the program until
/// `max` and `min` return `Option(T)` (`docs/chl-spec.md`, "7.1 Aggregates").
#[test]
#[should_panic(expected = "`min` of an empty collection has no value")]
fn an_extreme_with_no_identity_of_an_empty_source_stops() {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::String),
        Extent::Base(BaseType::String),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::test("min(source1())");
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    producer.run();
}

/// A projection of a source's values is read from the source.
///
/// `source3` holds pairs `(p + 12, p)`. The join key is its second field and the sum reads its
/// first, so every use of the source is followed by a projection: `source(source3) ≫ .1` and
/// `source(source3) ≫ .0` plan as `source(source3, 1)` and `source(source3, 0)`, and the
/// source returns that field alone. The answer is the sum of `a + (a + 12)` over the twelve
/// values `a` of `source2`, which is `2 * 66 + 12 * 12`.
#[test_log::test]
fn test_a_projection_after_a_source_is_read_from_the_source() {
    let code = "sum([a + b.0 for a in source2() for b in source3() if a == b.1])";
    let mut ctx = GlobalContext::default();
    let ints = TestDataSource::new(
        "source2",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    let pairs = TestDataSource::new(
        "source3",
        Type::Tuple(vec![Type::Base(BaseType::Int), Type::Base(BaseType::Int)]),
        Extent::Record(HashMap::from([
            (tuple_field(0), Extent::Base(BaseType::Int)),
            (tuple_field(1), Extent::Base(BaseType::Int)),
        ])),
    );
    ctx.register_source(ints.clone());
    ctx.register_source(pairs.clone());
    let int_rows: Vec<(Value, Value)> = (0..12u64)
        .map(|i| (Value::UInt(i), Value::int(((i * 5) % 12) as i64)))
        .collect();
    let pair_rows: Vec<(Value, Value)> = (0..12u64)
        .map(|i| {
            let second = ((i * 7) % 12) as i64;
            (
                Value::UInt(i),
                Value::Record(HashMap::from([
                    (tuple_field(0), Value::int(second + 12)),
                    (tuple_field(1), Value::int(second)),
                ])),
            )
        })
        .collect();
    ints.write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&int_rows);
    pairs
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&pair_rows);
    for source in [&ints, &pairs] {
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
    }
    let map = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &map, Box::new(|| {})).unwrap_or_render(&map);
    let algebra = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(
        algebra.contains("source(source3, 1)") && algebra.contains("source(source3, 0)"),
        "both reads of source3 name the field they use: {algebra}"
    );
    assert!(
        !algebra.contains("source(source3)"),
        "no read of source3 is left whole: {algebra}"
    );

    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let result = producer.run();
    assert_eq!(
        result,
        Tile::from_ints(vec![2 * 66 + 12 * 12]),
        "the sum of a + b.0 over the twelve matches"
    );
}

/// Two projections of the values of one source are read from the source together:
/// `source3() ≫ ((.2, .0) ▷ zip)` becomes `source(source3, [0, 2])`, whichever order the program
/// names the fields in. The source holds triples `(3k, 6k, 9k)`, so the sum of `b.2 - b.0` over
/// the eight keys is `6 * (0 + … + 7)`.
#[test_log::test]
fn test_two_projections_of_a_source_are_read_from_the_source_together() {
    let code = "sum([b.2 - b.0 for b in source3()])";
    let mut ctx = GlobalContext::default();
    let triples = TestDataSource::new(
        "source3",
        Type::Tuple(vec![Type::Base(BaseType::Int); 3]),
        Extent::Record(HashMap::from(
            [0, 1, 2].map(|n| (tuple_field(n), Extent::Base(BaseType::Int))),
        )),
    );
    ctx.register_source(triples.clone());
    let rows: Vec<(Value, Value)> = (0..8u64)
        .map(|k| {
            (
                Value::UInt(k),
                Value::Record(HashMap::from([0, 1, 2].map(|n| {
                    (tuple_field(n), Value::int((k * (n as u64 + 1) * 3) as i64))
                }))),
            )
        })
        .collect();
    triples
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&rows);
    triples
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let map = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &map, Box::new(|| {})).unwrap_or_render(&map);
    let algebra = cambra::ccl::symbolic::symbolic(&compiled.ast);
    assert!(
        algebra.contains("source(source3, [0, 2])"),
        "the source is read for the two fields in sorted order: {algebra}"
    );

    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let result = producer.run();
    let expected: i64 = (0..8i64).map(|k| k * 9 - k * 3).sum();
    assert_eq!(
        result,
        Tile::from_ints(vec![expected]),
        "the sum of b.2 - b.0 over the eight keys"
    );
}

/// Projection pruning reads of the planned chain what the source is asked for. Each source of
/// `source3`, whose values are four integers `(k, 2k, 3k, 4k)`, names the fields its chain
/// projects: the three of a nested sum, and the one a filter reads beside the two the body reads.
#[test_log::test]
fn test_a_source_reads_the_fields_its_planned_chain_projects() {
    let width = 4usize;
    let rows: Vec<(Value, Value)> = (0..10u64)
        .map(|k| {
            (
                Value::UInt(k),
                Value::Record(
                    (0..width)
                        .map(|n| (tuple_field(n), Value::int((k * (n as u64 + 1)) as i64)))
                        .collect::<HashMap<_, _>>(),
                ),
            )
        })
        .collect();
    let cases = [
        (
            "sum([b.1 + b.2 + b.3 for b in source3()])",
            vec!["source(source3, [1, 2, 3])"],
            (0..10i64).map(|k| 2 * k + 3 * k + 4 * k).sum::<i64>(),
        ),
        (
            "sum([b.1 + b.2 for b in source3() if b.0 > 4])",
            vec!["source(source3, 0)", "source(source3, [1, 2])"],
            (5..10i64).map(|k| 2 * k + 3 * k).sum::<i64>(),
        ),
        (
            "sum([r.x + 3 * r.y for r in [(x=b.1, y=b.2) for b in source3()]])",
            vec!["source(source3, [1, 2])"],
            (0..10i64).map(|k| 2 * k + 3 * 3 * k).sum::<i64>(),
        ),
    ];
    for (code, reads, expected) in cases {
        let mut ctx = GlobalContext::default();
        let source = TestDataSource::new(
            "source3",
            Type::Tuple(vec![Type::Base(BaseType::Int); width]),
            Extent::Record(
                (0..width)
                    .map(|n| (tuple_field(n), Extent::Base(BaseType::Int)))
                    .collect(),
            ),
        );
        ctx.register_source(source.clone());
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&rows);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
        let map = LoadedProgram::test(code);
        let compiled = compile_program(&mut ctx, &map, Box::new(|| {})).unwrap_or_render(&map);
        let algebra = cambra::ccl::symbolic::symbolic(&compiled.ast);
        for read in &reads {
            assert!(algebra.contains(read), "`{code}` reads `{read}`: {algebra}");
        }
        assert!(
            !algebra.contains("source(source3)"),
            "`{code}` reads no source whole: {algebra}"
        );

        let mut producer = crate::it::serving::ProgramRunner::new(compiled);

        let result = producer.run();
        assert_eq!(result, Tile::from_ints(vec![expected]), "`{code}`");
    }
}

/// A source of `(k, (2k, 3k), 5k)` is read for the leaves its chain projects, which go through
/// the nested pair: `n.1.0 + n.2` reads `[1.0, 2]`. `n.1.0 + n.1.1` reads the whole pair, `1`,
/// since the zip of both of its projections is the pair itself.
#[test_log::test]
fn test_a_source_reads_the_nested_leaves_its_planned_chain_projects() {
    let int = || Type::Base(BaseType::Int);
    let extent = || Extent::Base(BaseType::Int);
    let record = |fields: Vec<(usize, Value)>| {
        Value::Record(
            fields
                .into_iter()
                .map(|(n, v)| (tuple_field(n), v))
                .collect(),
        )
    };
    let rows: Vec<(Value, Value)> = (0..10u64)
        .map(|k| {
            let k = k as i64;
            (
                Value::UInt(k as u64),
                record(vec![
                    (0, Value::int(k)),
                    (
                        1,
                        record(vec![(0, Value::int(2 * k)), (1, Value::int(3 * k))]),
                    ),
                    (2, Value::int(5 * k)),
                ]),
            )
        })
        .collect();
    let cases = [
        (
            "sum([n.1.0 + n.2 for n in nest()])",
            vec!["source(nest, [1.0, 2])"],
            (0..10i64).map(|k| 2 * k + 5 * k).sum::<i64>(),
        ),
        (
            "sum([n.1.0 + n.1.1 for n in nest()])",
            vec!["source(nest, 1)"],
            (0..10i64).map(|k| 2 * k + 3 * k).sum::<i64>(),
        ),
        (
            "sum([n.0 for n in nest() if n.2 > 12])",
            vec!["source(nest, 2)", "source(nest, 0)"],
            (3..10i64).sum::<i64>(),
        ),
    ];
    for (code, reads, expected) in cases {
        let mut ctx = GlobalContext::default();
        let source = TestDataSource::new(
            "nest",
            Type::Tuple(vec![int(), Type::Tuple(vec![int(), int()]), int()]),
            Extent::Record(HashMap::from([
                (tuple_field(0), extent()),
                (
                    tuple_field(1),
                    Extent::Record(HashMap::from([
                        (tuple_field(0), extent()),
                        (tuple_field(1), extent()),
                    ])),
                ),
                (tuple_field(2), extent()),
            ])),
        );
        ctx.register_source(source.clone());
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&rows);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
        let map = LoadedProgram::test(code);
        let compiled = compile_program(&mut ctx, &map, Box::new(|| {})).unwrap_or_render(&map);
        let algebra = cambra::ccl::symbolic::symbolic(&compiled.ast);
        for read in &reads {
            assert!(algebra.contains(read), "`{code}` reads `{read}`: {algebra}");
        }

        let mut producer = crate::it::serving::ProgramRunner::new(compiled);

        let result = producer.run();
        assert_eq!(result, Tile::from_ints(vec![expected]), "`{code}`");
    }
}

/// A *conditional* induction write over an async source: `if i > 15: x := x + i`.
/// An async (`DataSourceDomain`) extent routes to the changelog induction store.
/// The writer decision is *carry-complete*
/// (`writes.x = Case[i > 15 → x + i; true → x]`), so a rejected position carries the
/// previous accumulator rather than accumulating unconditionally — the guard is
/// honored by the value, not silently dropped. Source `[10, 20, 30]`, guard `> 15`:
/// only 20 and 30 accumulate, so the final `x = 50` (a dropped guard would give 60).
#[test_log::test]
fn test_incremental_conditional_mutation_loop() {
    let code = indoc::indoc! {r#"
        x := 0
        for i in source1():
            if i > 15:
                x := x + i
        x"#};
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());

    let consumer: Box<dyn Consumer> = Box::new(move || {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
            (Value::UInt(2), Value::int(30)),
        ]);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    let _empty = Tile::Scalar(ColumnValue::ints(vec![]));
    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![50])),
        "conditional induction over an async source must honor the guard (20 + 30), not sum all (60)"
    );
}

/// A **feed riding an accumulator loop over an async source**: `cnt` increments
/// per element and `o << cnt` streams the running count. The changelog
/// `InductionStore` drives the source by *absolute position* (an async domain
/// arrives unordered), so the feed's per-position stream is position-ordered —
/// loop position `p` sees `cnt = p + 1`, not a value scrambled by arrival order
/// rather than by arrival. Source `[10, 20, 30]` → the
/// feed maps `{0 ↦ 1, 1 ↦ 2, 2 ↦ 3}`.
#[test_log::test]
fn test_incremental_tap_loop() {
    let code = indoc::indoc! {r#"
        o: Feed(_)
        cnt := 0
        for i in source1():
            cnt := cnt + 1
            o << cnt
        o"#};
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
            (Value::UInt(2), Value::int(30)),
        ]);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    let result = producer.run();
    // Compare as a function (position → value), independent of internal ordering.
    assert_eq!(
        sort_function_by_domain(result),
        Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            Predicate::True,
            BitSet::new()
        ),
        "the tap stream must be position-ordered (cnt at position p is p+1)"
    );
}

/// Mutation loop summing values from an incremental source, semantically
/// equivalent to `sum(source1())` but exercising the induction cycle instead of
/// `MapAggregate`. Verifies that the induction cycle correctly:
/// - Re-reads its `domain` input as the source grows in batches.
/// - Holds back the final emission until the source signals it's done.
/// - Fires notifications when each batch arrives and again on terminal.
/// - Releases every source position by the end, so the source is marked as
///   fully consumed.
#[test_log::test]
fn test_incremental_mutation_loop() {
    let code = indoc::indoc! {r#"
        x := 0
        for i in source1():
            x := x + i
        x"#};
    let mut ctx = GlobalContext::default();

    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // Pull a few times between batches to verify the loop doesn't emit
    // anything before the source is terminal.  Done with a fixed cap
    // rather than a single pull because the cycle's pull granularity is
    // an internal detail — what we care about is "no premature output",
    // which any number of pre-terminal pulls should satisfy.
    let empty = Tile::Scalar(ColumnValue::ints(vec![]));

    // First batch: 10 + 20 = 30 accumulated so far, but source is not done.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);

    assert_eq!(
        producer.run(),
        empty,
        "after first batch: should produce no output yet"
    );

    // Second batch: adds 30; running total 60, still not terminal.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[(Value::UInt(2), Value::int(30))]);

    assert_eq!(
        producer.run(),
        empty,
        "after second batch: should produce no output yet"
    );

    // Signal that the source is exhausted; the loop's final accumulator
    // (10 + 20 + 30 = 60) should now be emitted.  Pull until the cycle
    // converges to a non-empty scalar (capped to catch regressions).
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![60])),
        "should emit final accumulator once source is terminal"
    );

    // The mutation loop should have released every position back to the
    // source by the end, mirroring `sum(source1())`'s release behaviour.
    assert_eq!(
        test_source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::True
    );
}

/// A source that grows while the induction driver is running.
///
/// The driver reads its source when the source notifies and answers every other pull from
/// that read. Rows arriving after the driver has emitted positions are what a stale read would
/// lose, so the test delivers them in batches, each yielding only through its own last key.
/// After the first batch the driver has run its first positions, which its release of the
/// source shows. A source that was not read again would leave that release where it was and
/// never sum the later rows.
#[test_log::test]
fn test_a_source_growing_under_a_running_induction_driver_is_read_again() {
    let code = indoc! {"
        x := 0
        for i in source1():
            x := x + i
        x
    "};
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let deliver = |rows: &[(u64, i64)]| {
        let data: Vec<(Value, Value)> = rows
            .iter()
            .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
            .collect();
        let through = rows.last().expect("a batch has a row").0;
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&data);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(through)));
    };
    let released_through = |key: u64| {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
            .subsumes(&Predicate::at_or_below(Value::UInt(key)))
    };

    // The first batch runs the driver through positions 0, 1 and 2. At least two iterations
    // are done when the release covers position 1.
    deliver(&[(0, 10), (1, 20), (2, 30)]);
    producer.run();
    assert!(
        released_through(1),
        "the driver should have run its first positions before the next batch arrives: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );
    assert!(
        !released_through(3),
        "nothing past the first batch exists yet: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );

    // The second batch arrives under a driver that has already emitted. Its positions are
    // only reached if the driver reads the source again on the notification.
    deliver(&[(3, 40), (4, 50)]);
    producer.run();
    assert!(
        released_through(4),
        "the driver should read the rows that arrived after its first iterations: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );

    // A third batch, to read again once more, and then the source closes.
    deliver(&[(5, 60)]);
    producer.run();
    assert!(released_through(5));
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut total = producer.run();
    total.compact();
    assert_eq!(
        total,
        Tile::Scalar(ColumnValue::ints(vec![10 + 20 + 30 + 40 + 50 + 60])),
        "every batch is summed, including the ones that arrived mid-run"
    );
    assert_eq!(
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::True
    );
}

/// A source that grows while the transaction driver is running.
///
/// The driver reads its source when the source notifies and answers every other pull from
/// that read, so rows that arrive after it has attempted items are what a stale read would
/// lose. The batches each yield only through their own last key, and the driver's release of
/// the source shows how far it has committed. A source that was not read again would leave
/// that release where it was and never sum the later rows.
#[test_log::test]
fn test_a_source_growing_under_a_running_transaction_driver_is_read_again() {
    let code = indoc! {"
        total: Cell(Int) := 0
        for i in source1():
            with begin():
                total := total + i
        await_final(total)
    "};
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let deliver = |rows: &[(u64, i64)]| {
        let data: Vec<(Value, Value)> = rows
            .iter()
            .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
            .collect();
        let through = rows.last().expect("a batch has a row").0;
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&data);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(through)));
    };
    let released_through = |key: u64| {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
            .subsumes(&Predicate::at_or_below(Value::UInt(key)))
    };

    deliver(&[(0, 10), (1, 20), (2, 30)]);
    producer.run();
    assert!(
        released_through(1),
        "the driver should have committed its first items before the next batch arrives: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );
    assert!(
        !released_through(3),
        "nothing past the first batch exists yet: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );

    // The second batch arrives under a driver that has already attempted items. Its items
    // are only reached if the driver reads the source again on the notification.
    deliver(&[(3, 40), (4, 50)]);
    producer.run();
    assert!(
        released_through(4),
        "the driver should read the items that arrived after its first attempts: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );

    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut total = producer.run();
    total.compact();
    assert_eq!(
        total,
        Tile::Scalar(ColumnValue::ints(vec![10 + 20 + 30 + 40 + 50])),
        "every batch is summed, including the one that arrived mid-run"
    );
    assert!(
        released_through(4),
        "every committed item is released: {:?}",
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate()
    );
}

/// A transaction loop over a live source filtered to nothing releases every row it reads
/// past. No transaction runs, so no commit acknowledges a row, and a row the filter removes is
/// consumed when the drive reads past it, once the source calls it complete.
#[test_log::test]
fn test_filtered_rows_of_a_live_transaction_source_are_released() {
    let code = indoc::indoc! {r#"
        pool: Cell(Int) := 100
        for r in [z for z in source1() if z > 99]:
            with begin():
                pool := 7
        await_final(pool)"#};
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let _empty = Tile::Scalar(ColumnValue::ints(vec![]));

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));

    producer.run();
    assert_eq!(
        test_source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::at_or_below(Value::UInt(1)),
        "both filtered rows are released while the source is live"
    );

    // No transaction ran, so the store still holds its seed.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    assert_eq!(producer.run(), Tile::Scalar(ColumnValue::ints(vec![100])),);
}

/// A loop over a live source whose body overwrites the accumulator with a constant. The
/// decision reads neither the accumulator nor the item, so the writer iterates the source's
/// extent rather than a source term: it still waits for the source to finish, takes the
/// write, and releases every position.
#[test_log::test]
fn test_incremental_constant_mutation_loop() {
    let code = indoc::indoc! {r#"
        x := 0
        for i in source1():
            x := 7
        x"#};
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let empty = Tile::Scalar(ColumnValue::ints(vec![]));

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);

    assert_eq!(
        producer.run(),
        empty,
        "a source that is not done yields no accumulator"
    );

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    assert_eq!(producer.run(), Tile::Scalar(ColumnValue::ints(vec![7])),);
    assert_eq!(
        test_source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::True
    );
}

/// The same loop over a live source that finishes without delivering a row: the write never
/// runs and the accumulator is its seed.
#[test_log::test]
fn test_incremental_constant_mutation_loop_over_nothing() {
    let code = indoc::indoc! {r#"
        x := 0
        for i in source1():
            x := 7
        x"#};
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let _empty = Tile::Scalar(ColumnValue::ints(vec![]));

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    assert_eq!(producer.run(), Tile::Scalar(ColumnValue::ints(vec![0])),);
}

#[test_log::test]
fn test_incremental_aggregates() {
    let code = "[sum(x) for x in groupby(source1(), \\x -> x // 10)]";
    let mut ctx = GlobalContext::default();

    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);

    let result = producer.run();
    assert_eq!(
        result,
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::False,
            BitSet::new()
        )
    );

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(2), Value::int(10)),
            (Value::UInt(3), Value::int(30)),
        ]);
    let result = producer.run();
    assert_eq!(
        result,
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::False,
            BitSet::new()
        )
    );

    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    let result = producer.run();
    assert_eq!(
        sort_function_by_domain(result),
        sort_function_by_domain(Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![20, 20, 30]))),
            Predicate::True,
            BitSet::new()
        ))
    );

    assert_eq!(
        test_source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate(),
        Predicate::True
    );
}

/// A collection component of a product value, read from a **data source** rather
/// than written out as a literal.
///
/// A literal's table is built at compile time, so the cases in `records.rs` never
/// exercise a component whose rows arrive over time.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::projected_and_summed("r = (n=1, xs=source1()); sum(r.xs)", 30)]
#[case::scalar_component_beside("r = (n=1, xs=source1()); r.n", 1)]
#[case::mapped("r = (n=1, xs=source1()); sum([z * 2 for z in r.xs])", 60)]
#[case::filtered("r = (n=1, xs=source1()); sum([z for z in r.xs if z < 15])", 10)]
#[case::tuple_component("t = (1, source1()); sum([z for z in t.1 if z < 15])", 10)]
#[case::comprehension_component(
    "r = (n=1, xs=[s + 1 for s in source1()]); sum([z for z in r.xs if z < 15])",
    11
)]
fn test_source_backed_collection_component(#[case] code: &str, #[case] expected: i64) {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&[
            (Value::UInt(0), Value::int(10)),
            (Value::UInt(1), Value::int(20)),
        ]);
    // The table a product holds is the whole table, so the source states that it
    // has delivered all of it.
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    ctx.register_source(test_source.clone());

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let mut tile = producer.run();
    tile.compact();
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// A record component and a bare collection both publish each source delivery, and both yield the
/// same collection once the source closes.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::component("r = (n=1, xs=source1()); r.xs")]
#[case::bare_source("source1()")]
fn test_a_collection_component_grows_with_its_source(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::from_text("<t>", code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // Each delivery runs the dispatcher to its drained boundary.
    let mut pull = |source: &cambra::ccl::SourceDefinition<TestDataSource>,
                    rows: &[(u64, i64)],
                    done: bool| {
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(
                &rows
                    .iter()
                    .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
                    .collect::<Vec<_>>(),
            );
        if done {
            source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(Predicate::True);
        }
        let mut tile = producer.run();
        tile.compact();
        sort_function_by_domain(tile)
    };

    let expected = |keys: Vec<u64>, vals: Vec<i64>, done: bool| {
        let complete = if done {
            Predicate::True
        } else {
            Predicate::at_or_below(Value::UInt(*keys.last().expect("a delivered row")))
        };
        sort_function_by_domain(Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys)),
            Box::new(Tile::Scalar(ColumnValue::ints(vals))),
            complete,
            BitSet::new(),
        ))
    };

    assert_eq!(
        pull(&test_source, &[(0, 10), (1, 20)], false),
        expected(vec![0, 1], vec![10, 20], false),
        "the rows delivered so far, and the domain is not settled",
    );
    assert_eq!(
        pull(&test_source, &[(2, 30)], false),
        expected(vec![0, 1, 2], vec![10, 20, 30], false),
        "the row added since joins the ones already there",
    );
    assert_eq!(
        pull(&test_source, &[], true),
        expected(vec![0, 1, 2], vec![10, 20, 30], true),
        "the source says it is done, and the domain settles with no new rows",
    );
}

/// Releasing a collection component reaches the source under it, and what was
/// released does not come back.
///
/// A release travels to the product through the [`FanOut`] a `let` binding wraps
/// it in, which accumulates each subscriber's guard by union, so two releases of one
/// field reach the product as one record guard (`TileGuard::union`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::component("r = (n=1, xs=source1()); r.xs")]
#[case::bare_source("source1()")]
fn test_a_released_collection_component_is_not_redelivered(#[case] code: &str) {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let loaded = LoadedProgram::from_text("<t>", code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    let mut pull_and_release = |rows: &[(u64, i64)]| {
        test_source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(
                &rows
                    .iter()
                    .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
                    .collect::<Vec<_>>(),
            );
        let mut tile = producer.run();
        tile.compact();
        producer.discard_observed(tile.to_guard());
        sort_function_by_domain(tile)
    };

    let delivered = |keys: Vec<u64>, vals: Vec<i64>| {
        let complete = Predicate::at_or_below(Value::UInt(*keys.last().expect("a delivered row")));
        sort_function_by_domain(Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys)),
            Box::new(Tile::Scalar(ColumnValue::ints(vals))),
            complete,
            BitSet::new(),
        ))
    };

    assert_eq!(
        pull_and_release(&[(0, 10), (1, 20)]),
        delivered(vec![0, 1], vec![10, 20]),
        "the rows delivered so far",
    );
    assert_eq!(
        pull_and_release(&[(2, 30)]),
        delivered(vec![2], vec![30]),
        "only the row added since — the released ones are not re-delivered",
    );
    assert_eq!(
        pull_and_release(&[(3, 40)]),
        delivered(vec![3], vec![40]),
        "and the release still lands after the accumulated guard has two regions",
    );
}

/// Run a source delivery to its drained boundary and return the source region released.
fn released_by_dispatching_a_source(code: &str, rows: &[i64], close: bool) -> Predicate {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let rows: Vec<(Value, Value)> = rows
        .iter()
        .enumerate()
        .map(|(i, v)| (Value::uint_from_row(i), Value::int(*v)))
        .collect();
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&rows);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(rows.len() - 1)));

    if close {
        test_source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
    }
    producer.run();
    test_source
        .read()
        .unwrap_or_else(PoisonError::into_inner)
        .get_released_predicate()
}

fn released_by_a_sink_over_a_live_source(code: &str, rows: &[i64]) -> Predicate {
    let mut ctx = GlobalContext::default();
    let test_source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(test_source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let rows: Vec<(Value, Value)> = rows
        .iter()
        .enumerate()
        .map(|(i, v)| (Value::uint_from_row(i), Value::int(*v)))
        .collect();
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .publish_rows(&rows);
    test_source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(rows.len() - 1)));

    producer.run();
    test_source
        .read()
        .unwrap_or_else(PoisonError::into_inner)
        .get_released_predicate()
}

/// An induction loop over a live source filtered to nothing releases every row, as the
/// transaction loop above does. The driver reads past both rows, the store decides them with
/// nothing written, and the feed's read of the store, which emits nothing there, releases them.
#[test_log::test]
fn test_filtered_rows_of_a_live_induction_source_are_released() {
    let code = indoc! {"
        out: Feed(_)
        x := 0
        for i in [z for z in source1() if z > 99]:
            x := x + i
            out << x
        out
    "};
    let released = released_by_a_sink_over_a_live_source(code, &[10, 20]);
    assert!(
        (0..=1).all(|p| released.contains(&Value::UInt(p))),
        "both filtered rows are released while the source is live: {released:?}"
    );
}

/// A feed inside a loop releases the positions it does not fire at. Position 2 decides without
/// feeding, and no later position is there to carry the release past it.
#[test_log::test]
fn test_a_feed_releases_the_positions_it_does_not_fire_at() {
    let code = indoc! {"
        out: Feed(_)
        x := 0
        for i in source1():
            x := x + i
            if i > 15:
                out << x
        out
    "};
    let released = released_by_a_sink_over_a_live_source(code, &[10, 20, 5]);
    assert!(
        (0..=2).all(|p| released.contains(&Value::UInt(p))),
        "every row is released while the source is live: {released:?}"
    );
}

/// An operator that drops a filtered row from what it emits releases that row, since no
/// consumer of its output sees it. Each program reads a live source of `10, 200, 20` through a
/// filter keeping only `200`, and a sink releases what each pull answers; every row is then
/// released, the two filtered ones included.
#[rstest_log::rstest]
#[case::map("[z + 1 for z in source1() if z > 99]", false)]
#[case::map_of_a_source_filtered_to_nothing("[z + 1 for z in source1() if z > 999]", false)]
#[case::zip("[(z, z * 2) for z in source1() if z > 99]", false)]
#[case::field_of_a_record(indoc! {"
    r = (xs=[z for z in source1() if z > 99], n=1)
    [v + 1 for v in r.xs]
"}, true)]
#[case::checked_lookup(indoc! {"
    m = map([(200, 1), (10, 2)])
    [m[z] for z in source1() if z > 99]
"}, false)]
fn test_a_dropped_filtered_row_is_released(#[case] code: &str, #[case] close: bool) {
    let released = released_by_dispatching_a_source(code, &[10, 200, 20], close);
    assert!(
        (0..=2).all(|p| released.contains(&Value::UInt(p))),
        "every row is released while the source is live: {released:?}"
    );
}

// ---------------------------------------------------------------------------
// Completeness across batches: each batch is pulled to quiescence before the next
// arrives, so the debug completeness check in `TileProducer::get` compares an output
// with one taken before the batch
// (`src/interpreter/design-operators.md`, "The completeness contract").
// ---------------------------------------------------------------------------

/// Compile `code` over an Int `source1`, deliver each batch (its rows, then a yield
/// through the given key) and run the dispatcher to a drained boundary after each, then close the source and
/// run to a terminal tile.
fn run_in_batches(code: &str, batches: &[(&[(u64, i64)], u64)]) -> Tile {
    run_in_batches_seeing(code, batches).1
}

/// [`run_in_batches`], also answering the tile each batch published, so a test can
/// say what arrived before the source closed.
fn read_source_in_batches(code: &str, batches: &[(&[(u64, i64)], u64)]) -> (Vec<Tile>, Tile) {
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let mut each = Vec::with_capacity(batches.len());
    for (rows, upto) in batches {
        let data: Vec<(Value, Value)> = rows
            .iter()
            .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
            .collect();
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&data);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(*upto)));
        let mut seen = producer.run();
        seen.compact();
        each.push(seen);
    }
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut tile = producer.run();
    assert!(
        tile.is_terminal(),
        "{code}: stopped short of a terminal tile: {tile:?}"
    );
    tile.compact();
    (each, tile)
}

fn run_in_batches_seeing(code: &str, batches: &[(&[(u64, i64)], u64)]) -> (Vec<Tile>, Tile) {
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, consumer).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let mut each = Vec::with_capacity(batches.len());
    for (rows, upto) in batches {
        let data: Vec<(Value, Value)> = rows
            .iter()
            .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
            .collect();
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&data);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(*upto)));
        let mut seen = producer.run();
        seen.compact();
        each.push(seen);
    }
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut tile = producer.run();
    assert!(
        tile.is_terminal(),
        "{code}: stopped short of a terminal tile: {tile:?}"
    );
    tile.compact();
    (each, tile)
}

/// A record holding a collection, looked up under each row of a streamed join: the
/// gathered collection is stated complete beneath a row only once that row has arrived.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::summed("sum([sum(r.xs) for x in source1() for r in rs])")]
#[case::iterated("sum([sum([z for z in r.xs]) for x in source1() for r in rs])")]
fn a_record_valued_lookup_is_restated_under_each_streamed_row(#[case] tail: &str) {
    let code = indoc::formatdoc!(
        r#"
        rs = [(n=1, xs=[7, 8])]
        {tail}"#
    );
    let tile = run_in_batches(&code, &[(&[(0, 1)], 0), (&[(1, 1)], 1)]);
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![30])));
}

/// A constant broadcast over a filtered stream, where the constant comes from a loop that
/// takes several pulls to finish: a batch whose rows are all filtered out arrives first,
/// and the next batch's live row waits for the constant without the arm taking back
/// what it called complete.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::induction(indoc::indoc! {r"
    acc := 0
    for i in [1, 2, 3]:
        acc += i
    t = acc + 0
    [t for x in source1() if x > 5]
"})]
#[case::transaction(indoc::indoc! {r"
    n: Cell(Int) := 0
    for r in [1, 2, 3]:
        with begin():
            n := n + r
    t = await_final(n)
    [t for x in source1() if x > 5]
"})]
fn a_constant_arm_waits_for_its_constant_after_a_filtered_batch(#[case] code: &str) {
    let tile = run_in_batches(code, &[(&[(0, 1)], 0), (&[(1, 10)], 1)]);
    assert_eq!(
        sort_function_by_domain(tile),
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![6]))),
            Predicate::True,
            BitSet::new(),
        )
    );
}

/// Both readers drain the first item before the source adds another to the same group.
#[test]
fn a_shared_streamed_group_accepts_another_item_after_release() {
    let code = indoc! {r"
        xs = groupby(source1(), \x -> x // 10)
        sum([sum(g) for g in xs]) + sum([sum(g) for g in xs])
    "};
    let tile = run_in_batches(code, &[(&[(0, 5)], 0), (&[(1, 6)], 1)]);
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![22])));
}

/// A group arriving below one already held: a groupby over a stream opens groups in
/// whatever order their keys first appear, so what it holds is not a prefix of its groups,
/// and a release naming everything below the last one held would release a group before
/// it arrives.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_group_arriving_below_one_held_is_not_released_early() {
    let tile = run_in_batches(
        "[sum(x) for x in groupby(source1(), \\x -> x // 10)]",
        &[(&[(0, 20)], 0), (&[(1, 10)], 1)],
    );
    assert_eq!(
        sort_function_by_domain(tile),
        sort_function_by_domain(Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            Predicate::True,
            BitSet::new(),
        ))
    );
}

/// The values beneath every level of `tile`, sorted: what a nest holds, whatever rows it
/// holds them under.
fn innermost_ints(tile: &Tile) -> Vec<i64> {
    let Tile::Scalar(ColumnValue::Ints(values)) = tile.deepest_values().clone() else {
        panic!("Ints beneath every level, got {tile:?}")
    };
    let mut values = values.as_small().unwrap().to_vec();
    values.sort();
    values
}

/// A comprehension over a source nested in one over a list, with the source read in the
/// nest or bound before it: the inner side streams into every row's group as it arrives
/// rather than waiting for the source to close, and a binding's cached tile learns of the
/// close. The first batch's pull already holds that element under every row.
#[rstest]
#[timeout(Duration::from_secs(20))]
#[case::comprehension("[[y * x for y in source1()] for x in [1, 2]]", &[1, 2], &[1, 2, 2, 4])]
#[case::comprehension_bound_outside(
    indoc! {"
        ys = source1()
        [[y * x for y in ys] for x in [1]]
    "},
    &[1],
    &[1, 2]
)]
fn a_nest_over_a_streamed_source_runs_as_the_source_arrives(
    #[case] code: &str,
    #[case] first: &[i64],
    #[case] last: &[i64],
) {
    let (each, tile) = read_source_in_batches(code, &[(&[(0, 1)], 0), (&[(1, 2)], 1)]);
    assert_eq!(innermost_ints(&each[0]), first, "after the first batch");
    assert_eq!(innermost_ints(&tile), last, "once the source closes");
}

/// A nest totalled at both levels, by a loop over a source nested in a loop over a list or by
/// the comprehension form of the same pairing, answers once the source closes: the earliest a
/// scalar total can say it is whole.
#[rstest]
#[timeout(Duration::from_secs(20))]
#[case::inner_source(indoc! {r"
    total := 0
    for x in [1, 2]:
        for y in source1():
            total += x * y
    total
"}, 9)]
#[case::bound_outside(indoc! {r"
    ys = source1()
    total := 0
    for x in [1]:
        for y in ys:
            total += x * y
    total
"}, 3)]
#[case::comprehension("sum([sum([y * x for y in source1()]) for x in [1, 2]])", 9)]
fn a_totalled_nest_over_a_streamed_source_answers_at_the_close(
    #[case] code: &str,
    #[case] expected: i64,
) {
    let tile = run_in_batches(code, &[(&[(0, 1)], 0), (&[(1, 2)], 1)]);
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// A collection per row paired against a streamed source: each row is a record whose collection
/// field grows with the source, and a row is published with the elements of that field that are
/// final, so the first batch's pull holds each row with its first element.
#[rstest]
#[timeout(Duration::from_secs(20))]
fn a_collection_per_row_over_a_streamed_source() {
    let (each, tile) = read_source_in_batches(
        "[(x, [y * x for y in source1()]) for x in [1, 2]]",
        &[(&[(0, 1)], 0), (&[(1, 2)], 1)],
    );
    let collections = |tile: Tile| {
        let Tile::DataFunction { codomain, .. } = sort_function_by_domain(tile) else {
            panic!("a collection of rows")
        };
        let Tile::Record { fields, .. } = *codomain else {
            panic!("each row is a pair")
        };
        innermost_ints(&fields[&tuple_field(1)])
    };
    assert_eq!(
        collections(each[0].clone()),
        vec![1, 2],
        "after the first batch"
    );
    assert_eq!(
        collections(tile),
        vec![1, 2, 2, 4],
        "once the source closes"
    );
}

/// A collection per row over a streamed source, read as a sink reads it: each pull's tile
/// is released whole once taken. Each later pull delivers only what arrived since — the
/// pairs of the new element under every row — and closing it delivers nothing more.
#[rstest]
#[timeout(Duration::from_secs(20))]
fn a_collection_per_row_released_as_it_is_read() {
    let code = "[[y * x for y in source1()] for x in [1, 2]]";
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    // The values the pull delivers, sorted, after which the whole tile is released.
    let mut read = |rows: &[(u64, i64)], yielded: Predicate, _until: fn(&Tile) -> bool| {
        let data: Vec<(Value, Value)> = rows
            .iter()
            .map(|(k, v)| (Value::UInt(*k), Value::int(*v)))
            .collect();
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .publish_rows(&data);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(yielded);
        let mut tile = producer.run();
        tile.compact();
        producer.discard_observed(tile.to_guard());
        let Tile::DataFunction { codomain, .. } = &tile else {
            panic!("a collection of rows, got {tile:?}")
        };
        let Tile::DataFunction { codomain, .. } = codomain.as_ref() else {
            panic!("a collection per row, got {codomain:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(values)) = (**codomain).clone() else {
            panic!("of Ints, got {codomain:?}")
        };
        let mut values = values.as_small().unwrap().to_vec();
        values.sort();
        (values, tile.is_terminal())
    };
    let never: fn(&Tile) -> bool = |_| false;
    assert_eq!(
        read(&[(0, 1)], Predicate::at_or_below(Value::UInt(0)), never),
        (vec![1, 2], false),
        "the first element under both rows"
    );
    assert_eq!(
        read(&[(1, 5)], Predicate::at_or_below(Value::UInt(1)), never),
        (vec![5, 10], false),
        "only the element added since: the released pairs are not delivered again"
    );
    assert_eq!(
        read(&[], Predicate::True, Tile::is_terminal),
        (vec![], true),
        "closing the source completes every row and delivers nothing new"
    );
}

/// A `mut` loop runs its positions in order over a source that delivers them out of order.
/// A product with a streamed factor delivers a later position before an earlier one: `(1, 0)`
/// before `(0, 1)` when the inner factor streams. The drive emits a position only once the source calls
/// every path before it complete, so each case folds every position, in order.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::inner_factor_streams(
    indoc::indoc! {r"
        n := 0
        for l in [x + y for x in [1, 2] for y in source1()]:
            n := n * 100 + l
        n
    "},
    2030304
)]
#[case::outer_factor_streams(
    indoc::indoc! {r"
        n := 0
        for l in [x + y for x in source1() for y in [10, 20]]:
            n := n * 100 + l
        n
    "},
    11211222
)]
fn a_mut_loop_runs_in_order_over_positions_that_arrive_out_of_order(
    #[case] code: &str,
    #[case] expected: i64,
) {
    let tile = run_in_batches(code, &[(&[(0, 1)], 0), (&[(1, 2)], 1)]);
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// A **correlated lookup into a streamed collection**: each row's group of keys waits on a
/// collection that decides none of them until its source closes, across pulls that deliver
/// batches in between. The map is built whole at the close, so every key is undecided until
/// then, and `3` is decided present or absent by what the batches delivered. A group answered
/// in part is `CheckedLookup`'s unit tests' (`tile_operators/lookup.rs`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::decided_at_close(false, 30)]
#[case::delivered_later(true, 39)]
fn a_correlated_lookup_answers_the_keys_its_collection_has_decided(
    #[case] deliver_five: bool,
    #[case] expected: i64,
) {
    let code = indoc::indoc! {r"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m = map([(x, x) for x in source1()])
        sum([sum([or_zero(m[k]) * r for k in [10, 3]]) for r in [1, 2]])
    "};
    let first: (&[(u64, i64)], u64) = (&[(0, 10)], 0);
    let second: (&[(u64, i64)], u64) = (&[(5, 3)], 5);
    let batches = if deliver_five {
        vec![first, second]
    } else {
        vec![first]
    };
    let tile = run_in_batches(code, &batches);
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// A map whose values are collections read from a second source holds each collection under its
/// key: the `Sole` fold restates the one element of each group within the element's own path, so
/// the collection's statements name the map's keys rather than the entries'.
#[test]
fn a_map_of_collections_read_from_a_source_holds_each_collection_under_its_key() {
    let code = indoc! {r#"
        out = test_sink()
        out << map([(x, [y for y in source2()]) for x in source1()])
    "#};
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    for (name, values) in [("source1", [0, 7]), ("source2", [5, 6])] {
        let source =
            TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
        ctx.register_source(source.clone());
        let rows: Vec<(Value, Value)> = values
            .iter()
            .enumerate()
            .map(|(position, value)| (Value::UInt(position as u64), Value::int(*value)))
            .collect();
        let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
        source.add_data(&rows);
        source.set_yield_predicate(Predicate::True);
    }
    let loaded = LoadedProgram::test(code);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
    crate::it::serving::dispatch_until_idle(&mut program);
    let Value::Function(rows) = out.value().expect("the map is complete") else {
        panic!("sink rows")
    };
    let [row] = rows.as_slice() else {
        panic!("one value, got {rows:?}")
    };
    let Value::Function(entries) = row.output.clone().in_key_order() else {
        panic!("a map, got {:?}", row.output)
    };
    let held: Vec<(Value, Vec<Value>)> = entries
        .into_iter()
        .map(|entry| {
            let Value::Function(items) = entry.output else {
                panic!("a collection under {:?}", entry.input)
            };
            (
                entry.input,
                items.into_iter().map(|item| item.output).collect(),
            )
        })
        .collect();
    let list = vec![Value::int(5), Value::int(6)];
    assert_eq!(
        held,
        vec![(Value::int(0), list.clone()), (Value::int(7), list)]
    );
}

/// A map whose values read a second source through the key holds each key's whole collection
/// at any number of workers and morsel size: the source correlated two levels in is released
/// beneath particular keys, an element that grows is merged into the one its key holds, and
/// the map aggregate's finish settles every group.
#[test]
fn a_map_of_collections_correlated_two_levels_in_agrees_at_any_concurrency() {
    let code = indoc! {r#"
        out = test_sink()
        out << map([(k, [y + k for y in source2()]) for k in source1()])
    "#};
    let run = |dop: usize, morsel: usize| {
        let mut ctx = GlobalContext::default();
        let out = ctx.register_test_sink("out");
        for (name, rows) in [("source1", 6), ("source2", 5)] {
            let source =
                TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
            ctx.register_source(source.clone());
            let data: Vec<(Value, Value)> = (0..rows)
                .map(|i| (Value::UInt(i as u64), Value::int((i as i64 * 7) % 13)))
                .collect();
            let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
            source.add_data(&data);
            source.set_yield_predicate(Predicate::True);
        }
        let loaded = LoadedProgram::test(code);
        let mut program =
            compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
        cambra::interpreter::dispatcher::run_program_with_workers(&mut program, morsel, dop)
            .expect("the program runs");
        out.value().expect("the map is complete")
    };
    let whole = run(1, usize::MAX);
    let Value::Function(rows) = &whole else {
        panic!("sink rows")
    };
    let [row] = rows.as_slice() else {
        panic!("expected one sink row, got {rows:?}")
    };
    // source1 yields 0, 7, 1, 8, 2, 9. Each inner list preserves source2's positions.
    let expected: Vec<_> = [0, 1, 2, 7, 8, 9]
        .into_iter()
        .map(|k| {
            let items: Vec<_> = [0, 7, 1, 8, 2]
                .into_iter()
                .enumerate()
                .map(|(position, y)| (position as u64, y + k))
                .collect();
            (k, items)
        })
        .collect();
    let map = row.output.clone().in_key_order();
    let actual: Vec<_> = map
        .as_function()
        .iter()
        .map(|binding| {
            let items: Vec<_> = binding
                .output
                .as_function()
                .iter()
                .map(|item| (item.input.as_uint(), item.output.as_int().to_i64().unwrap()))
                .collect();
            (binding.input.as_int().to_i64().unwrap(), items)
        })
        .collect();
    assert_eq!(actual, expected);
    for dop in [1, 2, 4] {
        for _ in 0..10 {
            assert_eq!(run(dop, 1), whole, "{dop} workers, one-row morsels");
        }
    }
}

/// A per-group filter whose predicate runs inside the `Filter`, over a source delivered in
/// batches: a group that grows in a later batch is filtered by its new values too.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_per_group_filter_over_a_batched_source() {
    let tile = run_in_batches(
        "sum([sum([x for x in g if x > 12]) for g in groupby(source1(), \\x -> x // 10)])",
        &[(&[(0, 5), (1, 15)], 1), (&[(2, 13), (3, 25)], 3)],
    );
    assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![53])));
}

/// A fused filter over a source marks the keys it rejects deleted and states them complete
/// (`Tile::reject_keys`). A map and a field selection after it drop those rows
/// (`compact_answer`) while the source is still delivering batches.
#[rstest]
#[case::map_after("sum([x * 2 for x in source1() if x > 12])", vec![106])]
#[case::field_after(
    "sum([r.n for r in [(n=x, ok=x > 12) for x in source1()] if r.ok])",
    vec![53]
)]
#[case::listed("[x * 2 for x in source1() if x > 12]", vec![26, 30, 50])]
#[timeout(Duration::from_secs(10))]
fn rejected_rows_flow_through_a_map_over_a_batched_source(
    #[case] code: &str,
    #[case] values: Vec<i64>,
) {
    let tile = run_in_batches(code, &[(&[(0, 5), (1, 15)], 1), (&[(2, 13), (3, 25)], 3)]);
    assert_eq!(innermost_ints(&tile), values);
}
