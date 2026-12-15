//! `test_sink()`: what a program writes to a sink, read back as a value.
//!
//! Every program here observes through a sink rather than through a trailing bare
//! expression, so it compiles down the sink-record path (`convert_record_fields_to_operators`),
//! which a program otherwise reaches only through an HTTP route.

use cambra::ccl::Type;
use cambra::ccl::context::{GlobalContext, compile_program, render_errors};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{
    BaseType, Consumer, Extent, Predicate, SinkReadError, TestDataSource, Value,
};
use cambra::live_program::{LiveProgram, MAIN_BRANCH};
use indoc::{formatdoc, indoc};
use std::sync::PoisonError;

/// Run `source` to completion and answer what it wrote to each named sink.
///
/// The drive loop is capped so a program that never completes fails the test rather than
/// hanging it.
fn observe(source: &str, names: &[&str]) -> Vec<Result<Value, SinkReadError>> {
    let mut ctx = GlobalContext::default();
    let sinks: Vec<_> = names.iter().map(|n| ctx.register_test_sink(*n)).collect();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let mut program = match compile_program(&mut ctx, &LoadedProgram::test(source), consumer) {
        Ok(p) => p,
        Err(e) => panic!("compile failed: {e:?}"),
    };

    cambra::interpreter::dispatcher::run_program(&mut program, 1).expect("sink program dispatches");
    assert!(program.done.try_recv().is_ok(), "all sinks completed");

    sinks.iter().map(|s| s.value()).collect()
}

/// Compile `source` with a test sink registered under each of `names`, expecting it to
/// fail, and render the errors.
fn compile_error(source: &str, names: &[&str]) -> String {
    let mut ctx = GlobalContext::default();
    for name in names {
        ctx.register_test_sink(*name);
    }
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    match compile_program(&mut ctx, &LoadedProgram::test(source), consumer) {
        Ok(_) => String::new(),
        Err(errs) => format!("{errs:?}"),
    }
}

/// One sink, one scalar.
fn observe_one(source: &str) -> Result<Value, SinkReadError> {
    observe(source, &["out"]).remove(0)
}

/// A sink observes the channel's contributions, never a bare value: one feed from a
/// site that does not iterate is one contribution, keyed by unit.
#[test]
fn a_scalar_feed_is_one_contribution_keyed_by_unit() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << 1 + 2
    "#});
    assert_eq!(format!("{}", v.expect("a value")), "Function [ (): 3 ]");
}

#[test]
fn reading_a_sink_feed_leaves_its_registered_output_writable() {
    let value = observe_one(indoc! {r#"
        out = test_sink()
        packet = (channel=out, label=7)
        moved = packet.channel
        out << packet.label
    "#});
    assert_eq!(value.expect("a value").to_string(), "Function [ (): 7 ]");
}

/// A collection fed at a site that does not iterate is one contribution keyed by unit, holding
/// the collection (`docs/chl-spec.md`, "3.7 Feed operator `<<`"), not the collection's own
/// keys.
#[test]
fn a_collection_feed_is_one_contribution_keyed_by_unit() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << [x * 2 for x in [1, 2, 3]]
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): Function [ 2, 4, 6 ] ]"
    );
}

#[test]
fn two_sinks_are_observed_independently() {
    let vs = observe(
        indoc! {r#"
            left = test_sink()
            right = test_sink()
            left << 1
            right << 2
        "#},
        &["left", "right"],
    );
    let rendered: Vec<String> = vs
        .into_iter()
        .map(|v| format!("{}", v.expect("a value")))
        .collect();
    assert_eq!(rendered, ["Function [ (): 1 ]", "Function [ (): 2 ]"]);
}

/// A sink nobody wrote and an empty collection must not read alike: a registered sink the
/// program never declares still says nothing was written once the program completes.
#[test]
fn an_unwritten_sink_says_so_rather_than_answering_empty() {
    let observed = observe(
        indoc! {r#"
            other = test_sink()
            other << [x for x in [1, 2] if x > 5]
        "#},
        &["out", "other"],
    );
    assert_eq!(observed[0], Err(SinkReadError::NothingWritten));
    assert_eq!(
        format!("{}", observed[1].clone().expect("a value")),
        "Function [ (): Function [  ] ]"
    );
}

/// Filtering preserves a collection's keys: the survivors keep the positions they had,
/// rather than being renumbered densely.
#[test]
fn a_filtered_collection_keeps_the_keys_of_its_survivors() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << [x for x in [1, 2, 3, 4] if x > 2]
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): Function [ u2: 3, u3: 4 ] ]"
    );
}

// ---------------------------------------------------------------------------
// Value shapes reachable from source. The reader's unit tests in
// `src/interpreter/test_sink.rs` build the rest directly.
// ---------------------------------------------------------------------------

#[test]
fn a_record_feed() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << (a=1, b=2)
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): {a: 1, b: 2} ]"
    );
}

#[test]
fn a_collection_of_records() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << [(id=x, sq=x * x) for x in [1, 2]]
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): Function [ {id: 1, sq: 1}, {id: 2, sq: 4} ] ]"
    );
}

/// A record whose components differ in depth, one a collection and one a scalar, reads back
/// with each component at its own depth.
#[test]
fn a_record_holding_a_collection() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << (xs=[1, 2], n=3)
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): {n: 3, xs: Function [ 1, 2 ]} ]"
    );
}

/// A comprehension whose elements are themselves collections reaches the sink as a nested
/// collection, which the reader recurses into.
#[test]
fn a_collection_of_collections() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << [[y * x for y in [1, 2]] for x in [1, 2]]
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): Function [ Function [ 1, 2 ], Function [ 2, 4 ] ] ]"
    );
}

/// An empty collection is a complete value, and must not read as `NothingWritten`.
#[test]
fn an_empty_collection_is_a_value() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << [x for x in [1, 2] if x > 5]
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): Function [  ] ]"
    );
}

#[test]
fn a_string_feed() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << "hi"
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        r#"Function [ (): "hi" ]"#
    );
}

#[test]
fn a_bool_feed() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << 1 < 2
    "#});
    assert_eq!(format!("{}", v.expect("a value")), "Function [ (): true ]");
}

/// One contribution per iteration, keyed by the loop's index — the shape a handler loop
/// produces, and the one the HTTP sink relies on to pair a reply with its request.
#[test]
fn a_loop_contributes_once_per_iteration() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        for x in [1, 2, 3]:
            out << x * 10
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ 10, 20, 30 ]"
    );
}

#[test]
fn a_variant_feed() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        out << `some(1)
    "#});
    assert_eq!(
        format!("{}", v.expect("a value")),
        "Function [ (): `some(1) ]"
    );
}

// ---------------------------------------------------------------------------
// The statement form.
// ---------------------------------------------------------------------------

/// A sink is a program output, so it is declared where the program's outputs are.
#[test]
fn test_sink_outside_the_top_level_is_rejected() {
    let err = compile_error(
        indoc! {r#"
        def f(x):
            out = test_sink()
            x

        f(1)
    "#},
        &["out"],
    );
    assert!(
        err.contains("top level"),
        "expected a top-level restriction, got: {err}"
    );
}

/// A loop body and a `with` block lower their statements apart from the top level, and
/// refuse the form the same way.
#[rstest::rstest]
#[case::loop_body(indoc! {r#"
    for x in [1, 2]:
        out = test_sink()
        out << x
    0
"#})]
#[case::loop_body_without_a_feed(indoc! {r#"
    for x in [1, 2]:
        out = test_sink()
    0
"#})]
#[case::with_block(indoc! {r#"
    pool: Cell(Int) := 0
    for x in [1, 2]:
        with begin():
            out = test_sink()
            pool := x
    0
"#})]
fn test_sink_in_a_loop_or_block_is_rejected(#[case] source: &str) {
    let err = compile_error(source, &["out"]);
    assert!(
        err.contains("only supported at the top level"),
        "expected a top-level restriction, got: {err}"
    );
}

/// The form takes no arguments; anything else is an ordinary call to a name nothing binds.
#[test]
fn test_sink_with_an_argument_is_not_the_sink_form() {
    let err = compile_error(
        indoc! {r#"
        out = test_sink(1)
        out << 2
    "#},
        &["out"],
    );
    assert!(
        err.contains("Unbound variable: 'test_sink'"),
        "expected an unbound call, got: {err}"
    );
}

/// A sink nothing registered has no reader, so the program is refused rather than run
/// against a sink whose output nobody can observe.
#[test]
fn an_unregistered_test_sink_is_rejected() {
    let err = compile_error(
        indoc! {r#"
        out = test_sink()
        out << 2
    "#},
        &[],
    );
    assert!(
        err.contains("no test sink is registered under `out`"),
        "expected an unregistered-sink refusal, got: {err}"
    );
}

/// A second declaration of one sink would leave the first's writes with no reader.
#[test]
fn a_sink_declared_twice_is_rejected() {
    let err = compile_error(
        indoc! {r#"
            out = test_sink()
            out << 1
            out = test_sink()
            out << 2
        "#},
        &["out"],
    );
    assert!(
        err.contains("`out` is already declared as a sink"),
        "expected a duplicate-sink refusal, got: {err}"
    );
}

/// The sink record reads the innermost binding of a sink's name, so a later plain binding
/// would reach the sink in place of every write made through the declaration.
#[test]
fn a_sink_name_bound_again_is_rejected() {
    let err = compile_error(
        indoc! {r#"
            out = test_sink()
            out << 1
            out = [5]
            0
        "#},
        &["out"],
    );
    assert!(
        err.contains("`out` is a sink, so it cannot be bound again"),
        "expected a sink-rebinding refusal, got: {err}"
    );
}

/// The refusal lands on the rebinding, wherever it sits relative to the declaration.
#[test]
fn a_sink_name_bound_before_its_declaration_is_rejected_there() {
    let source = indoc! {r#"
        out = [5]
        out = test_sink()
        out << 1
        0
    "#};
    let err = compile_error(source, &["out"]);
    assert!(
        err.contains("`out` is a sink, so it cannot be bound again")
            && err.contains("span: Span { file: FileId(0), start: 0, end: 9 }"),
        "expected the refusal at `out = [5]`, got: {err}"
    );
}

/// A sink written only under a condition that does not hold observes the empty channel.
#[test]
fn a_sink_fed_only_under_a_false_condition_is_empty() {
    let v = observe_one(indoc! {r#"
        out = test_sink()
        for x in [1, 2, 3]:
            if x > 5:
                out << x
    "#});
    assert_eq!(format!("{}", v.expect("a value")), "Function [  ]");
}

/// A feed nothing feeds is the empty collection at an element type the program determines
/// (`docs/chl-spec.md`, "8.4 Deferred collections"). Only its writes determine a test sink's,
/// so one never written is refused at its declaration.
#[test]
fn a_test_sink_that_is_never_fed_has_no_element_type() {
    let err = compile_error(
        indoc! {r#"
            out = test_sink()
            other = test_sink()
            other << 1
        "#},
        &["out", "other"],
    );
    assert!(
        err.contains("UndeterminedElement"),
        "expected the unwritten sink's element type to be refused, got: {err}"
    );
}

/// Keys that are not integers: a group-by result is keyed by the group key, so the reader
/// walks a `Strings` key column rather than a `UInts` one.
#[test]
fn a_collection_keyed_by_strings() {
    let v = observe_one(indoc! {r#"
        sales = [
            (region="east", amount=1),
            (region="west", amount=2),
            (region="east", amount=3),
        ]
        out = test_sink()
        out << [sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)]
    "#});
    let Value::Function(fed) = v.expect("a value") else {
        panic!("a collection");
    };
    let [contribution] = fed.as_slice() else {
        panic!("one contribution, keyed by unit");
    };
    let Value::Function(bindings) = &contribution.output else {
        panic!("a collection");
    };
    // Compared as a set of bindings: the group order is not part of the value.
    let mut groups: Vec<(String, String)> = bindings
        .iter()
        .map(|b| (b.input.to_string(), b.output.to_string()))
        .collect();
    groups.sort();
    assert_eq!(
        groups,
        vec![
            ("\"east\"".to_string(), "4".to_string()),
            ("\"west\"".to_string(), "2".to_string()),
        ]
    );
}

/// Successive tiles carry disjoint parts of one value, so the sink accumulates rather than
/// keeping the last. Two deliveries from one source is the only way to reach that path: a
/// literal source hands everything over at once.
#[test]
fn a_sink_accumulates_across_two_deliveries() {
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "nums",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let sink = ctx.register_test_sink("out");

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(1))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = indoc! {r#"
        out = test_sink()
        for x in nums():
            out << x * 10
    "#};
    let mut program = match compile_program(&mut ctx, &LoadedProgram::test(code), consumer) {
        Ok(p) => p,
        Err(e) => panic!("compile failed: {e:?}"),
    };

    crate::it::serving::dispatch_until_idle(&mut program);
    assert_eq!(
        sink.value(),
        Err(SinkReadError::Incomplete),
        "the first delivery is not the whole value"
    );

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(1), Value::int(2))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut program);
    assert!(program.done.try_recv().is_ok(), "the program completes");

    assert_eq!(
        format!("{}", sink.value().expect("a value")),
        "Function [ 10, 20 ]",
        "both deliveries are in the accumulated value"
    );
}

/// A filter guards a partial expression over a source that delivers in two parts: the rows the
/// filter rejects never reach `100 // (x - 5)`, in either delivery, and the sink holds the
/// survivors under their keys. The source states each key it delivers, so every rejected row is
/// dropped as stated; the operator tests of `MapResult` and `Filter` pin the carry of a rejected
/// row that nothing states.
#[test]
fn a_filter_guards_a_partial_map_over_a_filling_source() {
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "nums",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let sink = ctx.register_test_sink("out");
    let deliver = |rows: &[(u64, i64)], through: Predicate| {
        let rows: Vec<_> = rows
            .iter()
            .map(|&(key, x)| (Value::UInt(key), Value::int(x)))
            .collect();
        let mut src = src.write().unwrap_or_else(PoisonError::into_inner);
        src.add_data(&rows);
        src.set_yield_predicate(through);
    };
    deliver(&[(0, 5), (1, 15)], Predicate::at_or_below(Value::UInt(1)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = indoc! {r#"
        out = test_sink()
        out << [100 // (x - 5) for x in nums() if x > 12]
    "#};
    let mut program = match compile_program(&mut ctx, &LoadedProgram::test(code), consumer) {
        Ok(p) => p,
        Err(e) => panic!("compile failed: {e:?}"),
    };
    crate::it::serving::dispatch_until_idle(&mut program);

    deliver(&[(2, 13), (3, 5)], Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut program);
    assert!(program.done.try_recv().is_ok(), "the program completes");
    assert_eq!(
        format!("{}", sink.value().expect("a value")),
        "Function [ (): Function [ u1: 10, u2: 12 ] ]"
    );
}

/// A test sink outlives a reload, as any sink does: the replacement keeps writing to it, so it
/// holds what each version wrote over the positions that version handled.
#[test]
fn a_sink_accumulates_across_a_reload() {
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "nums",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let sink = ctx.register_test_sink("out");
    let consumer = || -> Box<dyn Consumer> { Box::new(|| {}) };
    let version = |factor: i64| {
        formatdoc! {r#"
            out = test_sink()
            for x in nums():
                out << x * {factor}
        "#}
    };

    let mut live = LiveProgram::start(&mut ctx, &LoadedProgram::test(version(10)), &consumer)
        .expect("v1 compiles");
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
        ]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
    crate::it::serving::dispatch_until_idle(&mut live);

    live.reload(
        &mut ctx,
        MAIN_BRANCH,
        &LoadedProgram::test(version(100)),
        &consumer,
    )
    .expect("v2 replaces v1");
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(2), Value::int(3)),
            (Value::UInt(3), Value::int(4)),
        ]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut live);
    assert!(live.poll_finished(), "the replacement completes");

    // The value is a function of its keys, so its bindings compare in key order.
    let Value::Function(bindings) = sink.value().expect("a value") else {
        panic!("a collection feed reads as a function")
    };
    let mut bindings: Vec<String> = bindings
        .iter()
        .map(|b| format!("({}, {})", b.input, b.output))
        .collect();
    bindings.sort();
    assert_eq!(
        bindings,
        ["(u0, 10)", "(u1, 20)", "(u2, 300)", "(u3, 400)"],
        "the sink holds v1's writes and then v2's"
    );
}

/// A list literal's elements are constants (`docs/chl-spec.md`, "3.11 List, tuple, record
/// literals"), so a list built from the loop variable is refused.
#[test]
fn a_collection_fed_from_inside_a_loop_does_not_compile() {
    let source = indoc! {r#"
        out = test_sink()
        for x in [1, 2]:
            out << [x, x * 10]
    "#};
    let mut ctx = GlobalContext::default();
    ctx.register_test_sink("out");
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(source);
    let Err(errs) = compile_program(&mut ctx, &loaded, consumer) else {
        panic!("expected a compile error");
    };
    // One refusal, pointing at the first element that reads the loop variable.
    assert_eq!(errs.len(), 1, "{errs:?}");
    let rendered = render_errors(&errs, loaded.sources());
    assert!(
        rendered.contains("a list element must be a constant, but this one varies with `x`"),
        "{rendered}"
    );
    assert!(
        rendered.contains("3:13"),
        "the span is the element `x`: {rendered}"
    );
}

/// A correlated inner comprehension over a source that delivers in two batches. Its key
/// collection is the source's own iteration (`try_map_domain_of_iteration`), so the keys must
/// arrive with the data: neither delivery is the whole answer, and the two together are.
#[test]
fn a_correlated_loop_over_a_streaming_source_waits_for_both_deliveries() {
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "nums",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let sink = ctx.register_test_sink("out");

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(1))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));

    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let code = indoc! {r#"
        out = test_sink()
        for i in [1, 2]:
            out << sum([x + i for x in nums()])
    "#};
    let mut program = match compile_program(&mut ctx, &LoadedProgram::test(code), consumer) {
        Ok(p) => p,
        Err(e) => panic!("compile failed: {e:?}"),
    };

    crate::it::serving::dispatch_until_idle(&mut program);
    // A sum over a source that may still deliver is not complete, so no row of the feed is, and
    // the sink is written nothing.
    assert_eq!(
        sink.written_so_far().map(|written| written.to_string()),
        Err(SinkReadError::NothingWritten),
        "a sum over a source that may still deliver writes no value"
    );
    assert_eq!(sink.value(), Err(SinkReadError::NothingWritten));

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(1), Value::int(2))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut program);
    assert!(program.done.try_recv().is_ok(), "the program completes");

    // i = 1: (1 + 1) + (2 + 1) = 5; i = 2: (1 + 2) + (2 + 2) = 7.
    assert_eq!(
        format!("{}", sink.value().expect("a value")),
        "Function [ 5, 7 ]"
    );
}

/// A type alias above a sink holds the sink's binding in its scope, so the sink record
/// at the program's tail still reads the sink.
#[test]
fn a_sink_below_a_type_alias_is_read() {
    let v = observe_one(indoc! {r#"
        Small = Int
        out = test_sink()
        x: Small = 3
        out << x
    "#});
    assert_eq!(format!("{}", v.expect("a value")), "Function [ (): 3 ]");
}

/// A `LiveProgram` run that unwinds puts each branch's `main` producer back into its branch, where
/// a later run takes it again: here the observer panics once the run's first pass drains.
#[test]
fn a_run_that_unwinds_keeps_the_main_producer() {
    use cambra::interpreter::dispatcher::RunObserver;
    use cambra::interpreter::{DataSink, Tile};
    use std::ops::ControlFlow;
    use std::sync::Arc;

    struct Ignored;
    impl DataSink for Ignored {
        fn process(&self, _tile: &Tile) {}
    }
    struct PanicsWhenDrained;
    impl RunObserver for PanicsWhenDrained {
        fn drained(&mut self, _changed: bool) -> ControlFlow<()> {
            panic!("the observer panics mid-run")
        }
    }

    let mut ctx = GlobalContext::default();
    // A source that has yielded nothing keeps the run open, so its first pass drains.
    let src = TestDataSource::new(
        "nums",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src);
    let consumer = || -> Box<dyn Consumer> { Box::new(|| {}) };
    let program = indoc! {"
        [x * 2 for x in nums()]
    "};
    let mut live = LiveProgram::start(&mut ctx, &LoadedProgram::test(program), &consumer)
        .expect("the program compiles");
    assert!(live.main_producer_mut(MAIN_BRANCH).is_some());
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let print = |_: &str| -> Arc<dyn DataSink> { Arc::new(Ignored) };
        let _ = live.run(usize::MAX, &print, &mut PanicsWhenDrained);
    }));
    assert!(unwound.is_err(), "the observer panics");
    assert!(
        live.main_producer_mut(MAIN_BRANCH).is_some(),
        "the run put the branch's `main` producer back"
    );
}
