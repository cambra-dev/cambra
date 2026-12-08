//! Compiled programs run end to end through `crate::interpreter::dispatcher::run_program`: the
//! dispatcher drives every pipeline breaker in the sink's producer chain on one thread, and the
//! sink's own pipeline pulls its producer one package at a time. Each answer is checked against
//! a fixed expected value.

use crate::interpreter::TestDataSource;
use indoc::{formatdoc, indoc};
use std::sync::PoisonError;

use crate::ccl::context::{GlobalContext, compile_program};
use crate::ccl::load::LoadedProgram;
use crate::interpreter::Value;
use crate::interpreter::dispatcher::{Planned, run_program};

use super::TileProducer;
use super::test_helpers::{crash_sample, every_crash_point};

/// `source` compiled with a test sink `out` and its pipelines run through the dispatcher at
/// morsels of `rows`, the sink's among them: the value `out` receives, and what the run planned
/// for each pipeline.
fn dispatched(source: &str, rows: usize) -> (Value, Vec<Planned>) {
    let (mut values, planned) = dispatched_into(source, rows, &["out"]);
    (values.remove(0), planned)
}

/// `source` compiled with a test sink of each of `names` and its pipelines run through the
/// dispatcher at morsels of `rows`, the sinks' among them: the value each sink receives, in the
/// order of `names`, and what the run planned for each pipeline.
///
/// Each sink's producer is released whole by the run's end. A pull of each sink afterwards, after
/// completion, reaches no producer beneath a breaker, since the breakers answer from what they
/// consumed; it changes no sink's value, and it finds every sink done.
fn dispatched_into(source: &str, rows: usize, names: &[&str]) -> (Vec<Value>, Vec<Planned>) {
    dispatched_with(source, rows, names, |_| {})
}

/// [`dispatched_into`] with `setup` run on the context before `source` compiles, as a test
/// registers a source there.
fn dispatched_with(
    source: &str,
    rows: usize,
    names: &[&str],
    setup: impl FnOnce(&mut GlobalContext),
) -> (Vec<Value>, Vec<Planned>) {
    let mut ctx = GlobalContext::default();
    setup(&mut ctx);
    let sinks: Vec<_> = names
        .iter()
        .map(|name| ctx.register_test_sink(*name))
        .collect();
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    // The operators stay alive through the run: the map holds the fan-outs the chains share.
    let _operators = ctx.take_operator_map();
    let consumers: Vec<_> = names
        .iter()
        .map(|name| {
            program
                .outputs
                .iter()
                .find(|output| output.name == *name)
                .and_then(|output| output.sink_consumer.clone())
                .unwrap_or_else(|| panic!("{source} writes to sink {name}"))
        })
        .collect();
    let planned = run_program(&mut program, rows)
        .unwrap_or_else(|refused| panic!("{refused}"))
        .planned;
    assert!(
        program.done.try_recv().is_ok(),
        "{source}: the run's last pull of each sink finds every sink done"
    );
    let roots: Vec<_> = consumers
        .iter()
        .map(|consumer| consumer.producer_slot().clone())
        .collect();
    for (name, root) in names.iter().zip(&roots) {
        let root = root.read().unwrap_or_else(PoisonError::into_inner);
        let producer = root.as_ref().expect("a root holds its producer");
        assert!(
            producer.obsolete_guard().is_universal(),
            "{source}: the run releases sink {name}'s producer whole: {planned:?}"
        );
    }
    let values = |what: &str| -> Vec<Value> {
        sinks
            .iter()
            .zip(names)
            .map(|(sink, name)| {
                let written = sink
                    .value()
                    .unwrap_or_else(|error| panic!("{source}: sink {name} {what}: {error:?}"));
                let [binding] = written.as_function().as_slice() else {
                    panic!("{source} writes one value to {name}: {written:?}")
                };
                binding.output.clone()
            })
            .collect()
    };
    let delivered = values("holds a value once the run returns");
    let beneath = pulls_beneath_breakers(&roots);
    assert_eq!(
        pulls_beneath_breakers(&roots),
        beneath,
        "{source}: a pull after the run stops at the breakers"
    );
    assert_eq!(values("holds a value after a later pull"), delivered);
    (delivered, planned)
}

/// The pulls of every producer beneath a pipeline breaker in the chains under `roots`: what the
/// breakers' inputs answered.
fn pulls_beneath_breakers(roots: &[crate::interpreter::sinks::ProducerSlot]) -> u64 {
    fn walk(producer: &dyn TileProducer, beneath: bool) -> u64 {
        let own = if beneath {
            producer
                .base()
                .reads
                .load(std::sync::atomic::Ordering::Relaxed)
        } else {
            0
        };
        let breaker = beneath || producer.as_breaking().is_some();
        let mut total = own;
        producer.visit_chain_inputs(&mut |_, input| total += walk(input, breaker));
        total
    }
    roots
        .iter()
        .map(|root| {
            let mut root = root.write().unwrap_or_else(PoisonError::into_inner);
            walk(
                root.as_mut().expect("a root holds its producer").as_mut(),
                false,
            )
        })
        .sum()
}

/// `source` answers the value rendered as `expected` through the dispatcher, at morsels of one
/// row, three, and one per guard, with a pipeline whose breaker's name starts with each of `kinds`.
fn answers(source: &str, expected: &str, kinds: &[&str]) {
    for rows in [1, 3, usize::MAX] {
        let (value, breakers) = dispatched(source, rows);
        assert_eq!(
            value.to_string(),
            expected,
            "{source} at morsels of {rows}: {breakers:?}"
        );
        for kind in kinds {
            assert!(
                breakers
                    .iter()
                    .any(|planned| planned.name.starts_with(kind)),
                "{source} runs a {kind} pipeline: {breakers:?}"
            );
        }
    }
}

/// A per-row sum whose rows carry a constant reads it through a `MapResultToConst` beneath the
/// `MapAggregate`, in the `MapAggregate`'s own chain: a zip with a constant arm, or a constant
/// element under a filter on the row.
#[rstest_log::rstest]
#[case::zipped_with_a_constant(indoc! {"
    out = test_sink()
    ys = [1, 2, 3, 4, 5]
    k = 10
    out << [sum([y * x + k for y in ys]) for x in [1, 2]]
"}, "Function [ 65, 80 ]")]
#[case::a_constant_under_a_filter(indoc! {"
    out = test_sink()
    ys = [1, 2, 3, 4, 5]
    out << [sum([10 for y in ys if y > x]) for x in [1, 2]]
"}, "Function [ 40, 30 ]")]
fn a_sum_over_rows_carrying_a_constant(#[case] source: &str, #[case] expected: &str) {
    assert!(
        kinds_beneath(&operator_graph(source, false), "MapAggregate")
            .is_some_and(|kinds| kinds.contains(&"MapResultToConst")),
        "{source}: the `MapAggregate` reads a `MapResultToConst` in its own chain"
    );
    answers(source, expected, &["MapAggregate"]);
}

/// A sum of the constant alone does not depend on the row: it is one `Aggregate`, and a
/// `MapResultToConst` gives its value to every row, with no `MapAggregate`.
#[test]
fn a_sum_of_a_constant_over_rows_is_one_aggregate() {
    let source = indoc! {"
        out = test_sink()
        ys = [1, 2, 3, 4, 5]
        out << [sum([10 for y in ys]) for x in [1, 2]]
    "};
    assert_eq!(
        kinds_beneath(&operator_graph(source, false), "MapAggregate"),
        None,
        "{source} compiles no `MapAggregate`"
    );
    answers(source, "Function [ 50, 50 ]", &["Aggregate"]);
}

/// The operator graph `source` compiles to, with `source1` registered where `live`.
fn operator_graph(source: &str, live: bool) -> crate::interpreter::operator_graph::OperatorGraph {
    let mut ctx = GlobalContext::default();
    if live {
        ctx.register_source(TestDataSource::new(
            "source1",
            crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
        ));
    }
    let _sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"))
        .operator_graph
}

/// A sum over records with a scalar field and a field collecting `source1` plans a flat `Zip` that
/// pairs the scalar with the open collection, each arm reading the cache of a `Memo` through its
/// `FanOutSlot`. The `a_sum_over_records_with_a_live_collection_field` case of
/// [`a_run_recovered_from_a_checkpoint_answers_as_one_run`] recovers this plan.
#[test]
fn a_sum_over_records_with_a_live_collection_field_plans_a_flat_zip_over_memos() {
    use crate::interpreter::operator_graph::GraphNode;
    use crate::interpreter::{CurryLevel, Extent, Tiling};
    let source =
        "sum([p.a * sum(p.b) for p in [(a=x, b=[y * x for y in source1()]) for x in [1, 2]]])";
    let graph = operator_graph(source, true);
    let operators: std::collections::HashMap<_, _> = graph
        .nodes()
        .iter()
        .filter_map(|node| match node {
            GraphNode::Operator {
                id,
                kind,
                tiling,
                inputs,
            } => Some((*id, (*kind, tiling, inputs))),
            GraphNode::Sink { .. } => None,
        })
        .collect();
    // The kinds of the holders an arm reads: the input of each `FanOutSlot` its own chain reaches,
    // where the chain stops.
    let holders = |from| {
        let (mut stack, mut seen, mut holders) =
            (vec![from], std::collections::HashSet::new(), Vec::new());
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let (kind, _, inputs) = operators[&id];
            match kind {
                "FanOutSlot" => {
                    holders.extend(inputs.iter().map(|edge| operators[&edge.subscribed].0))
                }
                _ => stack.extend(inputs.iter().map(|edge| edge.subscribed)),
            }
        }
        holders
    };
    let flat_zips: Vec<_> = operators
        .values()
        .filter(|(kind, tiling, inputs)| {
            if *kind != "Zip" || !tiling.holds_a_level() {
                return false;
            }
            let Tiling::Record(fields) = tiling.values_at(CurryLevel::new(1)) else {
                return false;
            };
            fields.get("a").is_some_and(|a| !a.holds_a_level())
                && fields
                    .get("b")
                    .is_some_and(|b| matches!(b.domain_extent(), Some(Extent::DataSourceDomain(_))))
                && inputs.iter().all(|edge| {
                    let holders = holders(edge.subscribed);
                    !holders.is_empty() && holders.iter().all(|kind| *kind == "Memo")
                })
        })
        .collect();
    assert_eq!(
        flat_zips.len(),
        1,
        "{source}: one flat `Zip` pairs scalar `a` with the open collection `b`, each arm \
         reading a `Memo`"
    );
}

/// The kinds of the operators beneath the first operator of `kind` in `graph`, down to the first
/// `Memo` or `FanOutSlot` on each path: the operators its own chain evaluates. `None` where no
/// operator is of `kind`.
fn kinds_beneath(
    graph: &crate::interpreter::operator_graph::OperatorGraph,
    kind: &str,
) -> Option<Vec<&'static str>> {
    use crate::interpreter::operator_graph::GraphNode;
    let operators: std::collections::HashMap<_, _> = graph
        .nodes()
        .iter()
        .filter_map(|node| match node {
            GraphNode::Operator {
                id, kind, inputs, ..
            } => Some((*id, (*kind, inputs))),
            GraphNode::Sink { .. } => None,
        })
        .collect();
    let (_, (_, inputs)) = operators.iter().find(|(_, (k, _))| *k == kind)?;
    let mut kinds = Vec::new();
    let mut stack: Vec<_> = inputs.iter().map(|edge| edge.subscribed).collect();
    while let Some(id) = stack.pop() {
        let (kind, inputs) = operators[&id];
        kinds.push(kind);
        if !matches!(kind, "Memo" | "FanOutSlot") {
            stack.extend(inputs.iter().map(|edge| edge.subscribed));
        }
    }
    Some(kinds)
}

#[test]
fn a_sum_over_a_let_bound_list() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << sum([x * 2 for x in xs])
        "},
        "12",
        &["Memo", "Aggregate"],
    );
}

#[test]
fn a_max_over_a_mapped_list() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3, 4]
            out << max([x * 2 for x in xs])
        "},
        "8",
        &["Memo", "Aggregate", "ExtractAggregate"],
    );
}

#[test]
fn a_mapped_list() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << [x + 1 for x in xs]
        "},
        "Function [ 2, 3, 4 ]",
        &["Memo"],
    );
}

#[test]
fn a_sum_inside_an_expression() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [3, 1, 2]
            out << sum([x for x in xs]) + 1
        "},
        "7",
        &["Aggregate", "ExtractAggregate"],
    );
}

/// A filter reads its input's memo twice, as the values and as the predicate: the memo's push
/// reaches the sum along both, which queues it once.
#[test]
fn a_filtered_sum() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3, 4]
            out << sum([x for x in xs if x > 1])
        "},
        "9",
        &["Memo", "Aggregate"],
    );
}

/// A literal arm of a concatenation has no breaker beneath it, so no push names its keys: the
/// planner queues the region it brings for the sum at the start of the run.
#[test]
fn a_sum_over_a_list_concatenated_with_a_literal() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << sum([x * 2 for x in xs] ++ [10, 20])
        "},
        "42",
        &["Memo", "Aggregate"],
    );
    let (_, planned) = dispatched(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << sum([x * 2 for x in xs] ++ [10, 20])
        "},
        1,
    );
    assert!(
        planned
            .iter()
            .any(|plan| plan.name.starts_with("Aggregate") && plan.started),
        "the sum reads the memo's pushes and the literal's region: {planned:?}"
    );
}

/// The comprehension under the second arm of a concatenation: its pushes arrive under tag `1`,
/// and the literal's region under tag `0` is queued at the start.
#[test]
fn a_sum_over_a_union_with_the_comprehension_second() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << sum([7, 8] ++ [x * 2 for x in xs])
        "},
        "27",
        &["Memo", "Aggregate"],
    );
}

/// A chain of concatenations compiles to one union of three arms: the comprehension's pushes
/// arrive under its tag, and both literal arms' regions are queued at the start.
#[test]
fn a_sum_over_a_chain_of_unions() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << sum(([x * 2 for x in xs] ++ [7]) ++ [8])
        "},
        "27",
        &["Memo", "Aggregate"],
    );
}

/// A union written out whole, read by the output's memo beneath a key of its own.
#[test]
fn a_union_written_out_whole() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << [x * 2 for x in xs] ++ [7, 8]
        "},
        "Function [ `0(u0): 2, `0(u1): 4, `0(u2): 6, `1(u0): 7, `1(u1): 8 ]",
        &["Memo"],
    );
}

/// Two aggregates of one binding both read its memo through fan-out slots, and the output's memo
/// reads both: each aggregate is one value, so either push names every key of the memo's input,
/// and the memo reads its input whole once both have finished.
#[test]
fn two_aggregates_of_one_binding() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [3, 1, 2]
            out << sum(xs) * 10 + max(xs)
        "},
        "63",
        &["Memo", "Aggregate"],
    );
}

/// A group-by's memo reads its input's memo and the `Converse` keying the groups, which reads that
/// memo too and is no breaker. The input memo's push reaches the group-by's memo widened, so it
/// holds its rows until that memo has decided them.
#[test]
fn a_group_by() {
    let source = indoc! {"
        out = test_sink()
        xs = [1, 2, 3, 4]
        g = groupby(xs, \\x -> x > 2)
        out << sum([sum(v) for v in g])
    "};
    answers(source, "10", &["Memo"]);
    let (_, planned) = dispatched(source, 1);
    assert!(
        planned
            .iter()
            .any(|plan| plan.name.starts_with("Memo") && plan.held),
        "the group-by's memo holds its rows until their inputs complete: {planned:?}"
    );
}

/// The two arms of a concatenation of comprehensions push under their own tags, so the sum reads
/// both pipelines' pushes, waiting for inputs until each arm has decided its rows, and no region at
/// the start.
#[test]
fn a_sum_over_two_concatenated_comprehensions() {
    let source = indoc! {"
        out = test_sink()
        xs = [1, 2, 3]
        ys = [4, 5]
        out << sum([x for x in xs] ++ [y for y in ys])
    "};
    answers(source, "15", &["Memo", "Aggregate"]);
    let (_, planned) = dispatched(source, 1);
    assert!(
        planned
            .iter()
            .any(|plan| plan.name.starts_with("Aggregate") && plan.held && !plan.started),
        "the sum reads both arms' pushes: {planned:?}"
    );
}

/// A sum read inside another comprehension: the outer sum's pipeline reads the inner sum's and the
/// list's. The inner sum's push names every key of the outer sum's input, which the list's pushes
/// name too, so the outer sum holds the rows the list's pushes bring until the inner sum is
/// decided, and reads each once.
#[rstest_log::rstest]
fn a_comprehension_reading_a_sum(#[values(1, usize::MAX)] rows: usize) {
    answers(
        indoc! {"
            out = test_sink()
            ys = [1, 2]
            n = sum(ys)
            xs = [1, 2, 3]
            out << sum([x * n for x in xs])
        "},
        "18",
        &["Memo", "Aggregate"],
    );
    let (_, planned) = dispatched(
        indoc! {"
            out = test_sink()
            ys = [1, 2]
            n = sum(ys)
            xs = [1, 2, 3]
            out << sum([x * n for x in xs])
        "},
        rows,
    );
    assert!(
        planned.iter().any(|plan| plan.held),
        "the outer sum holds its rows until their inputs complete: {planned:?}"
    );
}

/// A sink is a pipeline of its own that no pipeline reads: it reads the pushes of the output memo
/// of a value.
#[test]
fn a_sink_reads_the_pushes_of_a_values_output_memo() {
    let source = indoc! {"
        out = test_sink()
        out << 1 + 2
    "};
    answers(source, "3", &["Memo", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    let sink = sink_of(&planned);
    assert!(sink.held, "{sink:?}");
}

/// The sink of a collection reads the pushes of the collection's output memo.
#[test]
fn a_sink_of_a_collection() {
    let source = indoc! {"
        out = test_sink()
        xs = [1, 2, 3]
        out << [x + 1 for x in xs]
    "};
    answers(source, "Function [ 2, 3, 4 ]", &["Memo", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    let sink = sink_of(&planned);
    assert!(sink.held, "{sink:?}");
}

/// Two sinks each run as a pipeline of their own, and the program is done once both are.
#[test]
fn two_sinks_each_run_as_a_pipeline_of_their_own() {
    let source = indoc! {"
        out = test_sink()
        other = test_sink()
        xs = [1, 2, 3]
        out << sum(xs)
        other << max(xs)
    "};
    for rows in [1, usize::MAX] {
        let (values, planned) = dispatched_into(source, rows, &["out", "other"]);
        assert_eq!(values, vec![Value::Int(6), Value::Int(3)], "{planned:?}");
        let sinks = planned
            .iter()
            .filter(|plan| plan.name.starts_with("SinkBreaker"))
            .count();
        assert_eq!(sinks, 2, "{planned:?}");
    }
}

/// The plan of the one sink's pipeline.
fn sink_of(planned: &[Planned]) -> &Planned {
    let [sink] = planned
        .iter()
        .filter(|plan| plan.name.starts_with("SinkBreaker"))
        .collect::<Vec<_>>()[..]
    else {
        panic!("one sink pipeline: {planned:?}")
    };
    sink
}

/// A loop's store is the breaker of a pipeline of its own: the loop over a literal is a source
/// pipeline, cut into morsels of positions, and the sink reads the store once it is terminal.
#[test]
fn a_loop_over_a_literal() {
    answers(
        indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                total += x
            out << total
        "},
        "6",
        &["InductionDriver", "SinkBreaker"],
    );
}

/// A guarded loop puts its conditional body and its driver in the dispatch graph.
#[test]
fn a_guarded_loop() {
    let source = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            if x > 1:
                total += x
        out << total
    "};
    answers(source, "5", &["InductionDriver", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    let kinds = |planned: &[Planned], kind: &str| {
        planned
            .iter()
            .filter(|plan| plan.name.starts_with(kind))
            .count()
    };
    let (_, unguarded) = dispatched(
        indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                total += x
            out << total
        "},
        1,
    );
    assert_eq!(kinds(&unguarded, "InductionDriver"), 1);
    assert_eq!(kinds(&planned, "InductionDriver"), 1);
    for kind in ["InductionDriver", "InductionStore"] {
        assert!(
            planned
                .iter()
                .find(|p| p.name.starts_with(kind))
                .unwrap()
                .started
        );
    }
    assert!(kinds(&planned, "Memo") > kinds(&unguarded, "Memo"));
}

/// A loop over a filtered list runs a round per position its source delivers: the positions
/// the filter drops run none, and a loop whose source delivers none runs no round.
#[rstest_log::rstest]
#[case::keeping_the_last(indoc! {"
    out = test_sink()
    total := 0
    for x in [x for x in [1, 2, 3] if x > 2]:
        total += x
    out << total
"}, "3")]
#[case::dropping_one_between(indoc! {"
    out = test_sink()
    total := 0
    for x in [x for x in [1, 2, 3, 4] if x > 1 and x != 3]:
        total += x
    out << total
"}, "6")]
#[case::dropping_the_last(indoc! {"
    out = test_sink()
    total := 0
    for x in [x for x in [1, 2, 3] if x < 3]:
        total += x
    out << total
"}, "3")]
#[case::dropping_every_one(indoc! {"
    out = test_sink()
    total := 0
    for x in [x for x in [1, 2, 3] if x > 5]:
        total += x
    out << total
"}, "0")]
#[case::over_an_empty_list(indoc! {"
    out = test_sink()
    total := 0
    for i in []:
        total += 1
    out << total
"}, "0")]
fn a_loop_over_a_filtered_list(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A loop over a let-bound list reads the list's memo, a pipeline beneath the store's cycle,
/// and its scope reads its input whole once that pipeline has finished.
#[test]
fn a_loop_over_a_let_bound_list() {
    let source = indoc! {"
        out = test_sink()
        xs = [1, 2, 3]
        total := 0
        for x in xs:
            total += x
        out << total
    "};
    answers(source, "6", &["Memo", "InductionDriver", "SinkBreaker"]);
}

/// A loop's total and a sum both feed the sink.
#[test]
fn a_loop_beside_a_sum() {
    answers(
        indoc! {"
            out = test_sink()
            ys = [4, 5]
            total := 0
            for x in [1, 2, 3]:
                total += x
            out << total + sum(ys)
        "},
        "15",
        &["InductionDriver", "Aggregate", "SinkBreaker"],
    );
}

/// A nested loop's readers run when their inputs change.
#[test]
fn a_nested_reader_waits_for_inputs() {
    let source = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                total += x * y
        out << total
    "};
    answers(source, "18", &["InductionDriver", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    let inner = &planned;
    assert!(
        inner.iter().any(|plan| plan.held),
        "a reader waits for its inputs: {planned:?}"
    );
}

/// Both nested stores run in the same graph.
#[test]
fn a_nested_loop() {
    let source = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                total += x * y
        out << total
    "};
    answers(source, "18", &["InductionDriver", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    assert!(
        planned
            .iter()
            .filter(|plan| plan.name.starts_with("InductionStore"))
            .count()
            == 2,
        "both stores run in the same graph: {planned:?}"
    );
}

/// The second loop's seed reads the first loop's store: a scope reads a scope.
#[test]
fn two_loops_in_sequence() {
    answers(
        indoc! {"
            out = test_sink()
            a := 0
            for x in [1, 2, 3]:
                a += x
            b := a
            for y in [1, 2]:
                b += y
            out << b
        "},
        "9",
        &["InductionDriver", "SinkBreaker"],
    );
}

/// The inner loop's seed reads the outer loop's position, so the nested store's seed reads a
/// pipeline of the outer scope.
#[test]
fn a_nested_loop_seeded_from_the_outer_position() {
    answers(
        indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2, 3]:
                count := x
                for y in [1, 2]:
                    count += y
                total += count
            out << total
        "},
        "15",
        &["InductionDriver", "SinkBreaker"],
    );
}

#[rstest_log::rstest]
#[case::over_let_bound_lists(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    ys = [1, 2]
    total := 0
    for x in xs:
        for y in ys:
            total += x * y
    out << total
"}, "18")]
#[case::with_an_accumulator_of_its_own(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2, 3]:
        count := 0
        for y in [1, 2]:
            count += y
        total += x * count
    out << total
"}, "18")]
#[case::over_rows_of_no_position(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2, 3]:
        for y in [y for y in [1, 2] if y > 5]:
            total += x * y
    out << total
"}, "0")]
#[case::guarded(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2, 3]:
        for y in [1, 2]:
            if x > y:
                total += x * y
    out << total
"}, "11")]
#[case::two_inner_loops_on_one_accumulator(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += x * y
        for y in [3, 4]:
            total += x + y
    out << total
"}, "29")]
#[case::nested_twice_over_one_let_bound_list(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in xs:
        for y in xs:
            for z in xs:
                total := total + x * y - z
    out << total
"}, "54")]
fn a_nested_loop_answers(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// Both decisions in the first inner row are idle. Its final read must still
/// supply the seed to the next outer iteration when the branches run concurrently.
#[test]
fn a_guarded_inner_loop_closes_an_idle_row_with_parallel_workers() {
    let source = indoc! {"
        out = test_sink()
        total := 0
        for x in [1, 2, 3]:
            for y in [1, 2]:
                if x > y:
                    total += x * y
        out << total
    "};
    for rows in [1, 3, usize::MAX] {
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let mut program =
            compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
        let _operators = ctx.take_operator_map();
        crate::interpreter::dispatcher::run_program_with_workers(&mut program, rows, 4).unwrap();
        let value = sink.value().unwrap();
        assert_eq!(value.as_function().as_slice()[0].output.to_string(), "11");
    }
}

/// A loop nested twice over nested collections: each inner loop iterates the element of the loop
/// around it. The middle loop's store closes a row once the innermost store states that row
/// complete, which it does once its body states every position beneath the row complete.
#[test]
fn a_loop_nested_twice_over_nested_collections() {
    answers(
        indoc! {"
            out = test_sink()
            acc := 0
            for xss in [[[1, 2], [3, 4]], [[5, 6], [7, 8]]]:
                for xs in xss:
                    for x in xs:
                        acc := acc + x
            out << acc
        "},
        "36",
        &["InductionDriver", "SinkBreaker"],
    );
}

/// A loop nested in a nested loop runs as a scope inside the scope of the loop around it, itself
/// inside the outermost loop's.
#[test]
fn a_loop_nested_twice() {
    answers(
        indoc! {"
            out = test_sink()
            total := 0
            for x in [1, 2]:
                for y in [1, 2]:
                    for z in [1, 2]:
                        total += x * y * z
            out << total
        "},
        "27",
        &["InductionDriver", "SinkBreaker"],
    );
}

/// A nested loop whose body aggregates a map of the inner position pulls the `MapAggregate` at each
/// position's path, which it restates: every level of its output is a level of its input.
#[rstest_log::rstest]
#[case::a_sum(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += sum([z * y for z in [1, 2]])
    out << total
"}, "18")]
#[case::a_max_beside_the_outer_position(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += max([z * y for z in xs]) + x
    out << total
"}, "24")]
fn a_nested_loop_aggregating_a_map_of_its_position(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A nested loop with a condition in its body, on the inner and on the outer position, plans a
/// loop scope.
#[rstest_log::rstest]
#[case::on_the_inner_position(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            if y > 1:
                total += y
    out << total
"}, "4")]
#[case::on_the_outer_position(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            if x > 1:
                total += y
    out << total
"}, "3")]
fn a_nested_loop_with_a_condition(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// Nested-loop bodies of the shapes the cases name: each plans a loop scope.
///
/// `a_comprehension_of_tuples` is pinned on its failure in a debug build as a known gap in type
/// inference: the filter's refinement over tuples built from the outer loop's position is built as
/// a dependent tuple none of whose components reads an earlier one. A build without debug
/// assertions answers it, and the pin comes off once inference builds the plain tuple.
#[rstest_log::rstest]
#[case::an_aggregate_of_a_list_outside_the_loops(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += sum(xs) * y
    out << total
"}, "36")]
#[case::a_record_of_two_aggregates(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    ws = [4, 5]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += max([z for z in xs]) - min([w for w in ws]) + y
    out << total
"}, "2")]
#[case::a_tuple_of_the_positions(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            t = (x, y)
            total += t.0 * t.1
    out << total
"}, "9")]
#[case::two_generators(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    ws = [4, 5]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += sum([z * w * y for z in xs for w in ws])
    out << total
"}, "324")]
#[case::a_sum_of_sums(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    ws = [4, 5]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += sum([sum([z * w for w in ws]) for z in xs]) * y
    out << total
"}, "324")]
#[case::an_inner_loop_with_a_condition(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            acc := 0
            for z in xs:
                if z > y:
                    acc += z
            total += acc
    out << total
"}, "16")]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "a dependent tuple with no component reading an earlier one")
)]
#[case::a_comprehension_of_tuples(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += sum([q.0 for q in [(y, z) for z in xs] if q.1 > 1])
    out << total
"}, "12")]
#[case::an_inner_source_of_sums_over_the_outer_position(indoc! {"
    out = test_sink()
    ws = [1, 2, 3]
    qs = [1, 2]
    total := 0
    for x in [1, 2]:
        acc := 0
        for z in [sum([w * x * q for w in ws]) for q in qs]:
            acc += z
        total += acc
    out << total
"}, "54")]
fn a_nested_loop_body_reading(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A loop nested over the rows of a list, the inner source being the outer element, so each
/// outer position has a domain of its own.
#[rstest_log::rstest]
#[case::reading_the_inner_position(indoc! {"
    out = test_sink()
    acc := 0
    for xs in [[1, 2], [3, 4]]:
        for x in xs:
            acc := acc + x
    out << acc
"}, "10")]
#[case::reading_nothing(indoc! {"
    out = test_sink()
    acc := 0
    for xs in [[1, 2], [3, 4]]:
        for x in xs:
            acc := acc + 7
    out << acc
"}, "28")]
fn a_loop_nested_over_rows(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A condition on the inner position of a loop nested over rows. Its body selects a field of the
/// record the inner drive renders, at a path, and the selector releases the drive's other field
/// at every path. The drive's push names the paths under which a cell is still held
/// (`keys_released_whole`), so the reader takes each path's selected field
/// (`src/interpreter/design-path-projections.md`, "Differences of nested guards").
#[rstest_log::rstest]
#[case::reading_the_inner_position(indoc! {"
    out = test_sink()
    acc := 0
    for xs in [[1, 2], [3, 4]]:
        for x in xs:
            acc := acc + (x if x > 1 else 0)
    out << acc
"}, "9")]
#[case::reading_a_sum_over_the_inner_position(indoc! {"
    out = test_sink()
    acc := 0
    for xs in [[1, 2], [3, 4]]:
        for x in xs:
            acc := acc + sum([z * x for z in [1, 2]])
    out << acc
"}, "30")]
fn a_condition_in_a_loop_nested_over_rows(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A function with a loop called from a comprehension keeps one store per enclosing row.
#[rstest_log::rstest]
#[case::one_loop(indoc! {"
    def fold_by(items) => Int:
        n := 0
        for x in items:
            n := n + x
        n

    [fold_by(r) for r in [[1, 2], [3, 4]]]
"}, "Function [ 3, 7 ]")]
#[case::a_nested_loop(indoc! {"
    def fold_by(items) => Int:
        n := 0
        for x in items:
            for y in [1, 2]:
                n := n + x * y
        n

    [fold_by(r) for r in [[1, 2], [3, 4]]]
"}, "Function [ 9, 21 ]")]
#[case::a_body_mapping_a_comprehension(indoc! {"
    def g(items) => Int:
        n := 0
        for x in items:
            n += sum([z * x for z in [1, 2]])
        n

    [g(r) for r in [[1, 2], [3, 4]]]
"}, "Function [ 9, 21 ]")]
fn a_store_per_row_of_a_comprehension(
    #[case] source: &str,
    #[case] expected: &str,
    #[values(1, 3, usize::MAX)] rows: usize,
) {
    let loaded = LoadedProgram::test(source);
    let mut ctx = GlobalContext::default();
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let run = run_program(&mut program, rows).unwrap_or_else(|refused| panic!("{refused}"));
    assert!(
        run.planned
            .iter()
            .any(|plan| plan.name.starts_with("InductionDriver")),
        "the comprehension has a planned induction driver: {:?}",
        run.planned
    );
    let sink = crate::interpreter::TestSink::default();
    crate::interpreter::DataSink::process(&sink, &run.main.expect("the run answers `main`"))
        .expect("a test sink takes every tile");
    let value = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    assert_eq!(value.to_string(), expected, "{source} at morsels of {rows}");
}

/// Compilation subscribes sinks without running them; the dispatcher delivers their values.
#[test]
fn compiling_a_program_does_not_execute_its_sinks() {
    let mut ctx = GlobalContext::default();
    let sink = ctx.register_test_sink("out");
    let mut program = compile_program(
        &mut ctx,
        &LoadedProgram::test("out = test_sink()\nout << 3\n"),
        Box::new(|| {}),
    )
    .unwrap();
    assert!(matches!(
        sink.value(),
        Err(crate::interpreter::test_sink::SinkReadError::NothingWritten)
    ));
    run_program(&mut program, 1).unwrap();
    assert!(sink.value().is_ok());
}

/// Of two loops in one loop's body, the first runs in the scope of the second, which reads its
/// result as its seed. Its store has one row level above its positions, the outer loop's, so its
/// rounds pull its cycle at the keys of level 1, where the map over a comprehension restates them,
/// although its scope runs two deep.
#[rstest_log::rstest]
#[case::one_row(indoc! {"
    out = test_sink()
    acc := 0
    for r in [1]:
        for x in [1]:
            acc += sum([z * x for z in [1]])
        for y in [1]:
            acc += y
    out << acc
"}, "2")]
#[case::two_rows(indoc! {"
    out = test_sink()
    acc := 0
    for r in [1, 2]:
        for x in [1, 2]:
            acc += sum([z * x for z in [1, 2]])
        for y in [1, 2]:
            acc += y * r
    out << acc
"}, "27")]
fn a_map_in_the_first_of_two_inner_loops(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["InductionDriver", "SinkBreaker"]);
}

/// A transaction store of one writer is the breaker of a pipeline of its own; its input is the
/// writer's source, cut into morsels of items, and the sink reads the store once it is terminal.
#[rstest_log::rstest]
#[case::a_counter(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [10, 20, 30]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "40")]
// The last item is denied: a deny commits nothing and progresses through the source's release.
#[case::a_grant_then_a_deny(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [70, 50]:
        with begin():
            if pool >= r:
                pool := pool - r
    out << await_final(pool)
"}, "30")]
// An item after the denied one, which the deny leaves the store unchanged for.
#[case::a_deny_then_an_item(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [50, 70, 10]:
        with begin():
            if pool >= r:
                pool := pool - r
    out << await_final(pool)
"}, "40")]
// No item reaches the writer.
#[case::over_no_item(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [r for r in [10, 20] if r > 50]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "100")]
fn a_transaction(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["Commit", "SinkBreaker"]);
}

/// A transaction store whose seed reads a pipeline: a sum, and the final value of another
/// transaction store, as phase separation seeds one (`docs/chl-spec.md`, "8.6 `await_final`").
/// The store reads its seed by pull when it opens, so a push from the seed's pipeline stops in
/// front of the store, and the store's pipeline reads it.
#[rstest_log::rstest]
#[case::a_sum(indoc! {"
    out = test_sink()
    ys = [1, 2]
    pool: Cell(Int) := sum(ys)
    for r in [1, 2]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "0")]
#[case::another_stores_final_value(indoc! {"
    out = test_sink()
    a: Cell(Int) := 100
    for r in [1, 2]:
        with begin():
            a := a - r
    b: Cell(Int) := await_final(a)
    for s in [1, 2]:
        with begin():
            b := b + s
    out << await_final(b)
"}, "100")]
fn a_transaction_seeded_from_a_pipeline(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["Commit", "SinkBreaker"]);
}

/// A transaction store of several writers is the breaker of one pipeline per writer, each
/// consuming its writer's source.
#[rstest_log::rstest]
// Both writers contend for one key: the first commits and the second denies.
#[case::contending(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [60]:
        with begin():
            if pool >= r:
                pool := pool - r
    for r in [60]:
        with begin():
            if pool >= r:
                pool := pool - r
    out << await_final(pool)
"}, "40")]
// Writer 0 denies its second item at the pool its first item leaves, 20, which it decides
// before its first item commits: the deny stands only once decided again at that pool.
#[case::a_deny_decided_ahead_of_a_commit(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 10
    for r in [-10, 15]:
        with begin():
            if pool >= r:
                pool := pool - r
    for r in [0]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "5")]
// Three writers contend for one key.
#[case::three_writers(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [30, 30]:
        with begin():
            pool := pool - r
    for r in [20]:
        with begin():
            pool := pool - r
    for r in [r for r in [40, 5] if r > 10]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "-20")]
// Writer 0 reads its items from a let-bound list, whose memo is a pipeline its store's pipeline
// reads whole.
#[case::a_writer_over_a_pipeline(indoc! {"
    out = test_sink()
    rs = [10, 20]
    pool: Cell(Int) := 100
    for r in rs:
        with begin():
            pool := pool - r
    for r in [5]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "65")]
// Each writer writes a key of its own.
#[case::disjoint(indoc! {"
    out = test_sink()
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    for r in [1, 2, 3]:
        with begin():
            a := a + r
    for r in [10, 20]:
        with begin():
            b := b + r
    out << await_final(a) + await_final(b)
"}, "36")]
#[case::seeded_from_a_pipeline(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum([y * 2 for y in [1, 2]]) + 100
    for r in [60]:
        with begin():
            pool := pool - r
    for r in [50]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "-4")]
#[case::seeded_from_a_sum(indoc! {"
    out = test_sink()
    ys = [1, 2]
    pool: Cell(Int) := sum(ys)
    for r in [1]:
        with begin():
            pool := pool - r
    for r in [1]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "1")]
#[case::a_writer_over_a_concatenation(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [1, 2] ++ [3]:
        with begin():
            pool := pool - r
    for r in [5]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "89")]
#[case::two_writers_over_concatenations(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in [1] ++ [2, 3]:
        with begin():
            pool := pool - r
    for r in [10] ++ [20]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, "64")]
fn a_transaction_store_of_several_writers(#[case] source: &str, #[case] expected: &str) {
    answers(source, expected, &["Commit", "SinkBreaker"]);
    let (_, planned) = dispatched(source, 1);
    let writers = source.matches("with begin()").count();
    let stores = source.matches(": Cell(").count();
    assert_eq!(
        planned
            .iter()
            .filter(|p| p.name.starts_with("TransactWriter"))
            .count(),
        writers
    );
    assert_eq!(
        planned
            .iter()
            .filter(|plan| plan.name.starts_with("Commit"))
            .count(),
        stores,
        "each independent store has one commit pipeline: {planned:?}"
    );
}

/// Final balances admitted by serially attempting every withdrawal in any order.
fn serial_withdrawal_balances(
    balance: i64,
    remaining: &mut Vec<i64>,
    answers: &mut std::collections::BTreeSet<i64>,
) {
    if remaining.is_empty() {
        answers.insert(balance);
        return;
    }
    for at in 0..remaining.len() {
        let amount = remaining.remove(at);
        serial_withdrawal_balances(
            if amount <= balance {
                balance - amount
            } else {
                balance
            },
            remaining,
            answers,
        );
        remaining.insert(at, amount);
    }
}

/// Conflicting writers serialize without comparing their source domains. The result is one
/// admitted by a serial execution of all withdrawals, with no overdraft or lost transaction.
#[rstest_log::rstest]
#[case::a_uint_writer_beside_a_concatenation("", "[60] ++ [10]", "[50]")]
#[case::a_concatenation_beside_a_uint_writer("", "[50]", "[60] ++ [10]")]
#[case::two_concatenations("", "[60] ++ [10]", "[50] ++ [5]")]
#[case::uint_items_beside_a_concatenation("", "[60] ++ [10]", "[50, 30]")]
#[case::concatenations_of_different_depth("xs = [60] ++ [10]", "xs ++ [5]", "[50] ++ [20]")]
#[case::three_sides_beside_two("", "[60] ++ [10] ++ [5]", "[50] ++ [20]")]
#[case::record_beside_uint("", "[r + y for r in [60, 10] for y in [0]]", "[50]")]
#[case::uint_beside_record("", "[50]", "[r + y for r in [60, 10] for y in [0]]")]
#[case::two_records(
    "",
    "[r + y for r in [60, 10] for y in [0]]",
    "[r + y for r in [50, 5] for y in [0]]"
)]
#[case::records_of_different_widths(
    "",
    "[r + y for r in [60, 10] for y in [0]]",
    "[r + y for r in [50, 5] for y in [0, 0]]"
)]
#[case::record_beside_tagged("", "[r + y for r in [60, 10] for y in [0]]", "[50] ++ [5]")]
#[case::records_of_different_arities(
    "",
    "[r + y for r in [60, 10] for y in [0]]",
    "[r + y + z for r in [50, 5] for y in [0] for z in [0, 0]]"
)]
fn several_writers_serialize_ready_proposals(
    #[case] prelude: &str,
    #[case] first: &str,
    #[case] second: &str,
    #[values(1, 2, usize::MAX)] rows: usize,
) {
    let source = formatdoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        {prelude}
        for r in {first}:
            with begin():
                if pool >= r:
                    pool := pool - r
        for r in {second}:
            with begin():
                if pool >= r:
                    pool := pool - r
        out << await_final(pool)
    "};
    let amounts = |items: &str| {
        let pure = formatdoc! {r#"
            out = test_sink()
            {prelude}
            out << {items}
        "#};
        dispatched(&pure, rows)
            .0
            .as_function()
            .iter()
            .map(|binding| {
                let Value::Int(amount) = binding.output else {
                    panic!("integer withdrawal")
                };
                amount
            })
            .collect::<Vec<_>>()
    };
    let mut withdrawals = amounts(first);
    withdrawals.extend(amounts(second));
    let mut possible = std::collections::BTreeSet::new();
    serial_withdrawal_balances(100, &mut withdrawals, &mut possible);
    let actual = dispatched(&source, rows).0;
    let Value::Int(balance) = actual else {
        panic!("integer balance: {actual}")
    };
    assert!(
        possible.contains(&balance),
        "{source} at morsels of {rows}: {balance}, admitted {possible:?}"
    );
}

/// Writers of different lengths commit every withdrawal once in one serial history.
#[rstest_log::rstest]
fn two_ready_writers_over_sources_of_different_lengths(#[values(1, 2, usize::MAX)] rows: usize) {
    let source = indoc! {"
        a = test_sink()
        b = test_sink()
        pool: Cell(Int) := 100
        for r in [10, 20, 30]:
            with begin():
                pool := pool - r
                a << pool
        for r in [1]:
            with begin():
                pool := pool - r
                b << pool
    "};
    let mut ctx = GlobalContext::default();
    let sinks = [ctx.register_test_sink("a"), ctx.register_test_sink("b")];
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    run_program(&mut program, rows).unwrap_or_else(|refused| panic!("{refused}"));
    assert!(program.done.try_recv().is_ok(), "both sinks are done");
    let written: Vec<Vec<(u64, i64)>> = sinks
        .iter()
        .map(|sink| keyed_ints(&sink.value().expect("the sink holds a value")))
        .collect();
    // A reply is keyed by its item, and a site commits its items in order, so each site's pool
    // falls with its items.
    for values in &written {
        assert!(
            values
                .windows(2)
                .all(|w| w[0].0 < w[1].0 && w[0].1 > w[1].1),
            "{source} at morsels of {rows}: {values:?}"
        );
    }
    // Every withdrawal lowers the pool, so the serial history is the replies by falling pool.
    // The fixture's amounts are positive, which that order rests on.
    let mut commits: Vec<_> = written
        .iter()
        .enumerate()
        .flat_map(|(site, values)| values.iter().map(move |&(_, pool)| (pool, site)))
        .collect();
    commits.sort_by(|a, b| b.cmp(a));
    let mut amounts = [Vec::new(), Vec::new()];
    let mut previous = 100;
    for &(pool, site) in &commits {
        amounts[site].push(previous - pool);
        previous = pool;
    }
    amounts[0].sort();
    assert_eq!(amounts, [vec![10, 20, 30], vec![1]]);
    assert_eq!(previous, 39);
}

/// A loop over a live source runs in a scope whose pipeline the run notifies of the positions each
/// delivery adds, and answers once the source yields everything. Each case's `expected` holds its
/// answers over [`deliveries`], in that order.
#[rstest_log::rstest]
#[case::flat(indoc! {"
    out = test_sink()
    total := 0
    for x in source1():
        total += x
    out << total
"}, [15, 55, 15])]
#[case::filtered(indoc! {"
    out = test_sink()
    total := 0
    for x in source1():
        if x > 2:
            total += x
    out << total
"}, [12, 52, 12])]
#[case::over_a_nested_loop(indoc! {"
    out = test_sink()
    total := 0
    for x in source1():
        for y in [1, 2]:
            total += x * y
    out << total
"}, [45, 165, 45])]
#[case::nested_over_the_source(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        for y in source1():
            total += x * y
    out << total
"}, [45, 165, 45])]
fn a_loop_over_a_live_source(
    #[case] source: &str,
    #[case] expected: [i64; 3],
    #[values(1, usize::MAX)] rows: usize,
) {
    for ((delivery, batches), expected) in deliveries().into_iter().zip(expected) {
        let (value, planned) = dispatched_live(source, rows, batches);
        assert_eq!(value, Value::Int(expected), "over {delivery}");
        assert!(
            planned.iter().any(|plan| plan.external_inputs > 0),
            "the graph has a pipeline observing the live input over {delivery}: {planned:?}"
        );
    }
}

/// The deliveries of `source1` a test runs each case over, each named by the function that makes
/// it.
fn deliveries() -> [(&'static str, Vec<Batch>); 3] {
    [
        ("two_batches()", two_batches()),
        ("one_key_batches(10)", one_key_batches(10)),
        (
            "with_an_empty_last_delivery()",
            with_an_empty_last_delivery(),
        ),
    ]
}

/// A loop or a transaction over a live source whose drive reads past positions it runs no round
/// or attempt at: positions a filter on the drive's source drops, and keys a delivery calls
/// complete and holds nothing at while more are to come. The drive states them complete, so the
/// store releases them in the pass that delivered them.
#[rstest_log::rstest]
#[case::a_filter_on_the_drive_s_source(
    indoc! {"
        out = test_sink()
        total := 0
        for x in [y for y in source1() if y > 2]:
            total += x
        out << total
    "},
    one_key_batches(10),
    52,
)]
#[case::absent_keys_in_a_loop(
    indoc! {"
        out = test_sink()
        total := 0
        for x in source1():
            total += x
        out << total
    "},
    with_absent_keys(),
    19,
)]
#[case::absent_keys_in_a_transaction(
    indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
        out << await_final(pool)
    "},
    with_absent_keys(),
    81,
)]
#[case::absent_keys_in_a_transaction_beside_a_ready_writer(
    indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in [10, 20]:
            with begin():
                pool := pool - r
        for r in source1():
            with begin():
                pool := pool - r
        out << await_final(pool)
    "},
    with_absent_keys(),
    51,
)]
#[case::an_item_ahead_of_its_completion(
    indoc! {"
        out = test_sink()
        total := 0
        for x in source1():
            total += x
        out << total
    "},
    with_an_item_ahead_of_its_completion(),
    8,
)]
#[case::an_item_ahead_of_its_completion_in_a_transaction(
    indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
        out << await_final(pool)
    "},
    with_an_item_ahead_of_its_completion(),
    92,
)]
#[case::two_items_ahead_of_their_completion_in_a_transaction(
    indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
        out << await_final(pool)
    "},
    with_two_items_ahead_of_their_completion(),
    90,
)]
fn a_drive_over_a_live_source_reads_past_empty_positions(
    #[case] source: &str,
    #[case] batches: Vec<Batch>,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(source, rows, batches);
    assert_eq!(value, Value::Int(expected));
}

/// A loop over a let-bound map of a live source reads the map's `Memo`, the pipeline the run
/// notifies of each delivery. The map's keys reach the loop's drive as its positions, so the loop's
/// scope is notified of each delivery as rounds too, and holds it until the `Memo` has decided it.
#[rstest_log::rstest]
#[case::two_batches(two_batches(), 30)]
#[case::one_key_batches(one_key_batches(10), 110)]
fn a_loop_over_a_let_bound_map_of_a_live_source(
    #[case] batches: Vec<Batch>,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        ys = [x * 2 for x in source1()]
        total := 0
        for y in ys:
            total += y
        out << total
    "};
    let (value, planned) = dispatched_live(source, rows, batches);
    assert_eq!(value, Value::Int(expected));
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("Memo")),
        "the map's `Memo` is a live pipeline: {planned:?}"
    );
    assert!(
        planned
            .iter()
            .any(|plan| plan.name.starts_with("InductionDriver") && plan.held),
        "the driver takes deliveries from the memo: {planned:?}"
    );
}

/// A transaction over a live source is a pipeline the run notifies of the items each delivery adds,
/// committed in order, and `await_final` answers once the source yields everything. Each case's
/// `expected` holds its answers over [`deliveries`], in that order.
#[rstest_log::rstest]
#[case::every_item(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for r in source1():
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, [85, 45, 85])]
#[case::with_denies(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 10
    for r in source1():
        with begin():
            if pool >= r:
                pool := pool - r
    out << await_final(pool)
"}, [0, 0, 0])]
fn a_transaction_over_a_live_source(
    #[case] source: &str,
    #[case] expected: [i64; 3],
    #[values(1, usize::MAX)] rows: usize,
) {
    for ((delivery, batches), expected) in deliveries().into_iter().zip(expected) {
        let (value, planned) = dispatched_live(source, rows, batches);
        assert_eq!(value, Value::Int(expected), "over {delivery}");
        assert!(
            planned
                .iter()
                .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("TransactDriver")),
            "the transaction store is the live source pipeline over {delivery}: {planned:?}"
        );
    }
}

/// Two writers of one transaction store over one live source: each writer's pipeline is a live
/// source pipeline the run notifies of the items each delivery adds. Neither writer denies, so the
/// store's final value is 1000 less three times the items' sum whatever the order of the commits.
#[rstest_log::rstest]
#[case::two_batches(two_batches(), 955)]
#[case::one_key_batches(one_key_batches(10), 835)]
#[case::with_an_empty_last_delivery(with_an_empty_last_delivery(), 955)]
fn two_writers_over_a_live_source(
    #[case] batches: Vec<Batch>,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 1000
        for r in source1():
            with begin():
                pool := pool - r
        for r in source1():
            with begin():
                pool := pool - 2 * r
        out << await_final(pool)
    "};
    let (value, planned) = dispatched_live(source, rows, batches);
    assert_eq!(value, Value::Int(expected));
    assert_eq!(
        planned
            .iter()
            .filter(|plan| plan.external_inputs > 0 && plan.name.starts_with("TransactDriver"))
            .count(),
        2,
        "each writer's pipeline is a live source pipeline: {planned:?}"
    );
}

/// Check the serial store reads and the multiset of each writer's withdrawals. A feed written
/// from several sites is keyed by each site's tag, in the sites' order, and the item it answered.
fn assert_serial_withdrawals(written: &Value, initial: i64, expected: &[Vec<i64>]) -> i64 {
    let mut fed: Vec<_> = written
        .as_function()
        .iter()
        .map(|binding| {
            let (Value::Union { tag, inner }, Value::Int(pool)) = (&binding.input, &binding.output)
            else {
                panic!("tagged commit feed: {binding:?}")
            };
            (tag.to_string(), (**inner).clone(), *pool)
        })
        .collect();
    let mut tags: Vec<_> = fed.iter().map(|(tag, _, _)| tag.clone()).collect();
    tags.sort();
    tags.dedup();
    assert_eq!(tags.len(), expected.len(), "{written:?}");
    // Every withdrawal lowers the pool, so the serial history is the replies by falling pool.
    // The callers' amounts are positive, which that order rests on.
    fed.sort_by_key(|(_, _, pool)| std::cmp::Reverse(*pool));
    let mut amounts = vec![Vec::new(); expected.len()];
    let mut previous = initial;
    for (tag, _, pool) in &fed {
        let site = tags.binary_search(tag).expect("a tag of the feed");
        amounts[site].push(previous - pool);
        previous = *pool;
    }
    for (mut actual, mut expected) in amounts.into_iter().zip(expected.iter().cloned()) {
        actual.sort();
        expected.sort();
        assert_eq!(actual, expected, "{written:?}");
    }
    previous
}

/// Both writers commit every arrived product row before the next source delivery. Their commits
/// form one serial history; each writer withdraws each delivered amount exactly once.
#[rstest_log::rstest]
#[case::uint("source1()", 1, 1)]
#[case::live_outer_product("[r + y for r in source1() for y in [0, 0]]", 2, 1)]
#[case::live_inner_product("[r + y for y in [0, 0] for r in source1()]", 2, 1)]
#[case::filtered_outer_product("[r + y for r in source1() for y in [0, 0] if r > 2]", 2, 3)]
#[case::filtered_inner_product("[r + y for y in [0, 0] for r in source1() if r > 2]", 2, 3)]
fn live_writers_commit_ready_product_rows(
    #[case] items: &str,
    #[case] multiplicity: usize,
    #[case] minimum: i64,
    #[values(two_batches(), one_key_batches(5))] batches: Vec<Batch>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = formatdoc! {"
        out = test_sink()
        pool: Cell(Int) := 1000
        for r in {items}:
            with begin():
                pool := pool - r
                out << pool
        for r in {items}:
            with begin():
                pool := pool - r
                out << pool
    "};
    let mut delivered = 0;
    let partial_counts: Vec<_> = batches
        .iter()
        .map(|(entries, _)| {
            delivered += entries
                .iter()
                .filter(|(_, value)| matches!(value, Value::Int(amount) if *amount >= minimum))
                .count();
            delivered * multiplicity * 2
        })
        .collect();
    let mut idle = 0;
    let (written, _) = dispatched_live_observed(&source, rows, batches, |sink, _| {
        let partial = sink.written_so_far();
        let count = match &partial {
            Ok(value) => value.as_function().len(),
            Err(crate::interpreter::test_sink::SinkReadError::NothingWritten) => 0,
            Err(error) => panic!("valid partial feed: {error:?}"),
        };
        assert_eq!(count, partial_counts[idle], "delivery {idle}: {partial:?}");
        idle += 1;
    });
    let expected: Vec<_> = (minimum..=5)
        .flat_map(|r| std::iter::repeat_n(r, multiplicity))
        .collect();
    let final_balance = 1000 - expected.iter().sum::<i64>() * 2;
    assert_eq!(
        assert_serial_withdrawals(&written, 1000, &[expected.clone(), expected]),
        final_balance
    );
}

/// A ready writer progresses while its sibling waits for a product dimension. Subsequent
/// deliveries grow both dimensions without closing either source or replaying an old product row.
#[rstest_log::rstest]
fn a_live_product_writer_beside_an_independent_ready_writer(
    #[values(1, usize::MAX)] rows: usize,
    #[values(false, true)] close_left_first: bool,
) {
    use crate::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let mut ctx = GlobalContext::default();
    let feeds: Vec<_> = ["source1", "source2"]
        .into_iter()
        .map(|name| {
            let source = TestDataSource::new(
                name,
                crate::ccl::Type::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            );
            ctx.register_source(source.clone());
            source
        })
        .collect();
    let sink = ctx.register_test_sink("out");
    let text = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 1000
        for r in [x * y for x in source1() for y in source2()]:
            with begin():
                pool := pool - r
                out << pool
        for r in source1():
            with begin():
                pool := pool - r
                out << pool
    "};
    let loaded = LoadedProgram::test(text);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap();
    let _operators = ctx.take_operator_map();
    let deliver = |side: usize, key: u64, value: i64| {
        let mut source = feeds[side].write().unwrap_or_else(PoisonError::into_inner);
        source.add_data(&[(Value::UInt(key), Value::Int(value))]);
        source.set_yield_predicate(Predicate::at_or_below(Value::UInt(key)));
    };
    deliver(0, 0, 2);
    let mut idle = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        let partial = sink
            .written_so_far()
            .expect("ready commits before another source delivers");
        assert_eq!(
            partial.as_function().len(),
            [1, 2, 4, 6, 6][idle],
            "delivery {idle}: {partial:?}"
        );
        match idle {
            0 => deliver(1, 0, 3),
            1 => deliver(0, 1, 5),
            2 => deliver(1, 1, 7),
            3 => feeds[usize::from(!close_left_first)]
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(Predicate::True),
            4 => feeds[usize::from(close_left_first)]
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(Predicate::True),
            _ => panic!("run waits after both sources close"),
        }
        idle += 1;
    })
    .unwrap();
    assert_eq!(idle, 5);
    assert!(program.done.try_recv().is_ok());
    assert_eq!(
        assert_serial_withdrawals(
            &sink.value().unwrap(),
            1000,
            &[vec![6, 14, 15, 35], vec![2, 5]]
        ),
        923
    );
}

/// Live `TestDataSource`s named `names`, registered with `ctx`, each of `Int`s keyed by `UInt`.
fn live_int_sources(
    ctx: &mut GlobalContext,
    names: &[&str],
) -> Vec<crate::ccl::SourceDefinition<TestDataSource>> {
    use crate::interpreter::{BaseType, Extent, TestDataSource};
    names
        .iter()
        .map(|name| {
            let source = TestDataSource::new(
                name,
                crate::ccl::Type::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            );
            ctx.register_source(source.clone());
            source
        })
        .collect()
}

/// Hand `source` the value `value` at `key`, with every key through `key` called complete.
fn deliver_one(source: &crate::ccl::SourceDefinition<TestDataSource>, key: u64, value: i64) {
    let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
    source.add_data(&[(Value::UInt(key), Value::Int(value))]);
    source.set_yield_predicate(crate::interpreter::Predicate::at_or_below(Value::UInt(key)));
}

/// A ready writer commits its whole source while its sibling's live source is idle, and the
/// store stays unsettled: `await_final` writes nothing until the sibling's source yields
/// everything. The sibling's delivery and close then commit the rest and settle the store.
#[rstest_log::rstest]
fn a_ready_writer_commits_beside_an_idle_sibling_and_the_last_to_finish_settles_the_store(
    #[values(1, usize::MAX)] rows: usize,
) {
    let mut ctx = GlobalContext::default();
    let feeds = live_int_sources(&mut ctx, &["source1"]);
    let commits = ctx.register_test_sink("out");
    let settled = ctx.register_test_sink("settled");
    let text = indoc! {"
        out = test_sink()
        settled = test_sink()
        pool: Cell(Int) := 100
        for r in [10, 20]:
            with begin():
                pool := pool - r
                out << pool
        for r in source1():
            with begin():
                pool := pool - r
                out << pool
        settled << await_final(pool)
    "};
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(text), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{text} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let mut idle = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        match idle {
            0 => {
                let written = commits
                    .written_so_far()
                    .expect("the ready writer commits while its sibling is idle");
                let mut pools: Vec<_> = written
                    .as_function()
                    .iter()
                    .map(|binding| binding.output.as_int())
                    .collect();
                pools.sort();
                assert_eq!(pools, [70, 90], "{written:?}");
                // The store is not final while a writer's source is open, so `await_final` has
                // nothing complete to write.
                assert_eq!(
                    settled.written_so_far().map(|written| written.to_string()),
                    Err(crate::interpreter::SinkReadError::NothingWritten),
                    "the store is not settled while a writer's source is open"
                );
                deliver_one(&feeds[0], 0, 5);
            }
            1 => feeds[0]
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(crate::interpreter::Predicate::True),
            _ => panic!("the run waits after the source closes"),
        }
        idle += 1;
    })
    .unwrap();
    assert_eq!(idle, 2);
    let Value::Function(bindings) = settled.value().expect("the store settles") else {
        panic!("a keyed sink")
    };
    assert_eq!(bindings[0].output, Value::Int(65));
}

/// Three live writers draw from one pool through one key, their items delivered one at a time
/// and interleaved, while a sink in each writer's block reads every commit and releases it. Each
/// withdrawal lands once, in one serial history, and the pool settles at 100 less the 118
/// withdrawn.
#[rstest_log::rstest]
fn interleaved_live_writers_keep_every_withdrawal(#[values(1, usize::MAX)] rows: usize) {
    let mut ctx = GlobalContext::default();
    let feeds = live_int_sources(&mut ctx, &["source1", "source2", "source3"]);
    let commits = ctx.register_test_sink("out");
    let settled = ctx.register_test_sink("settled");
    let text = indoc! {"
        out = test_sink()
        settled = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
                out << pool
        for r in source2():
            with begin():
                pool := pool - r
                out << pool
        for r in source3():
            with begin():
                pool := pool - r
                out << pool
        settled << await_final(pool)
    "};
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(text), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{text} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    // (source, key, amount), in delivery order: writer 1 takes 10, 20, 30 and 40, writer 2 takes
    // 1, 2 and 3, writer 3 takes 5 and 7.
    let deliveries = [
        (0, 0, 10),
        (0, 1, 20),
        (1, 0, 1),
        (2, 0, 5),
        (0, 2, 30),
        (1, 1, 2),
        (2, 1, 7),
        (0, 3, 40),
        (1, 2, 3),
    ];
    let (first, rest) = deliveries.split_first().expect("a delivery");
    deliver_one(&feeds[first.0], first.1, first.2);
    let mut next = rest.iter();
    let mut closed = false;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || match next
        .next()
    {
        Some(&(source, key, amount)) => deliver_one(&feeds[source], key, amount),
        None => {
            assert!(!closed, "the run waits after every source closes");
            closed = true;
            for feed in &feeds {
                feed.write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(crate::interpreter::Predicate::True);
            }
        }
    })
    .unwrap();
    let written = commits.value().expect("every commit is written");
    assert_eq!(
        assert_serial_withdrawals(
            &written,
            100,
            &[vec![10, 20, 30, 40], vec![1, 2, 3], vec![5, 7]]
        ),
        -18
    );
    let Value::Function(bindings) = settled.value().expect("the store settles") else {
        panic!("a keyed sink")
    };
    assert_eq!(bindings[0].output, Value::Int(-18));
}

/// A concatenation writer progresses beside a live writer without comparing their keys.
#[rstest_log::rstest]
fn a_writer_over_a_concatenation_beside_one_over_a_live_source(
    #[values(two_batches(), one_key_batches(5))] batches: Vec<Batch>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
                out << pool
        for r in [1] ++ [2]:
            with begin():
                pool := pool - r
                out << pool
    "};
    let (written, _) = dispatched_live_written(source, rows, batches);
    assert_eq!(
        assert_serial_withdrawals(&written, 100, &[vec![1, 2, 3, 4, 5], vec![1, 2]]),
        82
    );
}

/// A feed inside a transaction over a live source reads the store's decided stream, which the
/// store pushes as each consume decides it, so the sink holds part of the stream before the source
/// yields everything.
///
/// The sink holds the pool after each commit, keyed by the item the commit answered.
#[rstest_log::rstest]
#[case::two_batches(two_batches(), vec![(0, 99), (1, 97), (2, 94), (3, 90), (4, 85)])]
#[case::one_key_batches(
    one_key_batches(10),
    vec![(0, 99), (1, 97), (2, 94), (3, 90), (4, 85), (5, 79), (6, 72), (7, 64), (8, 55), (9, 45)],
)]
fn a_feed_inside_a_transaction_over_a_live_source(
    #[case] batches: Vec<Batch>,
    #[case] expected: Vec<(u64, i64)>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in source1():
            with begin():
                pool := pool - r
                out << pool
    "};
    let expected_before_next_delivery: Vec<_> = batches
        .iter()
        .take(batches.len() - 1)
        .scan(0, |delivered, (entries, _)| {
            *delivered += entries.len();
            Some(expected[..*delivered].to_vec())
        })
        .collect();
    let mut written_before_next_delivery = Vec::new();
    let (written, _) = dispatched_live_observed(source, rows, batches, |sink, _| {
        assert_eq!(
            sink.value(),
            Err(crate::interpreter::SinkReadError::Incomplete),
            "the feed stays open until the source ends"
        );
        let partial = sink
            .written_so_far()
            .expect("the delivery's feed rows reach the sink before the next delivery");
        written_before_next_delivery.push(keyed_ints(&partial));
    });
    assert_eq!(keyed_ints(&written), expected);
    assert_eq!(
        written_before_next_delivery, expected_before_next_delivery,
        "each delivery's commits reach the sink before the next"
    );
}

/// A feed out of a loop over a live source reads the loop's store, which pushes the positions its
/// rounds decide, so the sink holds part of the feed before the source yields everything.
#[rstest_log::rstest]
#[case::two_batches(two_batches(), vec![(0, 1), (1, 3), (2, 6), (3, 10), (4, 15)])]
#[case::one_key_batches(one_key_batches(4), vec![(0, 1), (1, 3), (2, 6), (3, 10)])]
fn a_feed_out_of_a_loop_over_a_live_source(
    #[case] batches: Vec<Batch>,
    #[case] expected: Vec<(u64, i64)>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        n := 0
        for x in source1():
            n := n + x
            out << n
    "};
    let expected_before_next_delivery: Vec<_> = batches
        .iter()
        .take(batches.len() - 1)
        .scan(0, |delivered, (entries, _)| {
            *delivered += entries.len();
            Some(expected[..*delivered].to_vec())
        })
        .collect();
    let mut written_before_next_delivery = Vec::new();
    let (written, _) = dispatched_live_observed(source, rows, batches, |sink, _| {
        assert_eq!(
            sink.value(),
            Err(crate::interpreter::SinkReadError::Incomplete),
            "the feed stays open until the source ends"
        );
        let partial = sink
            .written_so_far()
            .expect("the delivery's feed rows reach the sink before the next delivery");
        written_before_next_delivery.push(keyed_ints(&partial));
    });
    assert_eq!(keyed_ints(&written), expected);
    assert_eq!(
        written_before_next_delivery, expected_before_next_delivery,
        "each delivery's positions reach the sink before the next"
    );
}

/// A loop over a let-bound list of a live source steps at each position the list has decided,
/// before the source yields everything: the list's memo pushes its decided keys, which the drive
/// reads by pull, and the entry in front of the drive's source records them as
/// decided positions. What shows the steps is the store's decided region at each idle, which grows
/// a delivery at a time; the values it holds shrink where its readers release them.
#[rstest_log::rstest]
fn a_loop_over_a_let_bound_live_list_steps_before_the_source_ends(
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        xs = [x for x in source1()]
        n := 0
        for x in xs:
            n := n + x
            out << n
    "};
    fn decided_by_store(producer: &dyn TileProducer) -> Option<crate::interpreter::TileGuard> {
        if producer.name().starts_with("InductionStore") {
            return producer.as_breaking().map(|store| store.complete());
        }
        let mut decided = None;
        producer.visit_chain_inputs(&mut |_, input| {
            decided = decided.take().or_else(|| decided_by_store(input));
        });
        decided
    }
    let mut decided = Vec::new();
    let (value, _) = dispatched_live_observed(source, rows, one_key_batches(4), |_, root| {
        let mut root = root.write().unwrap_or_else(PoisonError::into_inner);
        let producer = root.as_mut().expect("a root holds its producer");
        decided.push(decided_by_store(producer.as_mut()).expect("the sink reads the loop's store"));
    });
    assert_eq!(keyed_ints(&value), [(0, 1), (1, 3), (2, 6), (3, 10)]);
    assert!(
        decided.windows(2).all(|pair| {
            super::guard_minus(&pair[0], &pair[1]).is_empty()
                && !super::guard_minus(&pair[1], &pair[0]).is_empty()
        }),
        "the store steps at each delivery, before the source yields everything: {decided:?}"
    );
}

/// A transaction over a let-bound list reads the list's memo along two paths inside its cycle,
/// the writer's and the body's, and reads it once.
#[test]
fn a_transaction_over_a_let_bound_list() {
    answers(
        indoc! {"
            out = test_sink()
            rs = [10, 20, 30]
            pool: Cell(Int) := 100
            for r in rs:
                with begin():
                    pool := pool - r
            out << await_final(pool)
        "},
        "40",
        &["Memo", "Commit", "SinkBreaker"],
    );
}

/// A guarded loop over a let-bound list reads the list's memo along every path its filter reads
/// the drive by, and reads it once.
#[test]
fn a_guarded_loop_over_a_let_bound_list() {
    answers(
        indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            total := 0
            for x in xs:
                if x > 1:
                    total += x
            out << total
        "},
        "5",
        &["Memo", "InductionDriver", "SinkBreaker"],
    );
}

/// A sink fed from two sites holds a tagged union of its feeds, which the run sends it arm by
/// arm: the run's last pull closes the arms' statements over the union (`Tile::closed_over`),
/// so the sink is done and holds both arms.
#[rstest_log::rstest]
fn a_sink_fed_from_two_sites(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {r#"
        m = map([("a", 1)])
        r = m["a"]
        s = m["b"]
        out = test_sink()
        out << r
        out << s
    "#};
    let mut ctx = GlobalContext::default();
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    run_program(&mut program, rows).unwrap_or_else(|refused| panic!("{refused}"));
    assert!(program.done.try_recv().is_ok(), "the sink is done");
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("the sink holds a value: {error:?}"));
    assert_eq!(written.as_function().len(), 2, "both feeds: {written:?}");
}

/// One delivery of a live source: the entries it adds, and the region it then calls complete.
type Batch = (Vec<(Value, Value)>, crate::interpreter::Predicate);

/// `source`, reading the live source `source1`, compiled with a test sink `out` and run through
/// the dispatcher at morsels of `rows`, the source fed `batches`: the first before the run, and
/// each next one when the run has nothing to do. The one value the sink holds, and what the run
/// planned.
fn dispatched_live(source: &str, rows: usize, batches: Vec<Batch>) -> (Value, Vec<Planned>) {
    let (written, planned) = dispatched_live_written(source, rows, batches);
    let [binding] = written.as_function().as_slice() else {
        panic!("{source} writes one value: {written:?}")
    };
    (binding.output.clone(), planned)
}

/// [`dispatched_live`], answering everything the sink holds: a value under each site that feeds
/// it.
fn dispatched_live_written(
    source: &str,
    rows: usize,
    batches: Vec<Batch>,
) -> (Value, Vec<Planned>) {
    dispatched_live_observed(source, rows, batches, |_, _| {})
}

/// [`dispatched_live_written`] with `idle` sent the sink, and the slot of the producer the sink
/// reads, each time the run has nothing to do, before the next delivery.
fn dispatched_live_observed(
    source: &str,
    rows: usize,
    batches: Vec<Batch>,
    idle: impl FnMut(&crate::interpreter::TestSink, &crate::interpreter::sinks::ProducerSlot),
) -> (Value, Vec<Planned>) {
    let workers = crate::interpreter::dispatcher::default_workers();
    dispatched_live_observed_on(source, rows, workers, batches, idle)
}

/// [`dispatched_live_observed`] with `workers` workers.
fn dispatched_live_observed_on(
    source: &str,
    rows: usize,
    workers: usize,
    batches: Vec<Batch>,
    mut idle: impl FnMut(&crate::interpreter::TestSink, &crate::interpreter::sinks::ProducerSlot),
) -> (Value, Vec<Planned>) {
    let mut ctx = GlobalContext::default();
    let feed = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    ctx.register_source(feed.clone());
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let root = program
        .outputs
        .iter()
        .find(|output| output.name == "out")
        .and_then(|output| output.sink_consumer.clone())
        .unwrap_or_else(|| panic!("{source} writes to sink out"))
        .producer_slot()
        .clone();
    let mut batches = batches.into_iter();
    let deliver = |batch: Option<Batch>| {
        let Some((entries, complete)) = batch else {
            panic!("{source}: the run waits after the last batch")
        };
        let mut feed = feed.write().unwrap_or_else(PoisonError::into_inner);
        feed.add_data(&entries);
        feed.set_yield_predicate(complete);
    };
    deliver(batches.next());
    let planned = crate::interpreter::dispatcher::run_program_polling_with_workers(
        &mut program,
        rows,
        workers,
        &mut || {
            idle(&sink, &root);
            deliver(batches.next())
        },
    )
    .unwrap_or_else(|refused| panic!("{refused}"))
    .planned;
    assert!(
        program.done.try_recv().is_ok(),
        "{source}: the run's last pull of the sink finds it done"
    );
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    (written, planned)
}

/// A poll of a channel-fed source stops at its budget (`POLL_BUDGET`), so the run reaches a
/// drained boundary, where a pause or a reload is serviced (`RunObserver::drained`), while the
/// source still has a backlog: stdin holds three polls' worth of lines, and at the run's first
/// boundary the other source's rows are out and stdin's backlog is still waiting. The channel is
/// filled before the run, so the test pins the budget rather than a sender that refills the
/// channel during a poll. The workers are `CAMBRA_LOCAL_DOP`'s.
#[test]
fn a_drained_boundary_comes_while_a_busy_source_still_has_a_backlog() {
    use crate::interpreter::dispatcher::{RunObserver, Targets};
    use crate::interpreter::stdio::{StdinDataSource, StdinMessage};
    use crate::interpreter::stream_buffer::POLL_BUDGET;
    /// Records the rows each sink holds at the first drained boundary.
    struct FirstBoundary<'a> {
        busy: &'a crate::interpreter::TestSink,
        served: &'a crate::interpreter::TestSink,
        rows: Option<(usize, usize)>,
    }
    impl RunObserver for FirstBoundary<'_> {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            let rows = |sink: &crate::interpreter::TestSink| {
                sink.written_so_far()
                    .map(|value| single_value(&value).as_function().len())
                    .unwrap_or(0)
            };
            self.rows
                .get_or_insert_with(|| (rows(self.busy), rows(self.served)));
            std::ops::ControlFlow::Continue(())
        }
    }
    let lines = 3 * POLL_BUDGET;
    let (sender, receiver) = std::sync::mpsc::channel();
    for line in 0..lines {
        sender
            .send(StdinMessage::Line(line.to_string().into()))
            .expect("the source holds the receiver");
    }
    sender
        .send(StdinMessage::Eof)
        .expect("the source holds the receiver");
    let mut ctx = GlobalContext::default();
    ctx.register_source(std::sync::Arc::new(std::sync::RwLock::new(
        StdinDataSource::reading(receiver),
    )));
    let other = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    {
        let mut other = other.write().unwrap_or_else(PoisonError::into_inner);
        other.add_data(&[
            (Value::UInt(0), Value::Int(1)),
            (Value::UInt(1), Value::Int(2)),
        ]);
        other.set_yield_predicate(crate::interpreter::Predicate::True);
    }
    ctx.register_source(other.clone());
    let busy = ctx.register_test_sink("busy");
    let served = ctx.register_test_sink("served");
    let source = indoc! {"
        busy = test_sink()
        served = test_sink()
        busy << [line for line in stdin()]
        served << [x * 10 for x in source1()]
    "};
    let program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let mut first = FirstBoundary {
        busy: &busy,
        served: &served,
        rows: None,
    };
    targets
        .run(usize::MAX, &mut first)
        .unwrap_or_else(|refused| panic!("{refused}"));
    let Some((busy_rows, served_rows)) = first.rows else {
        panic!("the run reached no drained boundary")
    };
    assert_eq!(
        served_rows, 2,
        "the other source's rows are out at the first boundary"
    );
    assert!(
        busy_rows < lines,
        "stdin's backlog is still waiting at the first boundary: {busy_rows} of {lines} rows out"
    );
    assert_eq!(
        single_value(&busy.value().expect("stdin ends"))
            .as_function()
            .len(),
        lines
    );
    drop(program);
}

/// The entries of `value`, a collection of `Int` keyed by `UInt`s, a source's keys or commit
/// times, in key order.
fn keyed_ints(value: &Value) -> Vec<(u64, i64)> {
    let mut pairs: Vec<(u64, i64)> = value
        .as_function()
        .iter()
        .map(|binding| match (&binding.input, &binding.output) {
            (Value::UInt(key), Value::Int(value)) => (*key, *value),
            other => panic!("an `Int` keyed by a `UInt`: {other:?}"),
        })
        .collect();
    pairs.sort();
    pairs
}

/// Two deliveries of `source1`: keys 0 to 2 with everything through 4 called complete, so keys 3
/// and 4 never arrive, then keys 5 and 6 and the rest; each valued one more than the key.
fn with_absent_keys() -> Vec<Batch> {
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    vec![
        (
            entries(0..3),
            crate::interpreter::Predicate::at_or_below(Value::UInt(4)),
        ),
        (entries(5..7), crate::interpreter::Predicate::True),
    ]
}

/// Three deliveries of `source1`, one key each: key 0 with it complete; key 2 with only keys
/// through 1 complete, so key 1 never arrives and the drive holds key 2 past the delivery's
/// package; then key 3 and the rest. Each valued one more than the key.
/// Keys 1 and 2 delivered while only key 0 is complete, then the rest: two items ahead of their
/// completion, which a transaction's drive finishes one after the other.
fn with_two_items_ahead_of_their_completion() -> Vec<Batch> {
    let entries = |keys: &[u64]| {
        keys.iter()
            .map(|&key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    vec![
        (
            entries(&[0]),
            crate::interpreter::Predicate::at_or_below(Value::UInt(0)),
        ),
        (
            entries(&[1, 2]),
            crate::interpreter::Predicate::at_or_below(Value::UInt(0)),
        ),
        (entries(&[3]), crate::interpreter::Predicate::True),
    ]
}

fn with_an_item_ahead_of_its_completion() -> Vec<Batch> {
    let one = |key: u64| vec![(Value::UInt(key), Value::Int(key as i64 + 1))];
    vec![
        (
            one(0),
            crate::interpreter::Predicate::at_or_below(Value::UInt(0)),
        ),
        (
            one(2),
            crate::interpreter::Predicate::at_or_below(Value::UInt(1)),
        ),
        (one(3), crate::interpreter::Predicate::True),
    ]
}

/// [`two_batches`] with a third delivery that adds no key and calls the source complete.
fn with_an_empty_last_delivery() -> Vec<Batch> {
    let mut batches = two_batches();
    batches[1].1 = crate::interpreter::Predicate::at_or_below(Value::UInt(4));
    batches.push((Vec::new(), crate::interpreter::Predicate::True));
    batches
}

/// Two deliveries of `source1`: keys 0 to 2, then 3 and 4, valued one more than the key.
fn two_batches() -> Vec<Batch> {
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    vec![
        (
            entries(0..3),
            crate::interpreter::Predicate::at_or_below(Value::UInt(2)),
        ),
        (entries(3..5), crate::interpreter::Predicate::True),
    ]
}

/// Three deliveries of `source1`: keys 0 and 1, keys 2 and 3, then key 4 with everything called
/// complete, each value one more than its key.
fn three_batches() -> Vec<Batch> {
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    vec![
        (
            entries(0..2),
            crate::interpreter::Predicate::at_or_below(Value::UInt(1)),
        ),
        (
            entries(2..4),
            crate::interpreter::Predicate::at_or_below(Value::UInt(3)),
        ),
        (entries(4..5), crate::interpreter::Predicate::True),
    ]
}

/// Deliveries of `source1` that start with none: an open source with no key, then keys 0 and 1,
/// keys 2 and 3, and key 4 with everything called complete, each value one more than its key.
fn an_empty_delivery_then_three() -> Vec<Batch> {
    let mut batches = three_batches();
    batches.insert(0, (Vec::new(), crate::interpreter::Predicate::False));
    batches
}

/// The value written under a sink's one row.
fn single_value(written: &Value) -> Value {
    let [binding] = written.as_function().as_slice() else {
        panic!("the sink holds one row: {written:?}")
    };
    binding.output.clone()
}

/// Two deliveries whose first yields keys 0 and 2 but not 1, so the first yield is not a prefix of
/// the source's keys, which every live source's yield is.
fn out_of_order_batches() -> Vec<Batch> {
    let entries = |keys: &[u64]| {
        keys.iter()
            .map(|&key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    let point = |key: u64| crate::interpreter::Predicate::point(Value::UInt(key));
    vec![
        (entries(&[0, 2]), point(0).union(&point(2))),
        (entries(&[1, 3, 4]), crate::interpreter::Predicate::True),
    ]
}

/// A driver waits for a gap in its source before emitting the key beyond it.
#[test]
fn a_loop_over_a_source_yielding_out_of_order() {
    let (written, _) = dispatched_live_written(
        indoc! {"
        out = test_sink()
        total := 0
        for x in source1():
            total := total * 10 + x
            out << total
    "},
        1,
        out_of_order_batches(),
    );
    assert_eq!(
        keyed_ints(&written),
        [(0, 1), (1, 12), (2, 123), (3, 1234), (4, 12345)]
    );
}

/// A transaction store releases each item by its exact key, and its drive attempts the lowest item
/// its source has delivered, so a key that arrives after a later one is still attempted.
#[rstest_log::rstest]
fn a_transaction_over_a_source_yielding_out_of_order(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for x in source1():
            with begin():
                pool := pool - x
        out << await_final(pool)
    "};
    let (value, _) = dispatched_live(source, rows, out_of_order_batches());
    assert_eq!(value, Value::Int(85));
}

/// A live source's replies are re-keyed by item in any order (`KeyOrder::of_items` answers `Any`
/// for a source's positions), so a key that arrives after a later one commits after it, and its
/// reply holds the pool after both.
#[rstest_log::rstest]
fn a_transaction_with_replies_over_a_source_yielding_out_of_order(
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for x in source1():
            with begin():
                pool := pool - x
                out << pool
    "};
    let (written, _) = dispatched_live_written(source, rows, out_of_order_batches());
    assert_eq!(
        keyed_ints(&written),
        [(0, 99), (1, 94), (2, 96), (3, 90), (4, 85)]
    );
}

/// A source whose only progress is its completion yields every position in one delivery, which is
/// a prefix, so a loop over it runs a round per position.
#[rstest_log::rstest]
fn a_loop_over_a_source_completed_in_one_delivery(#[values(1, usize::MAX)] rows: usize) {
    let entries = (0..5u64)
        .map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
        .collect();
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            total := 0
            for x in source1():
                total += x
            out << total
        "},
        rows,
        vec![(entries, crate::interpreter::Predicate::True)],
    );
    assert_eq!(value, Value::Int(15));
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("InductionDriver")),
        "the driver runs on live source arrivals: {planned:?}"
    );
}

/// A group-by over a live source: its `Converse` restates the source's keys one level in, beneath
/// every value, so each delivery's arrivals reach the group-by's pipeline as a projection there.
#[rstest_log::rstest]
fn a_group_by_over_a_live_source(#[values(1, usize::MAX)] rows: usize) {
    let (value, _) = dispatched_live(
        indoc! {"
            out = test_sink()
            out << sum([sum(g) for g in groupby(source1(), \\x -> x > 2)])
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(15));
}

/// A sum over a live source runs in a source pipeline the run notifies of each delivery, and
/// answers once the source yields everything.
#[rstest_log::rstest]
fn a_sum_over_a_live_source(#[values(1, 2, usize::MAX)] rows: usize) {
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            out << sum(source1())
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(15));
    assert!(
        planned.iter().any(|plan| plan.external_inputs > 0),
        "a source pipeline over the live source: {planned:?}"
    );
}

/// The entries of `value`, a collection keyed by `UInt`s, each value rendered, in key order.
fn entries_by_key(value: &Value) -> Vec<(u64, String)> {
    let mut entries: Vec<(u64, String)> = value
        .as_function()
        .iter()
        .map(|binding| match &binding.input {
            Value::UInt(key) => (*key, binding.output.to_string()),
            other => panic!("a collection keyed by a `UInt`: {other:?}"),
        })
        .collect();
    entries.sort();
    entries
}

/// A lookup into a map built over a live source. The map groups the source's keys by value
/// through a `Converse`, whose groups stay open until the source is complete, and its push of a
/// region beneath the values reaches the per-group `sole` through `MapResultWithSource`, which
/// restates every level.
#[rstest_log::rstest]
#[case::one_key(indoc! {"
    out = test_sink()
    m = map([(x, x) for x in source1()])
    out << m[1]
"}, &[])]
#[case::a_key_per_row(indoc! {"
    out = test_sink()
    m = map([(x, x * 10) for x in source1()])
    out << [m[x] for x in source1()]
"}, &[(0, "`some(10)"), (1, "`some(20)"), (2, "`some(30)"), (3, "`some(40)"), (4, "`some(50)")])]
fn a_lookup_into_a_map_over_a_live_source(
    #[case] source: &str,
    #[case] per_key: &[(u64, &str)],
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(source, rows, two_batches());
    match per_key {
        [] => assert_eq!(value.to_string(), "`some(1)", "{source}"),
        per_key => assert_eq!(
            entries_by_key(&value),
            per_key
                .iter()
                .map(|(key, value)| (*key, value.to_string()))
                .collect::<Vec<_>>(),
            "{source}"
        ),
    }
}

/// A collection per row of a live source, at the `main` output, over two deliveries: each row's
/// value reads a static collection.
#[rstest_log::rstest]
#[case::pairs_per_row(
    "[(x, [y * x for y in [1, 2]]) for x in source1()]",
    &[
        (0, "{1, Function [ 1, 2 ]}"),
        (1, "{2, Function [ 2, 4 ]}"),
        (2, "{3, Function [ 3, 6 ]}"),
        (3, "{4, Function [ 4, 8 ]}"),
        (4, "{5, Function [ 5, 10 ]}")
    ]
)]
#[case::sum_per_row(
    "[x + sum([y * x for y in [1, 2]]) for x in source1()]",
    &[(0, "4"), (1, "8"), (2, "12"), (3, "16"), (4, "20")]
)]
#[case::filter_on_a_sum(
    "[x for x in source1() if sum([y for y in [1, 2] if y == x]) > 0]",
    &[(0, "1"), (1, "2")]
)]
fn a_static_collection_per_row_of_a_live_source_at_main(
    #[case] source: &str,
    #[case] expected: &[(u64, &str)],
    #[values(1, usize::MAX)] rows: usize,
) {
    let live = dispatched_live_main(source, rows, two_batches());
    assert_eq!(
        entries_by_key(&live.value),
        expected
            .iter()
            .map(|(key, value)| (*key, value.to_string()))
            .collect::<Vec<_>>(),
        "{source}"
    );
}

/// A let-bound map over a live source is a `Memo` keyed by the source's keys, which the run
/// notifies of each delivery. The sink reads the map through its feed's `Memo`, which is keyed by
/// the sink's one row: that `Memo` keeps the row open and reads the row again at each of the map's
/// pushes.
#[rstest_log::rstest]
fn a_let_bound_map_over_a_live_source(#[values(1, usize::MAX)] rows: usize) {
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            ys = [x * 2 for x in source1()]
            out << ys
        "},
        rows,
        two_batches(),
    );
    // A collection's entries are keyed, and their order says nothing.
    let mut pairs: Vec<(Value, Value)> = value
        .as_function()
        .iter()
        .map(|binding| (binding.input.clone(), binding.output.clone()))
        .collect();
    pairs.sort_by_key(|(key, _)| match key {
        Value::UInt(key) => *key,
        other => panic!("the map is keyed by the source's keys: {other:?}"),
    });
    assert_eq!(
        pairs,
        (0..5)
            .map(|key| (Value::UInt(key), Value::Int(2 * (key as i64 + 1))))
            .collect::<Vec<_>>()
    );
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("Memo")),
        "the map's `Memo` is the live source pipeline: {planned:?}"
    );
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs == 0 && plan.held && plan.name.starts_with("Memo")),
        "the feed's `Memo` holds its rows until their inputs complete: {planned:?}"
    );
}

// The aggregate becomes final only when the source closes. Until then a sku and
// its collection of lines can already be computed for every delivered source row.
#[test]
fn a_live_record_with_a_late_scalar_field_reaches_the_sink_whole() {
    let (items, _) = dispatched_live(
        indoc! {"
        out = test_sink()
        items = [(sku = x + 100, qty = sum(source1()), lines = [x * j for j in [1, 2]]) for x in source1()]
        out << items
    "},
        1,
        with_an_empty_last_delivery(),
    );
    let mut actual: Vec<_> = items
        .as_function()
        .iter()
        .map(|binding| {
            let Value::UInt(key) = binding.input else {
                panic!("expected a source index")
            };
            let Value::Record(fields) = &binding.output else {
                panic!("expected an item")
            };
            (key, fields["sku"].clone(), fields["qty"].clone())
        })
        .collect();
    actual.sort_by_key(|(key, ..)| *key);
    assert_eq!(
        actual,
        (0..5)
            .map(|key| (key, Value::Int(key as i64 + 101), Value::Int(15)))
            .collect::<Vec<_>>()
    );
}

/// A feed of a map over a live source is keyed by the sink's one row, which holds the whole map, so
/// a delivery's keys reach the pipeline above the source widened. The pipeline reads its input
/// again after each delivery, so the sink holds each delivery's rows before the next, and once more
/// after the source yields everything.
#[rstest_log::rstest]
#[case::every_key(
    indoc! {"
        out = test_sink()
        out << [x * 2 for x in source1()]
    "},
    (0..5).map(|key| (key, 2 * (key as i64 + 1))).collect(),
)]
#[case::filtered(
    indoc! {"
        out = test_sink()
        out << [x * 2 for x in source1() if x > 2]
    "},
    (2..5).map(|key| (key, 2 * (key as i64 + 1))).collect(),
)]
fn a_feed_of_a_map_over_a_live_source(
    #[case] source: &str,
    #[case] expected: Vec<(u64, i64)>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let mut written_before_next_delivery = Vec::new();
    let (value, _) = dispatched_live_observed(source, rows, three_batches(), |sink, _| {
        assert_eq!(
            sink.value(),
            Err(crate::interpreter::SinkReadError::Incomplete),
            "the feed stays open until the source ends"
        );
        let partial = sink
            .written_so_far()
            .map(|written| keyed_ints(&single_value(&written)))
            .unwrap_or_default();
        written_before_next_delivery.push(partial);
    });
    assert_eq!(keyed_ints(&single_value(&value)), expected);
    // The rows of the keys delivered before each idle, keys 0 and 1, then keys 0 to 3.
    let delivered_through = |last: u64| -> Vec<(u64, i64)> {
        expected
            .iter()
            .copied()
            .filter(|&(key, _)| key <= last)
            .collect()
    };
    assert_eq!(
        written_before_next_delivery,
        vec![delivered_through(1), delivered_through(3)],
        "each delivery's rows reach the sink before the next, each once"
    );
}

/// A filter that reads a sum over the same live source holds its rows until the sum is decided: the
/// sum of the first delivery passes the filter and the sum of every delivery does not, so the sink
/// holds no row at any idle and none at the end.
#[rstest_log::rstest]
fn a_filter_over_an_undecided_sum_writes_nothing_before_the_sum_is_decided(
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        out << [x for x in source1() if sum(source1()) < 10]
    "};
    let mut idles = 0;
    let (value, _) = dispatched_live_observed(source, rows, three_batches(), |sink, _| {
        idles += 1;
        assert_eq!(
            sink.written_so_far()
                .map(|written| keyed_ints(&single_value(&written)))
                .unwrap_or_default(),
            Vec::new(),
            "a row of an undecided filter reaches no sink"
        );
    });
    assert_eq!(idles, 2);
    assert_eq!(keyed_ints(&single_value(&value)), Vec::new());
}

/// A feed written in a loop over a live source, at the `main` output: the output is sent each
/// row once, and its value holds every row.
#[rstest_log::rstest]
fn a_feed_written_in_a_loop_over_a_live_source_at_main(#[values(1, usize::MAX)] rows: usize) {
    let live = dispatched_live_main(
        indoc! {"
            out: Feed(_)
            n := 0
            for x in source1():
                n := n + 1
                out << n
            out
        "},
        rows,
        two_batches(),
    );
    assert_eq!(
        keyed_ints(&live.value),
        (0..5).map(|key| (key, key as i64 + 1)).collect::<Vec<_>>()
    );
    let mut sent: Vec<u64> = live
        .printed
        .iter()
        .flat_map(|tile| tile.paths_at(crate::interpreter::CurryLevel::OUTERMOST))
        .map(|path| match path.as_slice() {
            [Value::UInt(key)] => *key,
            other => panic!("a row of the feed is a position: {other:?}"),
        })
        .collect();
    sent.sort_unstable();
    assert_eq!(sent, (0..5).collect::<Vec<_>>(), "each row is sent once");
}

/// A sink fed from two sites reads a union of the two feeds, one arm each, so each site's arrivals
/// reach the pipeline above the source widened under its own arm, and the pipeline reads both arms
/// whole.
#[rstest_log::rstest]
fn a_sink_fed_twice_over_a_live_source(#[values(1, usize::MAX)] rows: usize) {
    let (written, _) = dispatched_live_written(
        indoc! {"
            out = test_sink()
            out << [x * 2 for x in source1()]
            out << [x + 100 for x in source1()]
        "},
        rows,
        two_batches(),
    );
    let mut arms: Vec<Vec<(u64, i64)>> = written
        .as_function()
        .iter()
        .map(|arm| keyed_ints(&arm.output))
        .collect();
    arms.sort();
    assert_eq!(
        arms,
        [
            (0..5)
                .map(|key| (key, 2 * (key as i64 + 1)))
                .collect::<Vec<_>>(),
            (0..5).map(|key| (key, key as i64 + 101)).collect(),
        ]
    );
}

/// `batches` deliveries of `source1`, one key each, valued one more than the key.
fn one_key_batches(batches: u64) -> Vec<Batch> {
    (0..batches)
        .map(|key| {
            let complete = match key + 1 == batches {
                true => crate::interpreter::Predicate::True,
                false => crate::interpreter::Predicate::at_or_below(Value::UInt(key)),
            };
            (
                vec![(Value::UInt(key), Value::Int(key as i64 + 1))],
                complete,
            )
        })
        .collect()
}

/// A sum over a source delivering one key per pass, over ten passes.
#[test]
fn a_sum_over_ten_deliveries() {
    let (value, _) = dispatched_live(
        indoc! {"
            out = test_sink()
            out << sum(source1())
        "},
        1,
        one_key_batches(10),
    );
    assert_eq!(value, Value::Int(55));
}

/// Two pipelines over one source are each notified of every delivery.
#[test]
fn two_sums_over_one_live_source() {
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            out << sum(source1()) + sum([x * 2 for x in source1()])
        "},
        1,
        two_batches(),
    );
    assert_eq!(value, Value::Int(45));
    assert_eq!(
        planned
            .iter()
            .filter(|plan| plan.external_inputs > 0)
            .count(),
        2,
        "two live source pipelines: {planned:?}"
    );
}

#[rstest_log::rstest]
#[case::same_source(indoc! {"
    out = test_sink()
    out << sum([x * y for x in source1() for y in source1()])
"}, 225)]
#[case::static_inner(indoc! {"
    out = test_sink()
    out << sum([x * y for x in source1() for y in [10, 20]])
"}, 450)]
#[case::static_outer(indoc! {"
    out = test_sink()
    out << sum([x * y for x in [10, 20] for y in source1()])
"}, 450)]
#[case::empty_inner(indoc! {"
    out = test_sink()
    out << sum([x * y for x in source1() for y in [y for y in [10, 20] if y > 30]])
"}, 0)]
fn a_live_cartesian_product(
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
    #[values(two_batches(), one_key_batches(5))] batches: Vec<Batch>,
) {
    let (value, planned) = dispatched_live(source, rows, batches);
    assert!(
        planned
            .iter()
            .all(|pipeline| !pipeline.name.starts_with("IterateExtent#")),
        "iteration runs in its reader's pipeline: {planned:?}"
    );
    assert_eq!(value, Value::Int(expected));
}

#[rstest_log::rstest]
fn a_cartesian_product_of_two_live_sources(
    #[values(1, usize::MAX)] rows: usize,
    #[values(false, true)] together: bool,
    #[values(false, true)] close_left_first: bool,
) {
    use crate::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let mut ctx = GlobalContext::default();
    let feeds: Vec<_> = ["source1", "source2"]
        .into_iter()
        .map(|name| {
            let source = TestDataSource::new(
                name,
                crate::ccl::Type::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            );
            ctx.register_source(source.clone());
            source
        })
        .collect();
    let sink = ctx.register_test_sink("out");
    let text = indoc! {"
        out = test_sink()
        out << sum([x * y for x in source1() for y in source2()])
    "};
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(text), Box::new(|| {}))
        .expect("the product compiles");
    let _operators = ctx.take_operator_map();
    let mut stages = vec![(vec![1], false, vec![10], false)];
    if together {
        stages.push((vec![2], false, vec![20], false));
    } else {
        stages.push((vec![2], false, vec![], false));
        stages.push((vec![], false, vec![20], false));
    }
    if close_left_first {
        stages.push((vec![3], true, vec![], false));
        stages.push((vec![], true, vec![], true));
    } else {
        stages.push((vec![], false, vec![], true));
        stages.push((vec![3], true, vec![], true));
    }
    let mut stages = stages.into_iter();
    let mut next = [0_u64; 2];
    let mut deliver = || {
        let (a, ac, b, bc) = stages
            .next()
            .expect("the product finishes after the last delivery");
        for (side, (values, closed)) in [(a, ac), (b, bc)].into_iter().enumerate() {
            let entries: Vec<_> = values
                .into_iter()
                .map(|value| {
                    let key = next[side];
                    next[side] += 1;
                    (Value::UInt(key), Value::Int(value))
                })
                .collect();
            let mut feed = feeds[side].write().unwrap_or_else(PoisonError::into_inner);
            feed.add_data(&entries);
            let decided = if closed {
                Predicate::True
            } else if next[side] == 0 {
                Predicate::False
            } else {
                Predicate::at_or_below(Value::UInt(next[side] - 1))
            };
            feed.set_yield_predicate(decided);
        }
    };
    fn product_decided(producer: &dyn TileProducer) -> Option<crate::interpreter::TileGuard> {
        if producer.name().starts_with("IterateExtent#")
            && matches!(producer.tiling().domain_extent(), Some(Extent::Record(_)))
        {
            assert!(producer.as_breaking().is_none());
            return Some(producer.get(producer.tiling().universal_guard()).to_guard());
        }
        let mut found = None;
        producer.visit_chain_inputs(&mut |_, input| {
            if found.is_none() {
                found = product_decided(input);
            }
        });
        found
    }
    let root = program
        .outputs
        .iter()
        .find_map(|output| output.sink_consumer.as_ref())
        .expect("one sink")
        .producer_slot()
        .clone();
    let mut boundaries = Vec::new();
    deliver();
    let mut next_delivery = || {
        let mut slot = root.write().unwrap_or_else(PoisonError::into_inner);
        let decided = product_decided(slot.as_mut().expect("the sink owns its input").as_mut())
            .expect("the program has a Cartesian iterator");
        assert!(
            !decided.is_empty(),
            "the product progresses before either source closes"
        );
        boundaries.push(decided);
        drop(slot);
        deliver();
    };
    let planned =
        crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut next_delivery)
            .expect("the dispatcher supports both live product dimensions")
            .planned;
    let written = sink.value().expect("the result is final");
    assert_eq!(
        written.as_function()[0].output,
        Value::Int(180),
        "{planned:?}"
    );
    assert!(program.done.try_recv().is_ok());
    assert!(boundaries.len() >= 3);
    assert!(
        boundaries
            .windows(2)
            .all(|pair| super::guard_minus(&pair[0], &pair[1]).is_empty()),
        "product decisions survive output releases and grow at every source boundary"
    );
}

#[rstest_log::rstest]
#[case::live_outer("[(x, y) for x in source1() for y in [10, 20]]")]
#[case::live_inner("[(x, y) for x in [10, 20] for y in source1()]")]
fn a_live_product_as_a_loop_source(#[case] pairs: &str, #[values(1, usize::MAX)] rows: usize) {
    let source = format!(
        indoc! {"
        out = test_sink()
        total := 0
        for pair in {pairs}:
            total += pair.0 * pair.1
        out << total
    "},
        pairs = pairs
    );
    assert_eq!(
        dispatched_live(&source, rows, two_batches()).0,
        Value::Int(450)
    );
}

/// When the first outer key is 1, the loop waits for the inner source to close because the
/// Cartesian iterator leaves pairs with outer key 0 undecided. The follow-up “Wake induction
/// from its inputs and stream sparse product rows” decides every pair whose outer key the
/// source has ruled out.
#[rstest_log::rstest]
#[case::contiguous(0, &[10], &[10, 30])]
#[case::missing_outer_prefix(1, &[], &[])]
fn a_loop_over_two_open_product_dimensions(
    #[case] first_outer_key: u64,
    #[case] after_first_inner_delivery: &[i64],
    #[case] after_second_inner_delivery: &[i64],
    #[values(1, usize::MAX)] rows: usize,
) {
    use crate::interpreter::{BaseType, Extent, Predicate, SinkReadError};
    let mut ctx = GlobalContext::default();
    let a = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    let b = TestDataSource::new(
        "source2",
        crate::ccl::Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(a.clone());
    ctx.register_source(b.clone());
    let sink = ctx.register_test_sink("out");
    let source = indoc! {"
        out = test_sink()
        total := 0
        for pair in [(x, y) for x in source1() for y in source2()]:
            total += pair.0 * pair.1
            out << total
    "};
    let mut program =
        compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
    a.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(first_outer_key), Value::Int(1)),
            (Value::UInt(first_outer_key + 1), Value::Int(2)),
        ]);
    a.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(first_outer_key + 1)));
    b.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(10), Value::Int(10))]);
    b.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(10)));
    let check_sums = |expected: &[i64]| {
        let written = sink.written_so_far();
        if expected.is_empty() {
            assert_eq!(written, Err(SinkReadError::NothingWritten));
        } else {
            let written = written.expect("the safe prefix reaches the sink");
            let sums: Vec<_> = written
                .as_function()
                .iter()
                .map(|row| row.output.clone())
                .collect();
            assert_eq!(
                sums,
                expected.iter().copied().map(Value::Int).collect::<Vec<_>>()
            );
        }
    };
    let mut stage = 0;
    let mut next = || {
        match stage {
            0 => {
                check_sums(after_first_inner_delivery);
                let mut b = b.write().unwrap_or_else(PoisonError::into_inner);
                b.add_data(&[(Value::UInt(20), Value::Int(20))]);
                b.set_yield_predicate(Predicate::at_or_below(Value::UInt(20)));
            }
            1 => {
                check_sums(after_second_inner_delivery);
                b.write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(Predicate::True);
            }
            2 => {
                check_sums(&[10, 30, 50, 90]);
                let mut a = a.write().unwrap_or_else(PoisonError::into_inner);
                let next_outer_key = Value::UInt(first_outer_key + 2);
                a.add_data(&[(next_outer_key.clone(), Value::Int(3))]);
                a.set_yield_predicate(Predicate::at_or_below(next_outer_key));
            }
            3 => {
                check_sums(&[10, 30, 50, 90, 120, 180]);
                a.write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(Predicate::True);
            }
            _ => panic!("the loop finishes once A closes"),
        }
        stage += 1;
    };
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut next).unwrap();
    assert_eq!(stage, 4);
    assert_eq!(sink.value().unwrap().as_function().len(), 6);
}

/// The first source position can arrive while the accumulator's seed is still open.
#[rstest_log::rstest]
fn a_flat_driver_wakes_when_its_seed_arrives(#[values(1, usize::MAX)] rows: usize) {
    use crate::interpreter::{BaseType, Extent, Predicate};
    let mut ctx = GlobalContext::default();
    let mut feed = |name| {
        let source = TestDataSource::new(
            name,
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        ctx.register_source(source.clone());
        source
    };
    let items = feed("source1");
    let seed = feed("source2");
    let sink = ctx.register_test_sink("out");
    let mut program = compile_program(
        &mut ctx,
        &LoadedProgram::test(indoc! {"
        out = test_sink()
        total := sum(source2())
        for x in source1():
            total += x
            out << total
    "}),
        Box::new(|| {}),
    )
    .unwrap();
    {
        let mut items = items.write().unwrap_or_else(PoisonError::into_inner);
        items.add_data(&[
            (Value::UInt(0), Value::Int(3)),
            (Value::UInt(1), Value::Int(5)),
        ]);
        items.set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
    }
    let mut stage = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        match stage {
            0 => {
                if let Ok(rows) = sink.written_so_far() {
                    assert!(keyed_ints(&rows).is_empty());
                }
                let mut seed = seed.write().unwrap_or_else(PoisonError::into_inner);
                seed.add_data(&[(Value::UInt(0), Value::Int(10))]);
                seed.set_yield_predicate(Predicate::True);
            }
            1 => {
                assert_eq!(
                    keyed_ints(&sink.written_so_far().unwrap()),
                    [(0, 13), (1, 18)]
                );
                items
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(Predicate::True);
            }
            _ => panic!("the loop finishes after the last source closes"),
        }
        stage += 1;
    })
    .unwrap();
    assert_eq!(stage, 2);
    assert_eq!(keyed_ints(&sink.value().unwrap()), [(0, 13), (1, 18)]);
}

/// A store can receive its seed after the driver has emitted every position.
#[rstest_log::rstest]
#[case::flat(indoc! {"
    out = test_sink()
    total := sum(source2())
    for x in source1():
        total += x
    out << total
"}, false, 10)]
#[case::nested(indoc! {"
    out = test_sink()
    total := 0
    for x in [1, 2]:
        count := x + sum(source2())
        for y in source1():
            count += y
        total += count
    out << total
"}, false, 23)]
#[case::unread_seed(indoc! {"
    out = test_sink()
    x := 0
    y := sum(source2())
    for item in source1():
        x += item
        y := x
    out << x + y
"}, true, 6)]
fn a_store_can_receive_its_seed_after_its_source_closes(
    #[case] source: &str,
    #[case] singleton: bool,
    #[case] expected: i64,
) {
    use crate::interpreter::{BaseType, Extent, Predicate};
    let mut ctx = GlobalContext::default();
    let mut feed = |name| {
        let source = TestDataSource::new(
            name,
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        ctx.register_source(source.clone());
        source
    };
    let items = feed("source1");
    let seed = feed("source2");
    let sink = ctx.register_test_sink("out");
    let mut program =
        compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
    {
        let mut items = items.write().unwrap_or_else(PoisonError::into_inner);
        if singleton {
            items.add_data(&[(Value::UInt(0), Value::Int(3))]);
        }
        items.set_yield_predicate(Predicate::True);
    }
    let mut delivered = false;
    crate::interpreter::dispatcher::run_program_polling(&mut program, 1, &mut || {
        assert!(!delivered, "the loop returns once its seed is available");
        let mut seed = seed.write().unwrap_or_else(PoisonError::into_inner);
        seed.add_data(&[(Value::UInt(0), Value::Int(10))]);
        seed.set_yield_predicate(Predicate::True);
        delivered = true;
    })
    .unwrap();
    assert!(delivered);
    assert_eq!(
        sink.value().unwrap().as_function()[0].output,
        Value::Int(expected)
    );
}

/// A reader of a pipeline with a live source beneath it takes the rows that pipeline reaches only
/// once it has decided them, which it does only once its input is whole: a lookup of a live
/// store's final value, and of an aggregate over a live map.
#[rstest_log::rstest]
#[case::a_live_store(indoc! {"
    out = test_sink()
    ys = [1, 2]
    pool: Cell(Int) := 100
    for r in source1():
        with begin():
            pool := pool - r
    zs = [y + await_final(pool) for y in ys]
    out << sum(zs)
"}, 173)]
#[case::a_live_map(indoc! {"
    out = test_sink()
    ys = [1, 2]
    xs = [x * 2 for x in source1()]
    zs = [y + sum(xs) for y in ys]
    out << sum(zs)
"}, 63)]
fn a_reader_of_a_live_pipeline_through_a_build_edge(
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(source, rows, two_batches());
    assert_eq!(value, Value::Int(expected));
}

/// A breaker whose chain reads a live source and a pipeline takes the source's arrivals and holds
/// them: each row adds the sum of `ys`, and a row arriving before the sum is
/// decided waits for it.
#[rstest_log::rstest]
fn a_reader_of_a_live_source_and_a_pipeline(#[values(1, usize::MAX)] rows: usize) {
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            ys = [1, 2]
            out << sum([x + sum(ys) for x in source1()])
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(30));
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.held),
        "the pipeline over the source holds its rows until their inputs complete: {planned:?}"
    );
}

/// What a dispatched run sends a `main` output: it keeps each answer as a test sink does, counts
/// the outermost keys the answers have held, and lists the expected output.
#[derive(Default)]
struct MainAnswers {
    kept: crate::interpreter::TestSink,
    keys: std::sync::atomic::AtomicUsize,
    printed: std::sync::Mutex<Vec<crate::interpreter::Tile>>,
}

/// Whether the driver prints `tile`, as `pull_main` and the dispatched run's printer decide: it
/// holds a key or a value, or it is terminal.
fn is_printed(tile: &crate::interpreter::Tile) -> bool {
    !tile.is_empty() || tile.is_terminal()
}

impl crate::interpreter::DataSink for MainAnswers {
    fn process(
        &self,
        tile: &crate::interpreter::Tile,
    ) -> Result<(), crate::interpreter::SinkError> {
        if let crate::interpreter::Tile::DataFunction { domain, .. } = tile {
            self.keys
                .fetch_add(domain.len(), std::sync::atomic::Ordering::SeqCst);
        }
        if is_printed(tile) {
            self.printed
                .lock()
                .expect("no answer panics")
                .push(tile.clone());
        }
        self.kept.process(tile)
    }
}

/// What [`dispatched_live_main`] observed of a run.
struct LiveMain {
    /// The `main` output's value.
    value: Value,
    /// What the run planned.
    planned: Vec<Planned>,
    /// The outermost keys the `main` output had been sent each time the run had nothing to do,
    /// before the next delivery.
    sent: Vec<usize>,
    /// The answers the driver prints ([`is_printed`]), in the order they were sent.
    printed: Vec<crate::interpreter::Tile>,
}

/// `source`, whose `main` output reads the live source `source1`, compiled and run through the
/// dispatcher at morsels of `rows`, the source fed `batches` as [`dispatched_live`] feeds them.
fn dispatched_live_main(source: &str, rows: usize, batches: Vec<Batch>) -> LiveMain {
    let mut ctx = GlobalContext::default();
    let feed = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    ctx.register_source(feed.clone());
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let mut batches = batches.into_iter();
    let deliver = |batch: Option<Batch>| {
        let Some((entries, complete)) = batch else {
            panic!("{source}: the run waits after the last batch")
        };
        let mut feed = feed.write().unwrap_or_else(PoisonError::into_inner);
        feed.add_data(&entries);
        feed.set_yield_predicate(complete);
    };
    deliver(batches.next());
    let main = std::sync::Arc::new(MainAnswers::default());
    let mut sent = Vec::new();
    let planned = crate::interpreter::dispatcher::run_program_into(
        &mut program,
        rows,
        main.clone(),
        &mut || {
            sent.push(main.keys.load(std::sync::atomic::Ordering::SeqCst));
            deliver(batches.next())
        },
    )
    .unwrap_or_else(|refused| panic!("{refused}"));
    let producer = program
        .outputs
        .iter()
        .find(|output| output.is_main())
        .and_then(|output| output.producer.as_ref())
        .unwrap_or_else(|| panic!("{source}: the run hands the `main` output's producer back"));
    assert!(
        producer.obsolete_guard().is_universal(),
        "{source}: the run releases the `main` output's producer whole: {planned:?}"
    );
    let value = main
        .kept
        .value()
        .unwrap_or_else(|error| panic!("{source}: the `main` output: {error:?}"));
    let printed = std::mem::take(&mut *main.printed.lock().expect("no answer panics"));
    LiveMain {
        value,
        planned,
        sent,
        printed,
    }
}

#[test]
fn a_preloaded_source_mapped_to_a_constant_keeps_its_morsels() {
    let entries = (0..3)
        .map(|key| (Value::UInt(key), Value::Int(1)))
        .collect();
    let run = dispatched_live_main(
        "[7 for x in source1()]",
        1,
        vec![(entries, crate::interpreter::Predicate::True)],
    );
    let morsels = run.printed.iter().filter(|tile| !tile.is_empty()).count();
    assert_eq!(morsels, 3, "{:?}", run.printed);
}

/// A run's observer that ends the run at its first drained boundary.
struct PauseAtOnce;

impl crate::interpreter::dispatcher::RunObserver for PauseAtOnce {
    fn drained(&mut self, _changed: bool) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Break(())
    }
}

/// A run ended at its first drained boundary leaves no entry placed, and a run started after it
/// over the same graph plans it afresh. The second delivery of `two_batches` comes between two
/// runs, and the `main` output holds each key once at the end.
#[rstest_log::rstest]
#[case::a_map(
    "[x * 10 for x in source1()]",
    "[u0: 10, u1: 20, u2: 30, u3: 40, u4: 50]"
)]
#[case::a_filter("[x for x in source1() if x != 2]", "[u0: 1, u2: 3, u3: 4, u4: 5]")]
#[case::a_group_by("sum([sum(g) for g in groupby(source1(), \\x -> x > 2)])", "15")]
#[case::a_sum("sum(source1())", "15")]
#[case::a_live_product("sum([x * y for x in source1() for y in source1()])", "225")]
#[case::a_live_static_product("sum([x * y for x in source1() for y in [10, 20]])", "450")]
#[case::a_static_read(
    "[x + sum([1, 2]) for x in source1()]",
    "[u0: 4, u1: 5, u2: 6, u3: 7, u4: 8]"
)]
#[case::a_live_read(
    "[x + sum(source1()) for x in source1()]",
    "[u0: 16, u1: 17, u2: 18, u3: 19, u4: 20]"
)]
#[case::a_loop(indoc! {"
    total := 0
    for x in source1():
        total += x
    total
"}, "15")]
#[case::a_loop_over_a_binding(indoc! {"
    xs = source1()
    total := 0
    for x in xs:
        total += x
    total
"}, "15")]
#[case::a_transaction(indoc! {"
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
    await_final(pool)
"}, "85")]
#[case::a_nested_loop(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2]:
            total += x * y
    total
"}, "45")]
#[case::a_loop_over_a_list_reading_a_live_sum(indoc! {"
    total := 0
    for x in [1, 2]:
        total += x * sum(source1())
    total
"}, "45")]
#[case::a_loop_over_a_filtered_list_reading_a_live_sum(indoc! {"
    total := 0
    for x in [y for y in [1, 2, 3] if y != 2]:
        total += x * sum(source1())
    total
"}, "60")]
#[case::a_nested_loop_over_lists_reading_a_live_sum(indoc! {"
    total := 0
    for x in [1, 2]:
        for y in [1, 2]:
            total += x * y * sum(source1())
    total
"}, "135")]
#[case::an_equality_join(
    "[x for x in source1() for y in [2, 4] if x == y]",
    "[(_0: u1, _1: u0): 2, (_0: u3, _1: u1): 4]"
)]
#[case::a_collection_per_row(
    "[[y * x for y in source1()] for x in [1, 2]]",
    "[u0: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5], \
      u1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10]]"
)]
#[case::a_record_component(indoc! {"
    r = (n=1, xs=source1())
    r.xs
"}, "[u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]")]
#[case::a_field_of_a_bound_tuple_row(indoc! {"
    xs = [(x, [y * x for y in source1()]) for x in [1, 2]]
    [p.0 for p in xs]
"}, "[u0: 1, u1: 2]")]
#[case::a_bound_tuple_row(indoc! {"
    xs = [(x, [y * x for y in source1()]) for x in [1, 2]]
    [p.1 for p in xs]
"}, "[u0: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5], \
      u1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10]]")]
#[case::a_transaction_over_a_concatenation(indoc! {"
    pool: Cell(Int) := 100
    for r in [x for x in source1()] ++ [5]:
        with begin():
            pool := pool - r
    await_final(pool)
"}, "80")]
fn a_run_paused_at_every_boundary_answers_each_arrival_once(
    #[case] source: &str,
    #[case] expected: &str,
    #[values(1, usize::MAX)] rows: usize,
) {
    use crate::interpreter::dispatcher::{Ended, Targets};
    let mut ctx = GlobalContext::default();
    let feed = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    ctx.register_source(feed.clone());
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let producer = program
        .main_mut()
        .and_then(|output| output.producer.take())
        .expect("a `main` output");
    let slot: crate::interpreter::sinks::ProducerSlot =
        std::sync::Arc::new(std::sync::RwLock::new(Some(producer)));
    let main = std::sync::Arc::new(MainAnswers::default());
    let mut targets = Targets::default();
    targets.add_main(&program, slot.clone(), main.clone());
    let placement = program
        .main()
        .and_then(|output| output.main_entry.clone())
        .expect("a `main` output's entry");
    let mut paused = 0;
    let mut done = false;
    for (entries, complete) in two_batches() {
        let mut feed = feed.write().unwrap_or_else(PoisonError::into_inner);
        feed.add_data(&entries);
        feed.set_yield_predicate(complete);
        drop(feed);
        match targets
            .run(rows, &mut PauseAtOnce)
            .unwrap_or_else(|refused| panic!("{refused}"))
        {
            Ended::Paused(_) => {
                paused += 1;
                assert!(
                    placement.get().is_none(),
                    "a paused run leaves nothing placed"
                );
            }
            Ended::Done(_) => done = true,
        }
    }
    assert!(
        done,
        "the run finishes once the last delivery is complete: {source}"
    );
    assert_eq!(
        paused, 1,
        "the first delivery's run pauses, and the run after the last delivery ends"
    );
    let value = main.kept.value().expect("the `main` output's value");
    assert_eq!(canonical(&value), expected, "{source}");
}

/// A run recovers from its durable checkpoints alone and answers as one run, whether it stops at
/// the first delivery's pause or crashes at a crash point of its two deliveries ([`recovers`]).
/// The recovered run also releases every source position.
///
/// After the stop, the test drops the run's context, compiled program, producers and source. A
/// second compilation of the same text starts from the storage the crash leaves
/// (`DurableRun::start`) and runs what is left. The `main` output's recipient stands outside both
/// processes and outlives them. It is sent each key once, and an answer that states the output
/// complete.
///
/// The recovered source models one of two external systems. Without `retains`, it holds only what
/// the first run had not released, so a recovered breaker that reads a released position again
/// finds nothing. With `retains`, it holds everything, as a topic does, so such a breaker counts
/// the position twice.
///
/// The coordinator crashes at the steps [`at_crash_points`] samples, or tries every step with
/// `CAMBRA_EVERY_CRASH_POINT=1`. The held committer flushes at each step or every [`LAG`]-th step.
/// For each observed queue length, further runs try keeping each proper prefix of that queue.
/// A separate run loses the first pending batch. No crash keeps part of a batch.
///
/// Every case runs in four combinations of `rows`, `retains` and `workers` that cover each pair
/// of parameter values. With `CAMBRA_EVERY_CRASH_POINT=1`, each also runs its complement, covering
/// all eight. One worker reproduces the same step and queue. With four, a rerun can reach the
/// same step with fewer batches, or end before reaching it, so its prefix lengths are samples.
#[rstest_log::rstest]
#[case::a_map(
    "[x * 10 for x in source1()]",
    "[u0: 10, u1: 20, u2: 30, u3: 40, u4: 50]"
)]
#[case::a_filter("[x for x in source1() if x != 2]", "[u0: 1, u2: 3, u3: 4, u4: 5]")]
#[case::a_group_by("sum([sum(g) for g in groupby(source1(), \\x -> x > 2)])", "15")]
#[case::a_sum("sum(source1())", "15")]
#[case::a_live_product("sum([x * y for x in source1() for y in source1()])", "225")]
#[case::a_live_static_product("sum([x * y for x in source1() for y in [10, 20]])", "450")]
#[case::a_static_read(
    "[x + sum([1, 2]) for x in source1()]",
    "[u0: 4, u1: 5, u2: 6, u3: 7, u4: 8]"
)]
#[case::a_live_read(
    "[x + sum(source1()) for x in source1()]",
    "[u0: 16, u1: 17, u2: 18, u3: 19, u4: 20]"
)]
#[case::a_loop(indoc! {"
    total := 0
    for x in source1():
        total += x
    total
"}, "15")]
#[case::a_loop_over_a_binding(indoc! {"
    xs = source1()
    total := 0
    for x in xs:
        total += x
    total
"}, "15")]
#[case::a_transaction(indoc! {"
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
    await_final(pool)
"}, "85")]
#[case::a_choice_on_a_sum(indoc! {"
    s = sum(source1())
    1 if s > 10 else 0
"}, "1")]
#[case::a_choice_per_element(indoc! {"
    s = sum(source1())
    [x if s > 10 else 0 for x in source1()]
"}, "[u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]")]
#[case::a_reply_per_transaction(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
            out << pool
    out
"}, "[u0: 99, u1: 97, u2: 94, u3: 90, u4: 85]")]
#[case::a_reply_over_a_concatenation(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1() ++ [10]:
        with begin():
            pool := pool - x
            out << x
    out
"}, "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 10]")]
#[case::a_conditional_write(indoc! {"
    xs = [x for x in source1()]
    total := 0
    for x in xs:
        if x > 2:
            total := x
    total
"}, "5")]
#[case::two_writers_on_one_store(indoc! {"
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
    for y in source1():
        with begin():
            pool := pool + y
    await_final(pool)
"}, "100")]
// A keyed write commits its delta, the puts alone, and a recovered store rebuilds every value
// from the stored deltas (`src/ccl/design/mutability.md`, "A keyed write commits its delta").
#[case::map_delta_recovery(indoc! {"
    balances: Cell(Map(Int, Int)) := box(map([(0, 99), (1, 0)]))
    for k in source1():
        with begin():
            balances[k] := k * 100
    await_final(balances)
"}, "[0: 99, 1: 100, 2: 200, 3: 300, 4: 400, 5: 500]")]
#[case::computed_map_delta_recovery(indoc! {"
    balances: Cell(Map(Int, Int)) := box(map([(0, 99), (1, 0)]))
    count: Cell(Int) := 0
    for k in source1():
        with begin():
            count := count + 1
            if k > 1:
                balances[k] := k
            balances[1] := count * 100
    await_final(balances)
"}, "[0: 99, 1: 500, 2: 2, 3: 3, 4: 4, 5: 5]")]
// A whole write replaces the map, and the deltas after it apply to the replacement.
#[case::map_overwrite_delta_recovery(indoc! {"
    balances: Cell(Map(Int, Int)) := box(map([(0, 99), (1, 0)]))
    for k in source1():
        with begin():
            if k == 3:
                balances := box(map([(7, 70)]))
            balances[k] := k
    await_final(balances)
"}, "[3: 3, 4: 4, 5: 5, 7: 70]")]
#[case::a_second_writer_that_never_writes(indoc! {"
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
    for y in source1():
        with begin():
            if y > 100:
                pool := pool + y
    await_final(pool)
"}, "85")]
#[case::two_writers_replying_on_one_store(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
            out << pool
    for y in source1():
        with begin():
            pool := pool + 10 * y
            out << pool
    out
"}, Answer::SomeSerialOrder {
    start: 100,
    writers: &[("`out<<", &[-1, -2, -3, -4, -5]), ("`out<<#1", &[10, 20, 30, 40, 50])],
})]
#[case::a_memo_read_twice(indoc! {"
    xs = source1()
    [x + sum(xs) for x in xs]
"}, "[u0: 16, u1: 17, u2: 18, u3: 19, u4: 20]")]
#[case::a_nested_loop(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2]:
            total += x * y
    total
"}, "45")]
#[case::a_nested_loop_of_three_positions(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2, 3]:
            total += x * y
    total
"}, "90")]
#[case::a_loop_summing_a_comprehension(indoc! {"
    total := 0
    for x in source1():
        total += sum([x * y for y in [1, 2]])
    total
"}, "45")]
#[case::a_nested_loop_over_the_source(indoc! {"
    total := 0
    for x in source1():
        for y in source1():
            total += x * y
    total
"}, "225")]
// A `Zip` releases upstream only whole pairs out of its accumulated release, which recovery
// replays, so its inputs' holders recover from their records: here at the root over a `Memo`,
// and in the sum between two `Memo`s. `a_group_by` puts a `Converse` between two holders.
#[case::a_record_with_a_collection_field(
    "[(a=x + 1, b=[y + 1 for y in [1, 2]]) for x in source1()]",
    "[u0: {a: 2, b: Function [ 2, 3 ]}, u1: {a: 3, b: Function [ 2, 3 ]}, \
      u2: {a: 4, b: Function [ 2, 3 ]}, u3: {a: 5, b: Function [ 2, 3 ]}, \
      u4: {a: 6, b: Function [ 2, 3 ]}]"
)]
// A flat `Zip` pairs the scalar `a` with `b`, which stays open while the source grows
// (`a_sum_over_records_with_a_live_collection_field_plans_a_flat_zip_over_memos`). A consumer
// can release `a` at a key before the crash, and recovery must still pair the key with the rows
// of `b` that arrive after it.
#[case::a_sum_over_records_with_a_live_collection_field(
    "sum([p.a * sum(p.b) for p in [(a=x, b=[y * x for y in source1()]) for x in [1, 2]]])",
    "75"
)]
#[case::a_sum_over_records_with_a_collection_field(
    "sum([p.a * sum(p.b) for p in [(a=x, b=[y * x for y in [1, 2]]) for x in source1()]])",
    "165"
)]
// A memo over a record holds its cache as one part, the collection field's rows included.
#[case::a_memo_over_a_record(indoc! {"
    p = (a=sum(source1()), b=[x * 2 for x in source1()])
    [y + p.a for y in p.b]
"}, "[u0: 17, u1: 19, u2: 21, u3: 23, u4: 25]")]
// A memo over a variant holds its cache as one part, the arm's collection included.
#[case::a_memo_over_a_variant(indoc! {"
    type Held:
        some(List(Int))
        none

    v = Held::some(box([1, 2, 3])) if sum(source1()) > 10 else Held::none
    s = match v:
        case Held::some(ys):
            sum(ys)
        case Held::none:
            0
    t = match v:
        case Held::some(ys):
            sum([y * y for y in ys])
        case Held::none:
            0
    s + t
"}, "20")]
fn a_run_recovered_from_a_checkpoint_answers_as_one_run(
    #[case] source: &str,
    #[case] expected: Answer,
    #[values((1, false, 1), (1, true, 4), (usize::MAX, true, 1), (usize::MAX, false, 4))]
    configuration: (usize, bool, usize),
) {
    let every = every_crash_point();
    let (rows, retains, workers) = configuration;
    let complement = (
        if rows == 1 { usize::MAX } else { 1 },
        !retains,
        if workers == 1 { 4 } else { 1 },
    );
    let configurations = if every {
        vec![configuration, complement]
    } else {
        vec![configuration]
    };
    for (rows, retains, workers) in configurations {
        recovers_at_crash_points(
            &Run {
                source,
                expected: &expected,
                rows,
                retains,
                workers,
            },
            every,
        );
    }
}

/// Try the steps [`crash_sample`] names through the first step a run does not reach, then bisect
/// the gap between that step and the last one reached. With one worker the gap closes on the
/// run's last step. With multiple workers each rerun can take a different number of steps.
/// Answers how many runs crashed.
fn at_crash_points(every: bool, mut crash: impl FnMut(usize) -> bool) -> usize {
    let (mut crashed, mut reached) = (0, 0);
    for step in crash_sample(every) {
        if crash(step) {
            crashed += 1;
            reached = step;
            continue;
        }
        let mut ended = step;
        while ended - reached > 1 {
            let middle = reached + (ended - reached) / 2;
            if crash(middle) {
                crashed += 1;
                reached = middle;
            } else {
                ended = middle;
            }
        }
        return crashed;
    }
    unreachable!("a run ends before some crash point")
}

/// Crash `run` after each step [`crash_sample`] names, over each committer
/// [`a_run_recovered_from_a_checkpoint_answers_as_one_run`] tries, and recover it.
fn recovers_at_crash_points(run: &Run<'_>, every: bool) {
    let Run {
        source,
        rows,
        retains,
        workers,
        ..
    } = *run;
    assert!(
        recovers(run, Durable::memory(LAG), None).is_some(),
        "a run checkpointed at its first pause recovers: {source}"
    );
    for lag in [1, LAG] {
        let crashed = at_crash_points(every, |step| {
            let Some(pending) = recovers(run, Durable::memory(lag), Some(Crash::after(step)))
            else {
                return false;
            };
            for kept in 1..pending.batches {
                let crash = Crash::Step {
                    after: step,
                    kept: Some(Kept::First(kept)),
                };
                let reached = recovers(run, Durable::memory(lag), Some(crash)).is_some();
                assert!(
                    reached || workers > 1,
                    "a run that reached a crash point reaches it again: {source}, {rows} rows, \
                     retains {retains}"
                );
            }
            true
        });
        assert!(crashed > 0, "a run takes a step: {source}");
    }
    // Independent runs can execute different work at the same coordinator step. Hold a batch
    // and crash before committing it to exercise the loss regardless of the sampled schedules.
    let crash = Crash::FirstPending;
    assert!(
        recovers(run, Durable::memory(LAG), Some(crash)).is_some_and(|pending| pending.batches > 0),
        "a crash with a batch queued recovers after losing that batch: {source}"
    );
    // Storage in a redb file runs only with every row in one pull, a retaining source and one
    // worker, since each of its commits waits for the disk.
    if rows == usize::MAX && retains && workers == 1 {
        let crashed = at_crash_points(every, |step| {
            recovers(
                run,
                Durable {
                    lag: LAG,
                    storage: StorageKind::Redb,
                },
                Some(Crash::after(step)),
            )
            .is_some()
        });
        assert!(
            crashed > 0,
            "a run over redb storage takes a step: {source}"
        );
    }
}

#[rstest_log::rstest]
#[case::a_nested_loop(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2]:
            total += x * y
    total
"}, "45")]
#[case::a_nested_accumulator(indoc! {"
    total := 0
    for x in source1():
        inner := 0
        for y in [1, 2, 3]:
            inner += x + y
        total += inner * x
    total
"}, "255")]
#[case::three_nested_loops(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2, 3]:
            for z in [1, 2]:
                total += x * y * z
    total
"}, "270")]
#[case::two_nested_loops_in_one_loop(indoc! {"
    total := 0
    for x in source1():
        for y in [1, 2]:
            total += x * y
        for z in [1, 2, 3]:
            total += x * z
    total
"}, "135")]
#[case::a_nested_loop_over_the_source(indoc! {"
    total := 0
    for x in source1():
        for y in source1():
            total += x * y
    total
"}, "225")]
#[case::a_reader_of_each_inner_write(indoc! {"
    total := 0
    seen: Feed(_)
    for x in source1():
        for y in [1, 2]:
            total += x * y
            seen << total
    total + sum(seen)
"}, "225")]
#[case::a_transaction(indoc! {"
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
    await_final(pool)
"}, "85")]
#[case::a_reply_per_transaction(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
            out << pool
    out
"}, "[u0: 99, u1: 97, u2: 94, u3: 90, u4: 85]")]
#[case::a_reply_over_a_concatenation(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1() ++ [10]:
        with begin():
            pool := pool - x
            out << x
    out
"}, "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 10]")]
#[case::two_writers_replying_on_one_store(indoc! {"
    out: Feed(_)
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x
            out << pool
    for y in source1():
        with begin():
            pool := pool + 10 * y
            out << pool
    out
"}, Answer::SomeSerialOrder {
    start: 100,
    writers: &[("`out<<", &[-1, -2, -3, -4, -5]), ("`out<<#1", &[10, 20, 30, 40, 50])],
})]
fn a_crash_that_keeps_one_file_behind_the_others_recovers(
    #[case] source: &str,
    #[case] expected: Answer,
    #[values((1, false, 1), (1, true, 4), (usize::MAX, true, 1), (usize::MAX, false, 4))]
    configuration: (usize, bool, usize),
) {
    let (rows, retains, workers) = configuration;
    let run = Run {
        source,
        expected: &expected,
        rows,
        retains,
        workers,
    };
    let mut crashes = 0;
    let mut skipped_files = 0;
    for lag in [1, LAG] {
        at_crash_points(every_crash_point(), |step| {
            let Some(pending) = recovers(&run, Durable::memory(lag), Some(Crash::after(step)))
            else {
                return false;
            };
            crashes += 1;
            if pending.files > 1 {
                for file in 0..pending.files {
                    let crash = Crash::Step {
                        after: step,
                        kept: Some(Kept::AllBut(file)),
                    };
                    let cut = recovers(&run, Durable::memory(lag), Some(crash));
                    skipped_files += usize::from(cut.is_some_and(|p| p.split_files));
                    assert!(
                        cut.is_some() || workers > 1,
                        "a run that reached a crash point reaches it again: {source}, {rows} rows, \
                         retains {retains}"
                    );
                }
            }
            true
        });
    }
    if every_crash_point() && workers == 1 {
        assert!(
            skipped_files > 0,
            "an exhaustive one-worker run exercises a split across checkpoint files"
        );
    }
    eprintln!("{crashes} step crashes and {skipped_files} per-file crashes recovered");
}

#[test]
fn nested_redelivery_ahead_of_the_outer_driver() {
    let source = indoc! {"
        total := 0
        for x in source1():
            for y in [1, 2]:
                total += x * y
        total
    "};
    let run = Run {
        source,
        expected: &Answer::Exactly("45".into()),
        rows: usize::MAX,
        retains: false,
        workers: 1,
    };
    let cut = recover_inspecting(
        &run,
        Durable::memory(usize::MAX),
        Some(Crash::Step {
            after: 42,
            kept: Some(Kept::AllBut(0)),
        }),
        |storage, recovery| {
            use crate::interpreter::commit_operator::stored_induction_frontier;
            use crate::interpreter::durability::{CheckpointKey, walk_roots};
            use crate::interpreter::{Path, Position};
            let mut index = 0;
            let mut stores = 0;
            let complete = walk_roots(&recovery.roots, &mut |breaker| {
                let at = index;
                index += 1;
                if breaker.as_induction_store().is_none() {
                    return;
                }
                stores += 1;
                if breaker.tiling().levels() == 0 {
                    assert!(
                        storage.latest(&CheckpointKey::Identity(at)).is_none(),
                        "the skipped outer store restarts before its first decision"
                    );
                } else {
                    for (row, decided) in [(0, 1), (1, 0)] {
                        let path = Path::from(vec![Value::UInt(row)]);
                        assert_eq!(
                            stored_induction_frontier(storage, at, path),
                            Some(Position::new(Value::UInt(decided))),
                            "the inner file holds the completed first row and part of the second"
                        );
                    }
                }
            });
            assert!(
                complete && stores == 2,
                "the crash cut checks both store records"
            );
        },
    )
    .expect("the crash precedes the final output");
    assert!(
        cut.split_files,
        "the crash keeps the inner file and loses the outer file"
    );
}

/// Recover the finite nested accumulator after a cut and return its answer and the pending queue.
fn recover_nested_accumulator(
    step: usize,
    kept: Option<Kept>,
    workers: usize,
    lag: usize,
    crash_again: Option<u64>,
    inspect: impl FnOnce(&crate::interpreter::durability::CheckpointCommitter, &Persisting),
) -> Option<(String, Pending)> {
    use crate::interpreter::dispatcher::Ended;
    let source = indoc! {"
        total := 0
        for a in [1, 2, 3]:
            inner := 0
            for b in [1, 2, 3, 4]:
                inner += a + b
            total += inner * a
        total
    "};
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst {
            answers: main.clone(),
            ..KeepsFirst::default()
        });
    let (mut crashed, pending, stopped) = stop_nested_run(
        source,
        &recipient,
        TestCommitter::new(Durable::memory(lag)),
        Crash::Step { after: step, kept },
        workers,
        |_| {},
    )?;
    let mut inspect = Some(inspect);
    if let Some(row) = crash_again {
        crashed.lag = usize::MAX;
        let (second, lost, _) = stop_nested_run(
            source,
            &recipient,
            crashed,
            Crash::FirstPending,
            workers,
            |recovery| {
                inspect.take().unwrap()(&stopped, recovery);
                recovery.committer.flush();
                check_durable_discharge(&recovery.committer.committer.crashed(), recovery, row);
            },
        )
        .expect("the restored graph writes a batch after recording the row discharge");
        assert!(
            lost.batches > 0,
            "the second crash loses a batch after the discharge became durable"
        );
        crashed = second;
    }
    let (_ctx, _feed, slot, targets) =
        compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &recipient);
    let mut observer = Persisting::start(source, vec![slot], crashed, None);
    if let Some(inspect) = inspect {
        inspect(&stopped, &observer);
    }
    drop(stopped);
    let mut pauses = 0;
    while let Ended::Paused(_) = targets
        .run_with_workers(usize::MAX, workers, &mut observer)
        .unwrap_or_else(|refused| panic!("{refused}"))
    {
        pauses += 1;
        assert!(
            pauses < RUNS_TO_END,
            "the recovered run ends: crash after {step}, {kept:?}"
        );
    }
    observer.settle();
    let value = main.kept.value().expect("the `main` output's value");
    Some((rendered_in_key_order(&value), pending))
}

fn stop_nested_run(
    source: &str,
    recipient: &std::sync::Arc<dyn crate::interpreter::DataSink>,
    storage: TestCommitter,
    crash: Crash,
    workers: usize,
    inspect: impl FnOnce(&Persisting),
) -> Option<(
    TestCommitter,
    Pending,
    std::sync::Arc<crate::interpreter::durability::CheckpointCommitter>,
)> {
    use crate::interpreter::dispatcher::Ended;
    let sends_end = std::sync::Arc::<std::sync::atomic::AtomicBool>::default();
    let first: std::sync::Arc<dyn crate::interpreter::DataSink> = std::sync::Arc::new(UntilCrash {
        recipient: recipient.clone(),
        crashed: sends_end.clone(),
    });
    let (_ctx, _feed, slot, targets) =
        compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &first);
    let mut observer = Persisting::start(source, vec![slot], storage, Some(crash));
    inspect(&observer);
    observer.sends_end = sends_end;
    let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        while let Ended::Paused(_) = targets
            .run_with_workers(usize::MAX, workers, &mut observer)
            .unwrap_or_else(|refused| panic!("{refused}"))
        {}
    }));
    match ran {
        Ok(()) => return None,
        Err(payload) if payload.is::<Crashed>() => {}
        Err(payload) => std::panic::resume_unwind(payload),
    }
    let pending = observer.pending_at_crash.unwrap_or_default();
    let crashed = observer
        .crashed
        .take()
        .expect("the crash leaves a committer");
    Some((crashed, pending, observer.committer.committer.clone()))
}

#[test]
fn a_nested_accumulator_recovers_a_crash_that_leaves_a_reader_behind_its_breaker() {
    let (answer, _) = recover_nested_accumulator(7, None, 1, 7, None, |_, _| {})
        .expect("the seventh crash point is reached");
    assert_eq!(answer, "116");
}

/// The enclosing store has decided row 0 while the inner group has no record. At the
/// later cut the enclosing store has finished and the inner group still owes position (2, 3).
#[rstest::rstest]
#[case::inner_group_has_no_record(70, 1, usize::MAX, 0, None)]
#[case::inner_groups_last_position_is_outstanding(115, 2, 101, 2, Some((2, 3)))]
fn a_nested_accumulator_recovers_when_its_enclosing_group_is_ahead(
    #[case] step: usize,
    #[case] file: usize,
    #[case] lag: usize,
    #[case] outer: u64,
    #[case] inner: Option<(u64, u64)>,
    #[values(false, true)] crash_again: bool,
) {
    let (answer, cut) = recover_nested_accumulator(
        step,
        Some(Kept::AllBut(file)),
        1,
        lag,
        crash_again.then_some(outer),
        |storage, recovery| check_settled_cut(storage, recovery, outer, inner),
    )
    .expect("the nested accumulator reaches the cross-file cut");
    assert!(
        cut.split_files,
        "the crash keeps one file and loses another"
    );
    assert_eq!(
        answer, "116",
        "each nested row contributes its sum exactly once"
    );
}

/// Check the nested group's released inputs in storage before the second crash.
fn check_durable_discharge(
    storage: &crate::interpreter::durability::CheckpointCommitter,
    recovery: &Persisting,
    row: u64,
) {
    use crate::interpreter::durability::{CheckpointKey, walk_roots};
    let mut at = 0;
    let mut checked = Vec::new();
    let complete = walk_roots(&recovery.roots, &mut |breaker| {
        let index = at;
        at += 1;
        let edge = if breaker.as_induction_store().is_some() && breaker.tiling().levels() == 1 {
            "body"
        } else if breaker.induction_recurrence().is_some() && breaker.tiling().levels() == 2 {
            "source"
        } else {
            return;
        };
        let bytes = storage
            .latest(&CheckpointKey::Released(index))
            .unwrap_or_else(|| {
                panic!("the nested group's durable record names its {edge} release")
            });
        let guards: Vec<crate::interpreter::TileGuard> =
            super::checkpoint::try_decode("a nested breaker's input releases", &bytes).unwrap();
        let mut guards = guards.iter();
        breaker.visit_input_producers(&mut |role, _| {
            let guard = guards.next().expect("each recorded input has one release");
            if role == edge {
                assert!(guard.covers_path(&[Value::UInt(row)]),
                    "the nested group's durable {edge} release covers the discharged row {row}: {guard:?}");
                checked.push(edge);
            }
        });
    });
    checked.sort_unstable();
    assert!(
        complete && checked == ["body", "source"],
        "both nested records carry the discharge"
    );
}

/// Check the stopped process's durable cursors and the new process's input releases before
/// the first claim. `inner` names the decided and emitted positions in the enclosing row.
fn check_settled_cut(
    storage: &crate::interpreter::durability::CheckpointCommitter,
    recovery: &Persisting,
    outer: u64,
    inner: Option<(u64, u64)>,
) {
    use crate::interpreter::commit_operator::{
        stored_induction_emission, stored_induction_frontier,
    };
    use crate::interpreter::durability::{CheckpointKey, walk_roots};
    use crate::interpreter::{Path, Position};
    let row = Value::UInt(outer);
    let mut verified = Vec::new();
    let mut index = 0;
    let complete = walk_roots(&recovery.roots, &mut |breaker| {
        let at = index;
        index += 1;
        let edge = if breaker.as_induction_store().is_some() {
            if breaker.tiling().levels() == 0 {
                let frontier = stored_induction_frontier(storage, at, Path::default());
                assert_eq!(
                    frontier,
                    Some(Position::new(row.clone())),
                    "the stopped enclosing store decided the specified row"
                );
                verified.push("outer store");
                return;
            }
            let frontier = stored_induction_frontier(storage, at, Path::from(vec![row.clone()]));
            assert_eq!(
                frontier,
                inner.map(|(at, _)| Position::new(Value::UInt(at))),
                "the inner file holds the earlier store frontier"
            );
            if inner.is_none() {
                assert!(
                    storage.latest(&CheckpointKey::Identity(at)).is_none(),
                    "the skipped inner store has no record"
                );
            }
            "body"
        } else if breaker.induction_recurrence().is_some() && breaker.tiling().levels() == 2 {
            let emission = storage
                .latest(&CheckpointKey::unkeyed(at))
                .and_then(|bytes| stored_induction_emission(&bytes));
            assert_eq!(
                emission,
                inner.map(|(_, at)| Path::from(vec![row.clone(), Value::UInt(at)])),
                "the inner driver has emitted exactly the position given by the cut"
            );
            "source"
        } else {
            return;
        };
        breaker.visit_input_producers(&mut |role, input| {
            if role == edge {
                let release = input.obsolete_guard();
                assert!(release.covers_path(std::slice::from_ref(&row)),
                    "recovery discharges the whole inner row on the {role} edge before the first claim");
                if inner.is_none() {
                    assert!(!release.covers_path(&[Value::UInt(2)]),
                        "the row the enclosing reader still needs stays live on the {role} edge");
                }
                verified.push(edge);
            }
        });
    });
    assert!(
        complete,
        "the restored graph can be read before the first claim"
    );
    verified.sort_unstable();
    assert_eq!(
        verified,
        ["body", "outer store", "source"],
        "the cut checks both store records and the nested driver's release"
    );
}

/// A nested accumulator over literal lists recovers from a crash at every crash point of a run at
/// four workers, with every prefix of the queued batches kept and with every file but one kept, as
/// many times as `CAMBRA_CRASH_REPEATS` says (10 by default). `CAMBRA_CRASH_WORKERS` and
/// `CAMBRA_CRASH_LAG` set the workers of both processes (4) and the crash points between commits
/// (1). At four workers the crash state differs from run to run. In some of them an inner group
/// memo's record holds a row complete that its readers' records lack, and recovery must deliver
/// the row to them (`docs/durability.md`, "Recovery"). An observation, not a
/// bound: with redelivery only where a round reruns a position the drive emitted before the
/// restore, about one crash state in 35 stalled the recovered run.
#[test]
#[ignore = "a bounded search over crash states, about four minutes"]
fn a_nested_accumulator_recovers_from_every_crash_at_four_workers() {
    let knob = |name: &str, default: usize| -> usize {
        std::env::var(name)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(default)
    };
    let repeats = knob("CAMBRA_CRASH_REPEATS", 10);
    let workers = knob("CAMBRA_CRASH_WORKERS", 4);
    let lag = knob("CAMBRA_CRASH_LAG", 1);
    // Each crash state that fails, with why, and how many ran. A failing recovery panics; the
    // search goes on, so it reports how many of the crash states fail.
    let mut failed: Vec<String> = Vec::new();
    let mut runs = 0;
    let mut recovered =
        |step: usize, kept: Option<Kept>, failed: &mut Vec<String>| match std::panic::catch_unwind(
            std::panic::AssertUnwindSafe(|| {
                recover_nested_accumulator(step, kept, workers, lag, None, |_, _| {})
            }),
        ) {
            Ok(Some((answer, pending))) => {
                runs += usize::from(!matches!(kept, Some(Kept::AllBut(_))) || pending.split_files);
                if answer != "116" {
                    failed.push(format!("crash after {step}, {kept:?}: answers {answer}"));
                }
                Some(pending)
            }
            Ok(None) => None,
            Err(payload) => {
                runs += 1;
                let why = payload
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| payload.downcast_ref::<&str>().map(|why| (*why).to_owned()))
                    .unwrap_or_default();
                failed.push(format!("crash after {step}, {kept:?}: {why}"));
                None
            }
        };
    for _ in 0..repeats {
        for step in 1.. {
            let Some(pending) = recovered(step, None, &mut failed) else {
                break;
            };
            let kept = (1..pending.batches)
                .map(Kept::First)
                .chain((0..pending.files).map(Kept::AllBut));
            for kept in kept {
                recovered(step, Some(kept), &mut failed);
            }
        }
    }
    eprintln!("{runs} crash states, {} fail to recover", failed.len());
    assert!(
        failed.is_empty(),
        "{} of {runs} crash states fail to recover:\n{}",
        failed.len(),
        failed.join("\n")
    );
}

/// Crash after each coordinator claim, including between a body holder's consume and its
/// reader's. A finite source has no next delivery to restart the round.
#[test]
fn a_finite_loop_recovers_its_body_after_each_claim() {
    use crate::interpreter::dispatcher::Ended;
    let source = indoc! {"
        total := 0
        for x in [1, 2, 3]:
            total += sum([x * y for y in [1, 2]])
        total
    "};
    for step in 1.. {
        let answers = std::sync::Arc::new(MainAnswers::default());
        let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
            std::sync::Arc::new(KeepsFirst {
                answers: answers.clone(),
                ..KeepsFirst::default()
            });
        let run = |committer, crash| {
            let (_ctx, _feed, slot, targets) =
                compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &recipient);
            let mut observer = Persisting::start(source, vec![slot], committer, crash);
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                assert!(
                    matches!(
                        targets.run_with_workers(1, 1, &mut observer).unwrap(),
                        Ended::Done(_)
                    ),
                    "a finite loop finishes in one pass"
                );
            }));
            match result {
                Ok(()) => None,
                Err(payload) if payload.is::<Crashed>() => Some(
                    observer
                        .crashed
                        .take()
                        .expect("a crash leaves a checkpoint"),
                ),
                Err(payload) => std::panic::resume_unwind(payload),
            }
        };
        let crashed = run(
            TestCommitter::new(Durable::memory(1)),
            Some(Crash::after(step)),
        );
        let finished = crashed.is_none();
        if let Some(checkpoint) = crashed {
            assert!(
                run(checkpoint, None).is_none(),
                "recovery finishes after claim {step}"
            );
        }
        let value = answers
            .kept
            .value()
            .expect("the finite loop publishes its sum");
        assert_eq!(
            rendered_in_key_order(&value),
            "18",
            "crash after claim {step}"
        );
        if finished {
            assert!(step > 1, "the crash search reaches a claim");
            break;
        }
    }
}

/// A durable run with no live source ends in one pass with the answer one run gives, over a storage
/// in memory and over a redb file, while the store waits for each commit's durable record.
/// At one worker the coordinator takes steps. At four, the workers can
/// claim every package, and the coordinator then steps nowhere.
#[rstest_log::rstest]
fn a_durable_run_with_no_live_source_publishes_its_commits(
    #[values(false, true)] through_redb: bool,
    #[values(1, 4)] workers: usize,
) {
    let source = indoc! {"
        pool: Cell(Int) := 100
        for x in [1, 2, 3]:
            with begin():
                pool := pool - x
        await_final(pool)
    "};
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst {
            answers: main.clone(),
            ..KeepsFirst::default()
        });
    let (_ctx, _feed, slot, targets) =
        compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &recipient);
    let durable = match through_redb {
        false => Durable::memory(LAG),
        true => Durable {
            lag: LAG,
            storage: StorageKind::Redb,
        },
    };
    let mut observer = Persisting::start(source, vec![slot], TestCommitter::new(durable), None);
    assert!(
        matches!(
            targets
                .run_with_workers(usize::MAX, workers, &mut observer)
                .unwrap_or_else(|refused| panic!("{refused}")),
            crate::interpreter::dispatcher::Ended::Done(_)
        ),
        "a run with no live source ends without pausing: {source}"
    );
    assert!(
        workers > 1 || observer.steps > 0,
        "a run with no live source takes steps at one worker: {source}"
    );
    let value = main.kept.value().expect("the `main` output's value");
    assert_eq!(rendered_in_key_order(&value), "94");
}

/// A storage refusal during validation reaches the caller before a sink receives the commit.
#[rstest_log::rstest]
fn a_finite_transaction_reports_a_refused_checkpoint(#[values(1, 4)] workers: usize) {
    let source = indoc! {"
        pool: Cell(Int) := 100
        for x in [1, 2, 3]:
            with begin():
                pool := pool - x
        await_final(pool)
    "};
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> = main.clone();
    let (_ctx, _feed, slot, targets) =
        compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &recipient);
    let observer = Persisting::start(
        source,
        vec![slot],
        TestCommitter::new(Durable::memory(LAG)),
        None,
    );
    observer.committer.committer.fail_commits();
    let refused = targets
        .run_with_workers(1, workers, &mut PauseAtOnce)
        .err()
        .expect("a refused store checkpoint ends the run with an error");
    assert!(
        refused.to_string().contains("the disk is full"),
        "the run returns the storage refusal: {refused}"
    );
    assert!(
        main.printed.lock().unwrap().is_empty(),
        "the sink receives no uncheckpointed commit"
    );
}

/// A step that reaches a transaction store the start did not gate panics and names the store. The
/// store is a second compilation's, which no start gated.
#[test]
#[should_panic(
    expected = "a durable run gates every data holder and transaction store at its start, and \
                creates none after it: Commit"
)]
fn a_pass_refuses_a_transaction_store_the_start_did_not_gate() {
    let source = indoc! {"
        pool: Cell(Int) := 100
        for x in [1, 2, 3]:
            with begin():
                pool := pool - x
        await_final(pool)
    "};
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst::default());
    let compile =
        || compiled_over_source1(source, &[], crate::interpreter::Predicate::True, &recipient);
    let (_ctx, _feed, slot, _targets) = compile();
    let observer = Persisting::start(
        source,
        vec![slot.clone()],
        TestCommitter::new(Durable::memory(LAG)),
        None,
    );
    let (_late_ctx, _late_feed, late, _late_targets) = compile();
    observer.durable_run.pass_over(&[slot, late]);
}

/// Two writers' replies hold for the orders their commits can take, the one a run at one worker
/// gives and one a run at four gave, and not for replies no order gives.
#[rstest_log::rstest]
#[case::one_worker(
    "[`b(u0): 104, `b(u1): 124, `b(u2): 154, `b(u3): 185, `b(u4): 235, `a(u0): 99, \
     `a(u1): 97, `a(u2): 94, `a(u3): 150, `a(u4): 145]",
    true
)]
#[case::four_workers(
    "[`b(u0): 104, `b(u1): 115, `b(u2): 145, `b(u3): 185, `b(u4): 235, `a(u0): 99, \
     `a(u1): 97, `a(u2): 94, `a(u3): 100, `a(u4): 95]",
    true
)]
#[case::a_commit_counted_twice(
    "[`b(u0): 104, `b(u1): 124, `b(u2): 154, `b(u3): 185, `b(u4): 235, `a(u0): 99, \
     `a(u1): 97, `a(u2): 94, `a(u3): 150, `a(u4): 144]",
    false
)]
#[case::a_missing_reply("[`a(u0): 99]", false)]
fn replies_hold_for_some_serial_order(#[case] rendered: &str, #[case] holds: bool) {
    let answer = Answer::SomeSerialOrder {
        start: 100,
        writers: &[("`a", &[-1, -2, -3, -4, -5]), ("`b", &[10, 20, 30, 40, 50])],
    };
    assert_eq!(answer.holds(rendered), holds);
}

/// One configuration of [`a_run_recovered_from_a_checkpoint_answers_as_one_run`].
struct Run<'a> {
    source: &'a str,
    expected: &'a Answer,
    /// The most rows a package of a source holds.
    rows: usize,
    /// Whether the recovered source holds what the first process released ([`recovers`]).
    retains: bool,
    workers: usize,
}

/// What a run of [`a_run_recovered_from_a_checkpoint_answers_as_one_run`] answers.
enum Answer {
    /// The `main` output rendered in key order, which every run gives.
    Exactly(String),
    /// Replies to transactions on one integer, each the integer after its transaction, from
    /// writers that commit in no fixed order. A writer is its reply's tag and the change each of
    /// its items makes, in item order. The replies must be those of some order of the commits
    /// that keeps each writer's items in order, starting from `start`.
    SomeSerialOrder {
        start: i64,
        writers: &'static [(&'static str, &'static [i64])],
    },
}

impl std::str::FromStr for Answer {
    type Err = std::convert::Infallible;

    fn from_str(rendered: &str) -> Result<Self, Self::Err> {
        Ok(Answer::Exactly(rendered.to_owned()))
    }
}

impl Answer {
    /// Whether `rendered`, the `main` output in key order, is this answer.
    fn holds(&self, rendered: &str) -> bool {
        match self {
            Answer::Exactly(expected) => rendered == expected,
            Answer::SomeSerialOrder { start, writers } => serial_replies(rendered, *start, writers),
        }
    }
}

/// Whether `rendered`, entries `` `tag(u𝑛): 𝑣 `` in key order, holds the replies of some order of
/// the `writers`' commits ([`Answer::SomeSerialOrder`]).
fn serial_replies(rendered: &str, start: i64, writers: &[(&str, &[i64])]) -> bool {
    let mut replies: Vec<Vec<i64>> = writers.iter().map(|_| Vec::new()).collect();
    for entry in rendered
        .trim_start_matches('[')
        .trim_end_matches(']')
        .split(", ")
    {
        let Some((key, reply)) = entry.split_once(": ") else {
            return false;
        };
        let tag = key.split('(').next().unwrap_or(key);
        let Some(writer) = writers.iter().position(|(name, _)| *name == tag) else {
            return false;
        };
        let Ok(reply) = reply.parse() else {
            return false;
        };
        replies[writer].push(reply);
    }
    if replies
        .iter()
        .zip(writers)
        .any(|(replies, (_, changes))| replies.len() != changes.len())
    {
        return false;
    }
    // A search over how many items of each writer have committed: the integer after them is
    // their changes' sum, so a writer's next item commits next where its reply is that sum plus
    // its change.
    let mut seen = std::collections::HashSet::new();
    let mut frontier = vec![vec![0; writers.len()]];
    while let Some(taken) = frontier.pop() {
        if taken
            .iter()
            .zip(writers)
            .all(|(taken, (_, changes))| *taken == changes.len())
        {
            return true;
        }
        let value = start
            + taken
                .iter()
                .zip(writers)
                .map(|(taken, (_, changes))| changes[..*taken].iter().sum::<i64>())
                .sum::<i64>();
        for (writer, (_, changes)) in writers.iter().enumerate() {
            let next = taken[writer];
            if next < changes.len() && replies[writer][next] == value + changes[next] {
                let mut after = taken.clone();
                after[writer] += 1;
                if seen.insert(after.clone()) {
                    frontier.push(after);
                }
            }
        }
    }
    false
}

/// How many times [`recovers`] runs a process again after the last delivery before it calls the
/// run stuck. Each run pauses at its first drained boundary.
const RUNS_TO_END: usize = 64;

/// How many crash points the committer of [`a_run_recovered_from_a_checkpoint_answers_as_one_run`]
/// lets pass before it makes their batches durable ([`Durable`]).
const LAG: usize = 3;

/// Where a run stops and which of its queued batches it keeps.
#[derive(Clone, Copy, Debug)]
enum Crash {
    /// Stop at coordinator step `after`. Keep the first `kept` queued batches if supplied.
    /// Otherwise the committer flushes at its usual interval.
    Step { after: usize, kept: Option<Kept> },
    /// Hold all batches until a coordinator step observes one, then lose the queue.
    FirstPending,
}

/// Which of the batches not durable yet a crash keeps.
#[derive(Clone, Copy, Debug)]
enum Kept {
    /// The first this many, in the order written
    /// ([`CheckpointCommitter::flush_first`](crate::interpreter::durability::CheckpointCommitter::flush_first)).
    First(usize),
    /// Every file's but those of the file at this index among the files that hold some
    /// ([`CheckpointCommitter::halt_with_all_but`](crate::interpreter::durability::CheckpointCommitter::halt_with_all_but)).
    AllBut(usize),
}

/// How many batches, and of how many files, were not durable yet at a crash.
#[derive(Clone, Copy, Default)]
struct Pending {
    batches: usize,
    files: usize,
    split_files: bool,
}

impl Crash {
    fn after(after: usize) -> Self {
        Self::Step { after, kept: None }
    }
}

/// A crash the test stops a process at, as an unwind out of [`Persisting::stepped`].
struct Crashed;

/// How a recovery test's committer makes batches durable: a held commit thread
/// ([`CheckpointCommitter::held`](crate::interpreter::durability::CheckpointCommitter::held)) over
/// `storage`, which the test lets commit after every `lag`-th crash point. A package that waits for
/// its store's checkpoint demands the commit at once.
struct Durable {
    lag: usize,
    storage: StorageKind,
}

impl Durable {
    /// In memory, committed after every `lag`-th crash point.
    fn memory(lag: usize) -> Self {
        Self {
            lag,
            storage: StorageKind::Memory,
        }
    }
}

/// Which storage a commit thread commits to.
enum StorageKind {
    /// Storage in memory (`CheckpointCommitter::in_memory`).
    Memory,
    /// A redb directory. The test copies its files while the committer is quiet.
    Redb,
}

/// A recovery test's committer, and what a crash leaves of it.
struct TestCommitter {
    committer: std::sync::Arc<crate::interpreter::durability::CheckpointCommitter>,
    /// The directory of redb storage, `None` for storage in memory. The durable run holds the
    /// committer too, so the directory's drop can remove the files while the redb storage is open.
    /// The storage then writes to the removed files until the committer drops.
    file: Option<crate::interpreter::durability::TempDirectory>,
    lag: usize,
}

impl TestCommitter {
    fn new(durable: Durable) -> Self {
        match durable.storage {
            StorageKind::Memory => Self {
                committer: std::sync::Arc::new(
                    crate::interpreter::durability::CheckpointCommitter::in_memory(),
                ),
                file: None,
                lag: durable.lag,
            },
            StorageKind::Redb => Self::over_file(
                crate::interpreter::durability::TempDirectory::new(),
                durable.lag,
            ),
        }
    }

    fn over_file(file: crate::interpreter::durability::TempDirectory, lag: usize) -> Self {
        let storage = crate::interpreter::durability::RedbStorage::create(&file.0)
            .unwrap_or_else(|refused| panic!("the checkpoint directory opens: {refused}"));
        Self {
            committer: std::sync::Arc::new(
                crate::interpreter::durability::CheckpointCommitter::held(std::sync::Arc::new(
                    storage,
                )),
            ),
            file: Some(file),
            lag,
        }
    }

    fn checkpoint_committer(
        &self,
    ) -> std::sync::Arc<crate::interpreter::durability::CheckpointCommitter> {
        self.committer.clone()
    }

    /// Stop committing, as a crash does ([`CheckpointCommitter::halt`]).
    ///
    /// [`CheckpointCommitter::halt`]: crate::interpreter::durability::CheckpointCommitter::halt
    fn halt_with_at_least(&self, batches: usize) -> Option<usize> {
        self.committer.halt_with_at_least(batches)
    }

    /// Make every batch written so far durable.
    fn flush(&self) {
        self.committer.flush();
    }

    /// At crash point `steps`, make the batches written so far durable where `steps` is a multiple
    /// of the lag.
    fn at_crash_point(&self, steps: usize) {
        if steps.is_multiple_of(self.lag) {
            self.flush();
        }
    }

    /// How many batches, and of how many files, are not durable yet.
    fn uncommitted(&self) -> Pending {
        Pending {
            batches: self.committer.uncommitted(),
            files: self.committer.queued_files(),
            split_files: false,
        }
    }

    /// The committer a crash leaves now, for a process recovered over it: a committer over what the
    /// storage has committed, with a lag of 1.
    fn crashed(&self) -> Self {
        match &self.file {
            None => Self {
                committer: std::sync::Arc::new(self.committer.crashed()),
                file: None,
                lag: 1,
            },
            Some(file) => {
                let copy = self.committer.while_quiet(|| file.copy());
                Self::over_file(copy, 1)
            }
        }
    }
}

/// A durable run's observer: it reads the committer's refusal after each step and at each drained
/// boundary (`DurableRun::failure`), makes the committer's batches durable at the crash points the
/// committer says ([`TestCommitter::at_crash_point`]), pauses at every drained boundary, and
/// crashes as `crash` says, taking the committer the crash leaves at the crash point.
///
/// Every top-level step is a crash point, those inside a loop's or a transaction's open request
/// included: the recovered run rebuilds the request from the breakers (`durability`).
struct Persisting {
    roots: Vec<crate::interpreter::sinks::ProducerSlot>,
    committer: TestCommitter,
    durable_run: crate::interpreter::durability::DurableRun,
    /// Each data holder's gate as of the run's start
    /// ([`DurableRun::gates`](crate::interpreter::durability::DurableRun::gates)).
    gates: Vec<std::sync::Arc<crate::interpreter::durability::ReleaseGate>>,
    /// The crash points passed so far.
    steps: usize,
    crash: Option<Crash>,
    /// How many batches were not durable yet at the crash point, before it made any durable.
    pending_at_crash: Option<Pending>,
    /// The committer the crash left, taken at the crash point.
    crashed: Option<TestCommitter>,
    /// Set at the crash point, which cuts off the sends of this process ([`UntilCrash`]).
    sends_end: std::sync::Arc<std::sync::atomic::AtomicBool>,
}

impl Persisting {
    /// A durable run of `roots`, compiled from `source`, over `committer`.
    fn start(
        source: &str,
        roots: Vec<crate::interpreter::sinks::ProducerSlot>,
        committer: TestCommitter,
        crash: Option<Crash>,
    ) -> Self {
        use std::hash::{Hash, Hasher};
        let mut program = std::hash::DefaultHasher::new();
        source.hash(&mut program);
        let durable_run = crate::interpreter::durability::DurableRun::start(
            committer.checkpoint_committer(),
            program.finish(),
            &roots,
        )
        .unwrap_or_else(|refused| panic!("the committer opens: {refused:?}"));
        let gates = durable_run.gates();
        Self {
            roots,
            committer,
            durable_run,
            gates,
            steps: 0,
            crash,
            pending_at_crash: None,
            crashed: None,
            sends_end: std::sync::Arc::default(),
        }
    }

    /// Make every batch durable and pass on what it covers, as a committer that lags does once the
    /// run that ended gives it time, until no gate holds a release.
    ///
    /// A release moves one gated holder further per round. A gate that passes a release on lets
    /// its holder release its own input, and the forward is an operation whose record the next
    /// round's batch holds. A run whose last steps left releases at several gated holders in a
    /// chain needs a round per holder. A gated holder releases its input only once its own gate
    /// passes a release on, so the rounds stop after at most one per gate. Each round runs a pass
    /// of its own as well, so a pass the commit thread left for later does not race the check.
    fn settle(&mut self) {
        let rounds = self.gates.len() + 2;
        for _ in 0..rounds {
            self.committer.flush();
            self.durable_run.pass_over(&self.roots);
            if let Some(failed) = self.durable_run.failure() {
                panic!("{failed}");
            }
            if self.durable_run.holding() == 0 {
                return;
            }
        }
    }
}

impl crate::interpreter::dispatcher::RunObserver for Persisting {
    /// A drained boundary is a crash point as a step is. With workers claiming, the coordinator
    /// runs few packages itself, and a run can reach no other crash point.
    fn drained(&mut self, _changed: bool) -> std::ops::ControlFlow<()> {
        self.stepped();
        std::ops::ControlFlow::Break(())
    }

    fn stepped(&mut self) {
        if let Some(failed) = self.durable_run.failure() {
            panic!("{failed}");
        }
        self.steps += 1;
        let pending = match self.crash {
            Some(Crash::Step { after, kept }) if after == self.steps => {
                let mut pending = self.committer.uncommitted();
                match kept {
                    Some(Kept::AllBut(file)) => {
                        pending.split_files = self.committer.committer.halt_with_all_but(file);
                    }
                    keep => {
                        if let Some(Kept::First(count)) = keep {
                            self.committer.committer.flush_first(count);
                        } else {
                            self.committer.at_crash_point(self.steps);
                        }
                        self.committer
                            .halt_with_at_least(0)
                            .expect("a crash always halts the committer");
                    }
                }
                pending
            }
            Some(Crash::FirstPending) => {
                // A store's wait can demand a commit between observing the queue and halting it.
                // Count the batches lost and stop committing under the same queue lock.
                let Some(lost) = self.committer.halt_with_at_least(1) else {
                    return;
                };
                Pending {
                    batches: lost,
                    files: 0,
                    split_files: false,
                }
            }
            _ => {
                self.committer.at_crash_point(self.steps);
                return;
            }
        };
        self.pending_at_crash = Some(pending);
        // A crash stops all threads at one instant. The test stops the committer before taking
        // the copy, then cuts off delivery to the recipient. Recovery can repeat a send between
        // those cuts, since a commit it named is durable. It cannot skip an undelivered send.
        self.crashed = Some(self.committer.crashed());
        self.sends_end
            .store(true, std::sync::atomic::Ordering::SeqCst);
        self.durable_run.stop_passes();
        std::panic::resume_unwind(Box::new(Crashed));
    }

    fn settling(&mut self) -> bool {
        self.durable_run.settling()
    }
}

/// The bytes a durable run of `source` over `rows` rows of `source1` writes per step, read in
/// morsels of 64 rows. Prints the rows, steps, bytes and bytes per step.
fn bytes_written_per_step(source: &str, rows: u64) {
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst {
            answers: main.clone(),
            ..KeepsFirst::default()
        });
    let entries: Vec<(Value, Value)> = (0..rows)
        .map(|key| (Value::UInt(key), Value::Int(key as i64)))
        .collect();
    let (_ctx, _feed, slot, targets) = compiled_over_source1(
        source,
        &entries,
        crate::interpreter::Predicate::True,
        &recipient,
    );
    let committer = TestCommitter::new(Durable::memory(1));
    let memory = committer.committer.clone();
    let mut observer = Persisting::start(source, vec![slot], committer, None);
    while let crate::interpreter::dispatcher::Ended::Paused(_) = targets
        .run_with_workers(64, 1, &mut observer)
        .unwrap_or_else(|refused| panic!("{refused}"))
    {}
    let written = memory.written();
    println!(
        "BYTES rows={rows} steps={} written={written} per_step={}",
        observer.steps,
        written / observer.steps.max(1)
    );
}

/// [`bytes_written_per_step`] for a group-by of 4000 rows into one sum per row. Run with
/// `cargo test --release -p cambra --lib -- --ignored bytes_written_per_step --nocapture`.
#[test]
#[ignore = "a measurement, which prints and checks nothing"]
fn bytes_written_per_step_by_a_group_by() {
    bytes_written_per_step("[sum(g) for g in groupby(source1(), \\x -> x)]", 4000);
}

/// [`bytes_written_per_step`] for a loop over 4000 rows, whose induction store holds the sum.
#[test]
#[ignore = "a measurement, which prints and checks nothing"]
fn bytes_written_per_step_by_a_loop() {
    bytes_written_per_step(
        indoc! {"
            total := 0
            for x in source1():
                total += x
            total
        "},
        4000,
    );
}

/// [`bytes_written_per_step`] for a loop over 4000 rows that feeds its running sum out.
#[test]
#[ignore = "a measurement, which prints and checks nothing"]
fn bytes_written_per_step_by_a_loop_feeding_out() {
    bytes_written_per_step(
        indoc! {"
            out: Feed(_)
            total := 0
            for x in source1():
                total += x
                out << total
            out
        "},
        4000,
    );
}

/// [`bytes_written_per_step`] for a transaction per row of 4000 rows that reply nothing.
#[test]
#[ignore = "a measurement, which prints and checks nothing"]
fn bytes_written_per_step_by_a_transaction() {
    bytes_written_per_step(
        indoc! {"
            pool: Cell(Int) := 100
            for x in source1():
                with begin():
                    pool := pool - x
            await_final(pool)
        "},
        4000,
    );
}

/// [`bytes_written_per_step`] for a transaction per row of 4000 rows, each replying, so the
/// transaction store's changelog and the reply tap's `RekeySorted` grow with the run.
#[test]
#[ignore = "a measurement, which prints and checks nothing"]
fn bytes_written_per_step_by_a_reply_per_transaction() {
    bytes_written_per_step(
        indoc! {"
            out: Feed(_)
            pool: Cell(Int) := 100
            for x in source1():
                with begin():
                    pool := pool - x
                    out << pool
            out
        "},
        4000,
    );
}

/// One process's sink in front of a recipient that outlives the process: it passes each send on
/// until the process crashes ([`Persisting::sends_end`]), and drops every send after.
struct UntilCrash {
    recipient: std::sync::Arc<dyn crate::interpreter::DataSink>,
    crashed: std::sync::Arc<std::sync::atomic::AtomicBool>,
}

impl crate::interpreter::DataSink for UntilCrash {
    fn process(
        &self,
        tile: &crate::interpreter::Tile,
    ) -> Result<(), crate::interpreter::SinkError> {
        match self.crashed.load(std::sync::atomic::Ordering::SeqCst) {
            true => Ok(()),
            false => self.recipient.process(tile),
        }
    }

    fn consumes_whole_rows(&self) -> bool {
        self.recipient.consumes_whole_rows()
    }

    fn batch_identity(&self) -> usize {
        self.recipient.batch_identity()
    }

    fn durable_through(&self) -> Option<u64> {
        self.recipient.durable_through()
    }

    fn flush(&self) -> Result<(), crate::interpreter::SinkError> {
        self.recipient.flush()
    }
}

/// A `main` output's recipient that stands outside the processes of a run and its recoveries:
/// it sends `answers` each outermost key once, and a value with no keys until it has sent a
/// terminal one. A recovered run sends again every output its sink had sent and not yet persisted
/// as released (`docs/durability.md`, "Sinks persist their release"), and the recipient checks
/// that each output it is sent again holds the value it was sent first.
#[derive(Default)]
struct KeepsFirst {
    answers: std::sync::Arc<MainAnswers>,
    /// Each key sent, with its value.
    keys: std::sync::Mutex<std::collections::HashMap<Value, Value>>,
    /// The terminal value with no keys sent, once there is one.
    terminal: std::sync::Mutex<Option<crate::interpreter::Tile>>,
}

impl crate::interpreter::DataSink for KeepsFirst {
    fn process(
        &self,
        tile: &crate::interpreter::Tile,
    ) -> Result<(), crate::interpreter::SinkError> {
        let mut tile = tile.clone();
        // A deleted key carries nothing to a recipient, and one beside a live copy of the key
        // sent earlier would merge as a second copy.
        tile.compact();
        if let crate::interpreter::Tile::DataFunction {
            domain, deleted, ..
        } = &tile
        {
            let values: std::collections::HashMap<Value, Value> =
                crate::interpreter::test_sink::tile_rows(&tile, 1)
                    .expect("an answer is a valid tile")
                    .remove(0)
                    .as_function()
                    .iter()
                    .map(|binding| (binding.input.clone(), binding.output.clone()))
                    .collect();
            let mut keys = self.keys.lock().expect("no answer panics");
            debug_assert!(deleted.is_empty(), "a compacted answer has no deleted key");
            let fresh: Vec<bool> = (0..domain.len())
                .map(|at| {
                    let key = domain.index_at(at);
                    let value = &values[&key];
                    match keys.get(&key) {
                        Some(first) => {
                            assert_eq!(first, value, "a key sent again holds the value sent first");
                            false
                        }
                        None => {
                            keys.insert(key, value.clone());
                            true
                        }
                    }
                })
                .collect();
            tile.retain_keys(&fresh);
        } else {
            // An empty answer that is not terminal holds nothing, and the driver prints none.
            if !is_printed(&tile) {
                return Ok(());
            }
            let mut terminal = self.terminal.lock().expect("no answer panics");
            if let Some(first) = &*terminal {
                assert_eq!(
                    *first, tile,
                    "a terminal answer sent again is the one sent first"
                );
                return Ok(());
            }
            if tile.is_terminal() {
                *terminal = Some(tile.clone());
            }
        }
        self.answers.process(&tile)
    }
}

/// A durable run's start marks every fan-out of the program's operator map that the graph holds as
/// one the run has served (`FanOut::in_durable_run`). A map can record a fan-out that no reader
/// subscribed, and no replay reaches one. The cases are a transaction store's cyclic fan-out, an
/// induction store's, whose recurrence slot closes its cycle, the stores of a nested loop, and a
/// binding that only a loop's body reads, which the walk reaches only through the store's read.
#[rstest::rstest]
#[case::a_transaction(indoc! {"
    xs = [1, 2, 3]
    pool: Cell(Int) := 100
    for x in xs:
        with begin():
            pool := pool - x
    await_final(pool)
"})]
#[case::an_induction_loop(indoc! {"
    out = test_sink()
    xs = [1, 2, 3]
    total := 0
    for x in xs:
        total += x
    out << total
"})]
#[case::a_nested_loop_over_a_binding_its_body_reads(indoc! {"
    out = test_sink()
    ys = [1, 2]
    total := 0
    for x in [1, 2, 3]:
        for y in ys:
            total += x * y
    out << total
"})]
fn every_fan_out_of_a_started_durable_run_is_marked(#[case] source: &str) {
    let mut ctx = GlobalContext::default();
    let _out = ctx.register_test_sink("out");
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let operators = ctx.take_operator_map().operators();
    assert!(
        operators.iter().any(|fan| fan.cached_tile().is_some()),
        "the map holds a store's cyclic fan-out: {source}"
    );
    assert!(
        operators.iter().any(|fan| fan.cached_tile().is_none()),
        "the map holds a binding's fan-out: {source}"
    );
    assert!(operators.iter().all(|fan| !fan.in_durable_run()));
    let mut roots: Vec<crate::interpreter::sinks::ProducerSlot> = program
        .outputs
        .iter()
        .filter_map(|output| output.sink_consumer.as_ref())
        .map(|consumer| consumer.producer_slot().clone())
        .collect();
    if let Some(producer) = program.main_mut().and_then(|output| output.producer.take()) {
        roots.push(std::sync::Arc::new(std::sync::RwLock::new(Some(producer))));
    }
    let committer =
        std::sync::Arc::new(crate::interpreter::durability::CheckpointCommitter::in_memory());
    let _durable_run = crate::interpreter::durability::DurableRun::start(committer, 0, &roots)
        .expect("empty storage starts a run");
    assert!(
        operators
            .iter()
            .filter(|fan| fan.subscribed())
            .all(|fan| fan.in_durable_run()),
        "every fan-out the graph holds is marked: {source}"
    );
}

/// A compilation of `source` over a source `source1` holding `entries` with `yielded`, and the
/// run of its `main` output into `main`.
fn compiled_over_source1(
    source: &str,
    entries: &[(Value, Value)],
    yielded: crate::interpreter::Predicate,
    main: &std::sync::Arc<dyn crate::interpreter::DataSink>,
) -> (
    GlobalContext,
    crate::ccl::SourceDefinition<TestDataSource>,
    crate::interpreter::sinks::ProducerSlot,
    crate::interpreter::dispatcher::Targets,
) {
    let mut ctx = GlobalContext::default();
    let feed = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    ctx.register_source(feed.clone());
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let producer = program
        .main_mut()
        .and_then(|output| output.producer.take())
        .expect("a `main` output");
    let slot: crate::interpreter::sinks::ProducerSlot =
        std::sync::Arc::new(std::sync::RwLock::new(Some(producer)));
    let mut targets = crate::interpreter::dispatcher::Targets::default();
    targets.add_main(&program, slot.clone(), main.clone());
    let mut written = feed.write().unwrap_or_else(PoisonError::into_inner);
    written.add_data(entries);
    written.set_yield_predicate(yielded);
    drop(written);
    (ctx, feed, slot, targets)
}

/// Run `run`'s source over `two_batches` in a process that stops, recover in another from the
/// committer it leaves, run what is left, and check the answer. Answers how many batches were not
/// durable yet at the crash, before the crash made any durable (0 without a crash). Where the run
/// ends before the crash point `crash` names, it checks that run's answer and answers `None`.
///
/// With `crash` `None`, the process stops at the first delivery's pause and every write is
/// durable there. Otherwise it crashes as `crash` says ([`Persisting`]), and the writes not yet
/// durable are lost. Both runs use `workers` workers. The crash points are the coordinator's
/// top-level steps, and a crash after step 𝑠 runs the 𝑠 steps before it again.
fn recovers(run: &Run<'_>, durable: Durable, crash: Option<Crash>) -> Option<Pending> {
    recover_inspecting(run, durable, crash, |_, _| {})
}

fn recover_inspecting(
    run: &Run<'_>,
    durable: Durable,
    crash: Option<Crash>,
    inspect: impl FnOnce(&crate::interpreter::durability::CheckpointCommitter, &Persisting),
) -> Option<Pending> {
    let Run {
        source,
        expected,
        rows,
        retains,
        workers,
    } = *run;
    use crate::interpreter::dispatcher::Ended;
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst {
            answers: main.clone(),
            ..KeepsFirst::default()
        });
    let batches = two_batches();
    let delivered = std::cell::Cell::new(1);
    let (committer, released, old_source, pending, passed_on, stopped) = {
        let sends_end = std::sync::Arc::<std::sync::atomic::AtomicBool>::default();
        let first: std::sync::Arc<dyn crate::interpreter::DataSink> =
            std::sync::Arc::new(UntilCrash {
                recipient: recipient.clone(),
                crashed: sends_end.clone(),
            });
        let (_ctx, feed, slot, targets) =
            compiled_over_source1(source, &batches[0].0, batches[0].1.clone(), &first);
        let mut observer =
            Persisting::start(source, vec![slot], TestCommitter::new(durable), crash);
        observer.sends_end = sends_end;
        let run = |observer: &mut Persisting| match targets
            .run_with_workers(rows, workers, observer)
            .unwrap_or_else(|refused| panic!("{refused}"))
        {
            Ended::Paused(_) => true,
            Ended::Done(_) => false,
        };
        let crashed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            assert!(
                run(&mut observer),
                "the first delivery's run pauses: {source}"
            );
            if crash.is_none() {
                return;
            }
            let mut written = feed.write().unwrap_or_else(PoisonError::into_inner);
            written.add_data(&batches[1].0);
            written.set_yield_predicate(batches[1].1.clone());
            drop(written);
            delivered.set(2);
            // The run pauses at each drained boundary, so it runs again until it ends.
            let mut pauses = 0;
            while run(&mut observer) {
                pauses += 1;
                assert!(
                    pauses < RUNS_TO_END,
                    "the last delivery's run ends: {source}"
                );
            }
        }));
        match (crashed, crash) {
            (Ok(()), None) => observer.committer.flush(),
            (Ok(()), Some(_)) => {
                // The run ended before the crash point, so it ran whole in one process, and its
                // answer is checked as one run's.
                let value = main.kept.value().expect("the `main` output's value");
                let rendered = rendered_in_key_order(&value);
                assert!(
                    expected.holds(&rendered),
                    "{source}, ending before {crash:?}, at {workers} workers: {rendered}"
                );
                return None;
            }
            (Err(payload), Some(_)) if payload.is::<Crashed>() => {}
            (Err(payload), _) => std::panic::resume_unwind(payload),
        }
        let pending = observer.pending_at_crash;
        let passed_on: Vec<crate::interpreter::TileGuard> =
            observer.gates.iter().map(|gate| gate.forwarded()).collect();
        let crashed = observer
            .crashed
            .take()
            .unwrap_or_else(|| observer.committer.crashed());
        let stopped = observer.committer.committer.clone();
        drop(observer);
        let released = feed
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get_released_predicate();
        (
            crashed,
            released,
            feed.downgrade(),
            pending,
            passed_on,
            stopped,
        )
    };
    assert!(
        old_source.upgrade().is_none(),
        "the committer holds no handle on the first process's source: {source}"
    );
    let delivered = delivered.get();
    let kept: Vec<(Value, Value)> = batches[..delivered]
        .iter()
        .flat_map(|(entries, _)| entries.iter().cloned())
        .filter(|(key, _)| retains || !released.contains(key))
        .collect();
    let (_ctx, feed, slot, targets) =
        compiled_over_source1(source, &kept, batches[delivered - 1].1.clone(), &recipient);
    let mut observer = Persisting::start(source, vec![slot], committer, None);
    inspect(&stopped, &observer);
    drop(stopped);
    // A gate passes a release on only once a durable batch covers it, so each holder the stopped
    // run gated at its start has released, once recovered, at least what its gate had passed on.
    // Recovery releases a holder only through the replayed releases of breakers and roots, which
    // reach it through non-breakers that have read nothing. A gate starts at what its holder has
    // released, so the recovered gates' `issued` is what the recovery released.
    assert_eq!(
        observer.gates.len(),
        passed_on.len(),
        "two compilations of one text have as many holders: {source}"
    );
    for (at, (passed_on, recovered)) in passed_on.iter().zip(&observer.gates).enumerate() {
        let recovered = recovered.issued();
        assert!(
            recovered.subsumes(passed_on),
            "holder {at} recovers what its gate had passed on, {passed_on:?}, released only \
             {recovered:?}: {source}, crash after {crash:?}"
        );
    }
    let mut run = || {
        targets
            .run_with_workers(rows, workers, &mut observer)
            .unwrap_or_else(|refused| panic!("{refused}"))
    };
    if delivered == 1 {
        assert!(
            matches!(run(), Ended::Paused(_)),
            "the recovered run pauses before the last delivery: {source}"
        );
        let mut written = feed.write().unwrap_or_else(PoisonError::into_inner);
        written.add_data(&batches[1].0);
        written.set_yield_predicate(batches[1].1.clone());
        drop(written);
    }
    let mut pauses = 0;
    while !matches!(run(), Ended::Done(_)) {
        pauses += 1;
        assert!(
            pauses < RUNS_TO_END,
            "the recovered run ends after the last delivery: {source}, crash after {crash:?}"
        );
    }
    observer.settle();
    let holding = observer.durable_run.holding();
    assert_eq!(
        holding, 0,
        "a settled run's gates hold nothing: {source}, crash after {crash:?}"
    );
    let value = main.kept.value().expect("the `main` output's value");
    let rendered = rendered_in_key_order(&value);
    assert!(
        expected.holds(&rendered),
        "{source}, crash after {crash:?}, at {workers} workers: {rendered}"
    );
    let released = feed
        .read()
        .unwrap_or_else(PoisonError::into_inner)
        .get_released_predicate();
    let unreleased: Vec<Value> = batches
        .iter()
        .flat_map(|(entries, _)| entries.iter().map(|(key, _)| key.clone()))
        .filter(|key| !released.contains(key))
        .collect();
    assert!(
        unreleased.is_empty(),
        "the recovered run releases every source position, not {unreleased:?}: {source}, crash \
         after {crash:?}"
    );
    assert!(
        main.printed
            .lock()
            .expect("no answer panics")
            .iter()
            .any(crate::interpreter::Tile::is_terminal),
        "the recipient is sent an answer that states the output complete: {source}, crash after \
         {crash:?}"
    );
    if let Value::Function(_) = &value {
        assert_eq!(
            main.keys.load(std::sync::atomic::Ordering::SeqCst),
            value.as_function().iter().count(),
            "the recipient is sent each key once, across the crash: {source}, crash after \
             {crash:?}"
        );
    }
    Some(pending.unwrap_or_default())
}

/// A sink that batches its writes in front of `recipient`: it sends the recipient a tile only
/// once the tile is durable, and lags its count of durable tiles one tile behind `process`, so
/// each consume's send stays not durable until the next. A flush makes every tile durable. A
/// crash loses the tiles not yet durable: the recovered process builds a new sink over the same
/// recipient.
///
/// Each count it answers checks that the root's record holds no release of a key of a tile not yet
/// durable (`DataSink::durable_through`). The root itself releases each answer at once.
struct LagsDurable {
    recipient: std::sync::Arc<dyn crate::interpreter::DataSink>,
    /// The `main` output's root, whose release the sink checks.
    root: std::sync::OnceLock<crate::interpreter::sinks::ProducerSlot>,
    // shared-state-ok: the test sink's own buffer, which only the breaker that sends to it reaches.
    state: std::sync::Mutex<LagsState>,
}

#[derive(Default)]
struct LagsState {
    /// The tiles sent and not yet durable, in send order.
    buffered: std::collections::VecDeque<crate::interpreter::Tile>,
    /// How many tiles are durable.
    durable: u64,
}

impl LagsDurable {
    fn new(recipient: std::sync::Arc<dyn crate::interpreter::DataSink>) -> Self {
        Self {
            recipient,
            root: std::sync::OnceLock::new(),
            state: std::sync::Mutex::default(),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, LagsState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Make every tile durable but the last `behind`, and send them to the recipient.
    fn make_durable(&self, state: &mut LagsState, behind: usize) {
        while state.buffered.len() > behind {
            let tile = state
                .buffered
                .pop_front()
                .expect("a buffered tile is there");
            self.recipient
                .process(&tile)
                .expect("the recipient takes every tile");
            state.durable += 1;
        }
    }

    /// Check that the root's latest record holds no release of a key of a tile not yet durable.
    /// The check skips a call made while the root's slot is locked for writing.
    fn check_released(&self, state: &LagsState) {
        let Some(root) = self.root.get() else {
            return;
        };
        let Ok(root) = root.try_read() else {
            return;
        };
        let Some(capture) = root
            .as_ref()
            .expect("the root holds its producer")
            .base()
            .capture
            .get()
            .cloned()
        else {
            return;
        };
        let released = capture.recorded_release();
        for tile in &state.buffered {
            let crate::interpreter::Tile::DataFunction { domain, .. } = tile else {
                continue;
            };
            for at in 0..domain.len() {
                let key = domain.index_at(at);
                let guard = crate::interpreter::TileGuard::Function(
                    crate::interpreter::FunctionGuard::Domain(
                        crate::interpreter::Predicate::point(key.clone()),
                    ),
                );
                assert!(
                    !released.subsumes(&guard),
                    "the root's record releases key {key:?} before the sink makes it durable: \
                     {released:?}"
                );
            }
        }
    }
}

impl crate::interpreter::DataSink for LagsDurable {
    fn process(
        &self,
        tile: &crate::interpreter::Tile,
    ) -> Result<(), crate::interpreter::SinkError> {
        let mut state = self.state();
        self.check_released(&state);
        state.buffered.push_back(tile.clone());
        self.make_durable(&mut state, 1);
        Ok(())
    }

    fn durable_through(&self) -> Option<u64> {
        let state = self.state();
        self.check_released(&state);
        Some(state.durable)
    }

    fn flush(&self) -> Result<(), crate::interpreter::SinkError> {
        let mut state = self.state();
        self.make_durable(&mut state, 0);
        Ok(())
    }
}

#[test]
fn two_wrappers_of_a_batching_sink_share_one_sender_claim() {
    use crate::interpreter::tile_operators::SinkBreaker;
    use std::sync::Arc;

    let sink = Arc::new(LagsDurable::new(Arc::new(KeepsFirst::default())));
    let wrapper = || {
        Arc::new(UntilCrash {
            recipient: sink.clone(),
            crashed: Arc::default(),
        })
    };
    let _first = SinkBreaker::new(Arc::default(), wrapper()).unwrap();
    let Err(error) = SinkBreaker::new(Arc::default(), wrapper()) else {
        panic!("two wrappers cannot number sends against the same counter")
    };
    assert!(error.0.contains("already has a live sender"));
}

/// A `main` output over a sink that makes its tiles durable one tile after `process` returns
/// ([`LagsDurable`]) loses no row across a crash at any crash point, and the root's record releases
/// no key before the sink makes it durable. The run crashes as
/// [`a_run_recovered_from_a_checkpoint_answers_as_one_run`]'s does, over storage in memory, and the
/// recovered process sends to a new sink in front of the same recipient.
#[rstest_log::rstest]
fn a_batching_sink_loses_no_row_across_a_crash(#[values(1, 4)] workers: usize) {
    let source = "[x * 10 for x in source1()]";
    let mut step = 1;
    while batching_sink_recovers(source, workers, step) {
        step += 1;
    }
    assert!(step > 1, "a run takes a step");
}

/// Run `source` over [`two_batches`] into a [`LagsDurable`] sink, crash after crash point `step`,
/// recover in another process over the same source and recipient, and check that the recipient
/// holds every row. Answers whether the run reached the crash point.
fn batching_sink_recovers(source: &str, workers: usize, step: usize) -> bool {
    use crate::interpreter::dispatcher::Ended;
    let expected = "[u0: 10, u1: 20, u2: 30, u3: 40, u4: 50]";
    let main = std::sync::Arc::new(MainAnswers::default());
    let recipient: std::sync::Arc<dyn crate::interpreter::DataSink> =
        std::sync::Arc::new(KeepsFirst {
            answers: main.clone(),
            ..KeepsFirst::default()
        });
    let batches = two_batches();
    // A worker can finish a flush during unwind. Cut off the recipient so recovery
    // has to supply every row that was still buffered when the process crashed.
    let sends_end = std::sync::Arc::<std::sync::atomic::AtomicBool>::default();
    let first = std::sync::Arc::new(LagsDurable::new(std::sync::Arc::new(UntilCrash {
        recipient: recipient.clone(),
        crashed: sends_end.clone(),
    })));
    let first_sink: std::sync::Arc<dyn crate::interpreter::DataSink> = first.clone();
    let (_ctx, feed, slot, targets) =
        compiled_over_source1(source, &batches[0].0, batches[0].1.clone(), &first_sink);
    first
        .root
        .set(slot.clone())
        .unwrap_or_else(|_| unreachable!("a sink checks one root"));
    let mut observer = Persisting::start(
        source,
        vec![slot],
        TestCommitter::new(Durable::memory(LAG)),
        Some(Crash::after(step)),
    );
    observer.sends_end = sends_end;
    let run = |observer: &mut Persisting| match targets
        .run_with_workers(1, workers, observer)
        .unwrap_or_else(|refused| panic!("{refused}"))
    {
        Ended::Paused(_) => true,
        Ended::Done(_) => false,
    };
    let crashed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        assert!(run(&mut observer), "the first delivery's run pauses");
        let mut written = feed.write().unwrap_or_else(PoisonError::into_inner);
        written.add_data(&batches[1].0);
        written.set_yield_predicate(batches[1].1.clone());
        drop(written);
        let mut pauses = 0;
        while run(&mut observer) {
            pauses += 1;
            assert!(pauses < RUNS_TO_END, "the last delivery's run ends");
        }
    }));
    match crashed {
        Ok(()) => {
            let value = main.kept.value().expect("the `main` output's value");
            assert_eq!(rendered_in_key_order(&value), expected);
            return false;
        }
        Err(payload) if payload.is::<Crashed>() => {}
        Err(payload) => std::panic::resume_unwind(payload),
    }
    let committer = observer
        .crashed
        .take()
        .expect("a crash leaves the committer it crashed over");
    drop((observer, targets, _ctx, feed, first, first_sink));

    // The recovered source holds every row, as a topic does: the source's own release is not
    // what this test checks.
    let all: Vec<(Value, Value)> = batches
        .iter()
        .flat_map(|(entries, _)| entries.iter().cloned())
        .collect();
    let second = std::sync::Arc::new(LagsDurable::new(recipient));
    let second_sink: std::sync::Arc<dyn crate::interpreter::DataSink> = second.clone();
    let (_ctx, _feed, slot, targets) = compiled_over_source1(
        source,
        &all,
        crate::interpreter::Predicate::True,
        &second_sink,
    );
    second
        .root
        .set(slot.clone())
        .unwrap_or_else(|_| unreachable!("a sink checks one root"));
    let mut observer = Persisting::start(source, vec![slot], committer, None);
    let mut pauses = 0;
    while !matches!(
        targets
            .run_with_workers(1, workers, &mut observer)
            .unwrap_or_else(|refused| panic!("{refused}")),
        Ended::Done(_)
    ) {
        pauses += 1;
        assert!(
            pauses < RUNS_TO_END,
            "the recovered run ends, crash after {step}"
        );
    }
    observer.settle();
    assert_eq!(
        second.state().buffered.len(),
        0,
        "the finish makes every tile durable"
    );
    let value = main.kept.value().expect("the `main` output's value");
    assert_eq!(
        rendered_in_key_order(&value),
        expected,
        "every row reaches the recipient, crash after {step} at {workers} workers"
    );
    true
}

/// A sink that makes its tiles durable only at a flush, and lists the keys of each tile it is
/// sent, in send order.
#[derive(Default)]
struct DurableAtFlush {
    // shared-state-ok: the test sink's own record, which only the breaker that sends to it reaches.
    state: std::sync::Mutex<FlushState>,
}

#[derive(Default)]
struct FlushState {
    /// The keys of every tile sent, in send order.
    keys: Vec<Value>,
    /// How many tiles were sent.
    sent: u64,
    /// How many tiles are durable: those sent before the latest flush.
    durable: u64,
}

impl DurableAtFlush {
    /// The keys sent so far, in send order.
    fn keys(&self) -> Vec<Value> {
        self.state
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .keys
            .clone()
    }
}

impl crate::interpreter::DataSink for DurableAtFlush {
    fn process(
        &self,
        tile: &crate::interpreter::Tile,
    ) -> Result<(), crate::interpreter::SinkError> {
        let mut tile = tile.clone();
        tile.compact();
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if let crate::interpreter::Tile::DataFunction { domain, .. } = &tile {
            state
                .keys
                .extend((0..domain.len()).map(|at| domain.index_at(at)));
        }
        state.sent += 1;
        Ok(())
    }

    fn durable_through(&self) -> Option<u64> {
        Some(
            self.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .durable,
        )
    }

    fn flush(&self) -> Result<(), crate::interpreter::SinkError> {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.durable = state.sent;
        Ok(())
    }
}

/// A run paused between two deliveries releases the rows a batching sink was sent before the
/// pause, so the run after it sends the sink each key once.
#[test]
fn a_batching_sink_is_sent_each_key_once_across_a_pause() {
    use crate::interpreter::dispatcher::Ended;
    let sink = std::sync::Arc::new(DurableAtFlush::default());
    let main: std::sync::Arc<dyn crate::interpreter::DataSink> = sink.clone();
    let batches = two_batches();
    let (_ctx, feed, _slot, targets) = compiled_over_source1(
        "[x * 10 for x in source1()]",
        &batches[0].0,
        batches[0].1.clone(),
        &main,
    );
    let run = || {
        targets
            .run_with_workers(1, 1, &mut PauseAtOnce)
            .unwrap_or_else(|refused| panic!("{refused}"))
    };
    assert!(
        matches!(run(), Ended::Paused(_)),
        "the first delivery's run pauses"
    );
    let first: Vec<Value> = (0..3).map(Value::UInt).collect();
    assert_eq!(sink.keys(), first, "the first delivery's rows");
    {
        let state = sink.state.lock().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(
            state.durable, state.sent,
            "the pause flushes the sink outside a durable run too"
        );
    }
    let mut written = feed.write().unwrap_or_else(PoisonError::into_inner);
    written.add_data(&batches[1].0);
    written.set_yield_predicate(batches[1].1.clone());
    drop(written);
    let mut runs = 0;
    while let Ended::Paused(_) = run() {
        runs += 1;
        assert!(runs < RUNS_TO_END, "the last delivery's run ends");
    }
    let all: Vec<Value> = (0..5).map(Value::UInt).collect();
    assert_eq!(sink.keys(), all, "each key is sent once, in delivery order");
}

/// [`one_key_batches`] with a last delivery that adds no key and calls the source complete.
fn one_key_batches_then_empty(batches: u64) -> Vec<Batch> {
    let mut all = one_key_batches(batches);
    all[batches as usize - 1].1 =
        crate::interpreter::Predicate::at_or_below(Value::UInt(batches - 1));
    all.push((Vec::new(), crate::interpreter::Predicate::True));
    all
}

/// Main-output packages produce the expected values and a terminal completion statement.
#[rstest_log::rstest]
#[case::a_map("[x * 10 for x in source1()]", "[u0: 10, u1: 20, u2: 30]")]
#[case::a_filter_dropping_a_key("[x for x in source1() if x != 2]", "[u0: 1, u2: 3]")]
#[case::a_sum("sum(source1())", "6")]
#[case::a_filter_reading_a_sum(
    "[x for x in source1() if sum([1, 2, 3]) > 5]",
    "[u0: 1, u1: 2, u2: 3]"
)]
#[case::a_map_reading_a_sum("[x + sum([1, 2]) for x in source1()]", "[u0: 4, u1: 5, u2: 6]")]
#[case::a_filter_reading_a_live_sum(
    "[x for x in source1() if sum(source1()) > 2]",
    "[u0: 1, u1: 2, u2: 3]"
)]
fn the_main_output_delivers_its_complete_value(
    #[case] source: &str,
    #[case] expected: &str,
    #[values(one_key_batches(3), one_key_batches_then_empty(3))] batches: Vec<Batch>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let dispatched = dispatched_live_main(source, rows, batches);
    let merged = dispatched
        .printed
        .into_iter()
        .reduce(|mut held, tile| {
            held.merge(tile);
            held
        })
        .expect("main emits");
    assert!(merged.is_terminal(), "{source}: main completes");
    assert_eq!(
        rendered_in_key_order(&super::helpers::materialized_row(merged)),
        expected,
        "{source}"
    );
}

/// A map or a filter over a live source at the `main` output takes each delivery's keys as they
/// arrive: the run places the entry before the `main` output's consumer in the output's pipeline,
/// so a push of a delivery's keys reaches it restated, and the output is sent the first
/// delivery's keys before the second arrives.
#[rstest_log::rstest]
#[case::a_map(
    "[x * 10 for x in source1()]",
    (0..5).map(|key| (key, 10 * (key as i64 + 1))).collect(),
    3
)]
#[case::a_filter(
    "[x for x in source1() if x > 2]",
    (2..5).map(|key| (key, key as i64 + 1)).collect(),
    1
)]
fn a_map_over_a_live_source_at_main(
    #[case] source: &str,
    #[case] expected: Vec<(u64, i64)>,
    #[case] first: usize,
    #[values(1, usize::MAX)] rows: usize,
) {
    let LiveMain {
        value,
        planned,
        sent,
        ..
    } = dispatched_live_main(source, rows, two_batches());
    assert_eq!(keyed_ints(&value), expected);
    assert_eq!(
        sent,
        [first],
        "the first delivery's keys reach the `main` output before the second delivery"
    );
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("SinkBreaker")),
        "the `main` output's pipeline is notified of each delivery: {planned:?}"
    );
}

/// An aggregate per row over a live source at the `main` output sends the first delivery's rows
/// before the second arrives: `MapAggregate` pushes only what `push_held` asks of it, which each
/// pass of a live run does once its claims run out (`drive`).
#[rstest_log::rstest]
fn an_aggregate_per_row_over_a_live_source_at_main(#[values(1, usize::MAX)] rows: usize) {
    let LiveMain { value, sent, .. } = dispatched_live_main(
        "[max([x * s for s in [1, 10]]) for x in source1()]",
        rows,
        two_batches(),
    );
    assert_eq!(
        keyed_ints(&value),
        (0..5)
            .map(|key| (key, 10 * (key as i64 + 1)))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        sent,
        [3],
        "the first delivery's rows reach the `main` output before the second delivery"
    );
}

/// A filter over a live source that reads a sum takes the source's arrivals and holds them until
/// the sum is decided. A sum over a literal is decided before the first delivery, so the first
/// delivery's rows are answered as they arrive. A sum over the live source is decided only at the
/// last delivery, so the first delivery's rows stay waiting for inputs until then.
#[rstest_log::rstest]
#[case::a_sum_over_a_literal("[x for x in source1() if sum([1, 2, 3]) > 5]", 3)]
#[case::a_sum_over_the_source("[x for x in source1() if sum(source1()) > 2]", 0)]
fn a_filter_over_a_live_source_reading_a_sum(
    #[case] source: &str,
    #[case] first: usize,
    #[values(1, usize::MAX)] rows: usize,
) {
    let LiveMain {
        value,
        planned,
        sent,
        ..
    } = dispatched_live_main(source, rows, two_batches());
    assert_eq!(
        keyed_ints(&value),
        (0..5).map(|key| (key, key as i64 + 1)).collect::<Vec<_>>()
    );
    assert_eq!(
        sent,
        [first],
        "the `main` output is sent the first delivery's rows once the sum is final"
    );
    assert!(
        planned.iter().any(|plan| plan.external_inputs > 0
            && plan.held
            && plan.name.starts_with("SinkBreaker")),
        "the `main` output's pipeline takes arrivals and holds them until their inputs complete: {planned:?}"
    );
}

/// The readers of a pipeline with a live source beneath it read no input whole: the inner
/// comprehension's memo, the per-row sum and the outer comprehension's memo each hold their rows
/// until the pipelines they read have completed them (`src/interpreter/design-dispatcher.md`,
/// "Waiting for input completion").
#[rstest_log::rstest]
fn readers_over_a_live_pipeline_wait_for_inputs(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {"
        out = test_sink()
        ys = [y for y in source1()]
        out << [sum([y * x for y in ys]) for x in [1, 2]]
    "};
    let (value, planned) = dispatched_live(source, rows, two_batches());
    assert_eq!(keyed_ints(&value), vec![(0, 15), (1, 30)]);
    assert!(
        planned
            .iter()
            .any(|plan| plan.held && plan.name.starts_with("MapAggregate")),
        "the per-row sum holds its rows until their inputs complete: {planned:?}"
    );
    assert_eq!(
        planned
            .iter()
            .filter(|plan| plan.held && !plan.name.starts_with("SinkBreaker"))
            .count(),
        3,
        "the two memos and the sum hold their rows until their inputs complete: {planned:?}"
    );
}

/// The sums of `a_sum_over_rows_carrying_a_constant` over a live list. The sum's pipeline holds
/// each row until the constant is decided and reads it once at its outermost key, above the level
/// the constant applies at, where `MapResultToConst` panics on a pull at or beneath that level, so
/// the values check it (`src/interpreter/design-dispatcher.md`, "Waiting for input completion").
#[rstest_log::rstest]
#[case::zipped_with_a_constant(
    indoc! {"
        out = test_sink()
        ys = [y for y in source1()]
        k = 10
        out << [sum([y * x + k for y in ys]) for x in [1, 2]]
    "},
    vec![(0, 65), (1, 80)],
)]
#[case::a_constant_under_a_filter(
    indoc! {"
        out = test_sink()
        ys = [y for y in source1()]
        out << [sum([10 for y in ys if y > x]) for x in [1, 2]]
    "},
    vec![(0, 40), (1, 30)],
)]
fn a_sum_over_rows_carrying_a_constant_reading_a_live_list(
    #[case] source: &str,
    #[case] expected: Vec<(u64, i64)>,
    #[values(1, usize::MAX)] rows: usize,
) {
    assert!(
        kinds_beneath(&operator_graph(source, true), "MapAggregate")
            .is_some_and(|kinds| kinds.contains(&"MapResultToConst")),
        "{source}: the `MapAggregate` reads a `MapResultToConst` in its own chain"
    );
    let (value, planned) = dispatched_live(source, rows, two_batches());
    assert_eq!(keyed_ints(&value), expected);
    assert!(
        planned
            .iter()
            .any(|plan| plan.held && plan.name.starts_with("MapAggregate")),
        "the per-row sum holds its rows until their inputs complete: {planned:?}"
    );
}

/// The same sums with the source as the rows: the sum's input is keyed by the source's keys, which
/// reach it through the pushes of the live source's `Memo`.
#[rstest_log::rstest]
#[case::zipped_with_a_constant(
    indoc! {"
        out = test_sink()
        k = 10
        out << [sum([y * x + k for y in [1, 2, 3]]) for x in source1()]
    "},
    vec![(0, 36), (1, 42), (2, 48), (3, 54), (4, 60)],
)]
#[case::a_constant_under_a_filter(
    indoc! {"
        out = test_sink()
        out << [sum([10 for y in [1, 2, 3] if y > x]) for x in source1()]
    "},
    vec![(0, 20), (1, 10), (2, 0), (3, 0), (4, 0)],
)]
fn a_sum_over_live_rows_carrying_a_constant(
    #[case] source: &str,
    #[case] expected: Vec<(u64, i64)>,
    #[values(1, usize::MAX)] rows: usize,
) {
    assert!(
        kinds_beneath(&operator_graph(source, true), "MapAggregate")
            .is_some_and(|kinds| kinds.contains(&"MapResultToConst")),
        "{source}: the `MapAggregate` reads a `MapResultToConst` in its own chain"
    );
    let (value, planned) = dispatched_live(source, rows, two_batches());
    assert_eq!(keyed_ints(&value), expected);
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("Memo")),
        "the source's `Memo` is the live pipeline: {planned:?}"
    );
}

/// The same filter fed to a sink. The comprehension is the constant of the `()` row above it, so
/// a delivery's keys reach the sink's pipeline widened, named as the rows of its input. That
/// pipeline holds the rows until the sum is decided and takes each delivery's rows once, so the
/// sink holds each delivery's rows before the next.
#[rstest_log::rstest]
fn a_filter_over_a_live_source_reading_a_sum_into_a_sink(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {"
        out = test_sink()
        out << [x for x in source1() if sum([1, 2, 3]) > 5]
    "};
    let mut written_before_next_delivery = Vec::new();
    let (value, planned) = dispatched_live_observed(source, rows, three_batches(), |sink, _| {
        let partial = sink
            .written_so_far()
            .map(|written| keyed_ints(&single_value(&written)))
            .unwrap_or_default();
        written_before_next_delivery.push(partial);
    });
    let through = |last: u64| {
        (0..=last)
            .map(|key| (key, key as i64 + 1))
            .collect::<Vec<_>>()
    };
    assert_eq!(written_before_next_delivery, vec![through(1), through(3)]);
    assert_eq!(keyed_ints(&single_value(&value)), through(4));
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.held),
        "a pipeline over the source holds its rows until their inputs complete: {planned:?}"
    );
}

/// A sum whose rows read a sum over the same live source: the outer sum's pipeline takes the
/// source's arrivals and holds them until the inner sum is decided, at the last delivery.
#[rstest_log::rstest]
fn a_sum_over_a_live_source_reading_a_sum_over_it(#[values(1, usize::MAX)] rows: usize) {
    let (value, _) = dispatched_live(
        indoc! {"
            out = test_sink()
            out << sum([x for x in source1() if sum(source1()) > 2])
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(15));
}

/// A pipeline notified of a live source's arrivals takes the rows no arrival names: a range no live
/// source yields, as a static arm of a concatenation, with the first notification, and the rows a
/// pipeline it reads pushes as its own keys, as a let-bound arm or a field of a let-bound record,
/// from that pipeline's pushes.
#[rstest_log::rstest]
#[case::a_static_arm_reading_a_sum(
    "[x for x in source1()] ++ [y + sum([10, 20]) for y in [0]]",
    "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 30]"
)]
#[case::a_sum_of_a_static_arm_reading_a_sum(
    "sum([x for x in source1()] ++ [y + sum([10, 20]) for y in [0]])",
    "45"
)]
#[case::a_sum_of_an_arm_reading_a_sum(
    "sum([x + sum([10, 20]) for x in source1()] ++ [y for y in [100]])",
    "265"
)]
#[case::a_sum_of_a_static_arm("sum([x for x in source1()] ++ [y * 2 for y in [10, 20]])", "75")]
#[case::a_let_bound_arm(
    indoc! {"
        ys = [y * 10 for y in [1, 2]]
        [x for x in source1()] ++ ys
    "},
    "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 10, `1(u1): 20]"
)]
#[case::a_field_of_a_let_bound_record(
    indoc! {"
        r = (a=[y * 2 for y in [10, 20]], b=1)
        sum([x for x in source1()] ++ r.a) + r.b
    "},
    "76"
)]
fn a_pipeline_notified_of_arrivals_takes_rows_no_arrival_names(
    #[case] source: &str,
    #[case] expected: &str,
    #[values(1, usize::MAX)] rows: usize,
) {
    let live = dispatched_live_main(source, rows, two_batches());
    assert_eq!(rendered_in_key_order(&live.value), expected, "{source}");
}

/// `value` rendered, a collection's entries in the order of their rendered keys.
fn rendered_in_key_order(value: &Value) -> String {
    match value {
        Value::Function(_) => {
            let mut entries: Vec<(String, String)> = value
                .as_function()
                .iter()
                .map(|binding| (binding.input.to_string(), binding.output.to_string()))
                .collect();
            entries.sort();
            let entries: Vec<String> = entries
                .into_iter()
                .map(|(key, value)| format!("{key}: {value}"))
                .collect();
            format!("[{}]", entries.join(", "))
        }
        other => other.to_string(),
    }
}

/// A loop or a transaction over a live source whose body or seed reads a pipeline: the scope or
/// the store takes each delivery once the pipelines it reads have decided it. Where one of them is
/// final only once a live source yields everything, the scope or the store holds its
/// deliveries until then, or reads its input whole where it takes no delivery's keys. `plans`
/// says how each live scope or store in plan order takes its deliveries.
#[rstest_log::rstest]
#[case::a_loop_reading_a_sum(indoc! {"
    out = test_sink()
    ys = [1, 2]
    total := 0
    for x in source1():
        total += x + sum(ys)
    out << total
"}, Value::Int(30), &["held"])]
#[case::a_transaction_reading_a_sum(indoc! {"
    out = test_sink()
    ys = [1, 2]
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x - sum(ys)
    out << await_final(pool)
"}, Value::Int(70), &["held"])]
#[case::a_loop_seeded_from_a_sum(indoc! {"
    out = test_sink()
    last := sum([1, 2])
    for x in source1():
        last := x
    out << last
"}, Value::Int(5), &["held"])]
#[case::a_transaction_seeded_from_a_sum(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum([60, 40])
    for x in source1():
        with begin():
            pool := pool - x
    out << await_final(pool)
"}, Value::Int(85), &["held"])]
#[case::two_loops_seeded_from_a_sum(indoc! {"
    out = test_sink()
    total := sum([1, 2])
    for x in source1():
        total += x
    for y in source1():
        total += y * 10
    out << total
"}, Value::Int(168), &["held", "held"])]
#[case::a_loop_reading_a_sum_of_the_source(indoc! {"
    out = test_sink()
    total := 0
    for x in source1():
        total += x + sum(source1())
    out << total
"}, Value::Int(90), &["held"])]
#[case::a_loop_reading_a_sum_of_a_map_of_the_source(indoc! {"
    out = test_sink()
    ys = [y * 10 for y in source1()]
    total := 0
    for x in source1():
        total += x + sum(ys)
    out << total
"}, Value::Int(765), &["held"])]
#[case::a_transaction_reading_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - sum(source1())
    out << await_final(pool)
"}, Value::Int(25), &["held"])]
#[case::a_transaction_seeded_from_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum(source1())
    for x in source1():
        with begin():
            pool := pool - x
    out << await_final(pool)
"}, Value::Int(0), &["held"])]
#[case::a_loop_seeded_from_a_transaction(indoc! {"
    out = test_sink()
    rs = [10, 20]
    a: Cell(Int) := 100
    for r in rs:
        with begin():
            a := a - r
    last := await_final(a)
    for x in source1():
        last := last + x
    out << last
"}, Value::Int(85), &["held"])]
#[case::two_writers_seeded_from_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum(source1())
    for x in source1():
        with begin():
            pool := pool - x
    for y in source1():
        with begin():
            pool := pool - y
    out << await_final(pool)
"}, Value::Int(-15), &["held", "held"])]
#[case::a_transaction_over_a_concatenation_seeded_from_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum(source1())
    for r in [x for x in source1()] ++ [5]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, Value::Int(-5), &["held"])]
#[case::two_writers_one_reading_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - sum(source1())
    for y in source1():
        with begin():
            pool := pool - y
    out << await_final(pool)
"}, Value::Int(10), &["held", "held"])]
#[case::a_writer_over_a_list_seeded_from_a_sum_of_the_source(indoc! {"
    out = test_sink()
    pool: Cell(Int) := sum(source1())
    for r in [1, 2]:
        with begin():
            pool := pool - r
    out << await_final(pool)
"}, Value::Int(12), &[])]
fn a_store_over_a_live_source_reading_a_pipeline(
    #[case] source: &str,
    #[case] expected: Value,
    #[case] plans: &[&str],
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, planned) = dispatched_live(source, rows, two_batches());
    assert_eq!(value, expected, "{source}");
    let following: Vec<_> = planned
        .iter()
        .filter(|plan| {
            plan.external_inputs > 0
                && (plan.name.starts_with("TransactDriver")
                    || plan.name.starts_with("InductionDriver"))
        })
        .collect();
    assert_eq!(
        following
            .iter()
            .map(|plan| match plan.held {
                true => "held",
                false => "neither",
            })
            .collect::<Vec<_>>(),
        plans,
        "how each live store or scope takes its deliveries: {planned:?}"
    );
}

/// A loop over a live source read through another pipeline, whose seed another pipeline computes,
/// takes its positions by pull: the entry in front of its drive's source queues nothing, and the
/// scope is not offered its positions by its reads. A request that ends before the source
/// delivers a position leaves its undecided positions waiting, and the delivery wakes the scope,
/// which runs it (`InductionStoreProducer::keep_undecided`). With an empty first delivery the
/// run's first request ends with nothing delivered; in both deliveries the last rows and the
/// source's end arrive in one poll.
#[rstest_log::rstest]
#[case::seeded_from_a_sum(indoc! {"
    out = test_sink()
    xs = [x for x in source1()]
    total := sum([1, 2]) - 3
    for y in xs:
        total := total + y
    out << total
"})]
#[case::a_record(indoc! {"
    out = test_sink()
    xs = [x for x in source1()]
    n := (tag=\"x\", count=0)
    for r in xs:
        n := (tag=n.tag, count=n.count + r)
    out << n.count
"})]
fn a_loop_over_a_pulled_live_source_runs_what_arrives_after_its_first_request(
    #[case] source: &str,
    #[values(true, false)] empty_first: bool,
    #[values(1, usize::MAX)] rows: usize,
) {
    let mut batches = two_batches();
    if empty_first {
        batches.insert(0, (Vec::new(), crate::interpreter::Predicate::False));
    }
    let (value, _) = dispatched_live(source, rows, batches);
    assert_eq!(value, Value::Int(15), "{source}");
}

/// A writer whose decision reads a sum over the live source it iterates decides no item before the
/// source closes. Its attempts change nothing, so its request ends with the items waiting for
/// inputs (`CommitProducer::finish_request`), and the push of the source's last delivery offers
/// them again, which decides them: 100 less the sum, once per item.
#[rstest_log::rstest]
fn a_writer_reading_a_sum_of_its_live_source_waits_for_the_source(
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(
        indoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            for x in source1():
                with begin():
                    pool := pool - sum(source1())
            out << await_final(pool)
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(100 - 5 * 15));
}

/// A writer parks on an unfinished sum. Closing its only source must publish its final value
/// at the next drained boundary, while a disconnected source is still open and idle.
#[rstest_log::rstest]
fn a_parked_writer_finishes_while_an_unrelated_live_source_stays_open(
    #[values(1, usize::MAX)] rows: usize,
) {
    use crate::interpreter::{Predicate, SinkReadError};
    let mut ctx = GlobalContext::default();
    let feeds = live_int_sources(&mut ctx, &["source1", "source2"]);
    let settled = ctx.register_test_sink("settled");
    let _other = ctx.register_test_sink("other");
    let source = indoc! {"
        settled = test_sink()
        other = test_sink()
        pool: Cell(Int) := 100
        for x in source1():
            with begin():
                pool := pool - sum(source1())
        settled << await_final(pool)
        other << sum(source2())
    "};
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .expect("two independent sinks compile");
    let _operators = ctx.take_operator_map();
    deliver_one(&feeds[0], 0, 7);
    let mut boundaries = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        match boundaries {
            0 => {
                assert_eq!(settled.written_so_far(), Err(SinkReadError::NothingWritten));
            }
            1 => assert_eq!(
                single_value(
                    &settled
                        .value()
                        .expect("writer finished before source2 closed")
                ),
                Value::Int(93)
            ),
            _ => panic!("both sources have closed"),
        }
        feeds[boundaries]
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
        boundaries += 1;
    })
    .unwrap();
    assert_eq!(boundaries, 2);
}

/// Closing the first writer without another commit completes its scalar and reply stream
/// while the other writer can still commit to the same store.
#[test]
fn closing_a_key_without_a_new_commit_notifies_its_readers() {
    use crate::interpreter::{Predicate, SinkReadError};
    let mut ctx = GlobalContext::default();
    let feeds = live_int_sources(&mut ctx, &["source1", "source2"]);
    let a = ctx.register_test_sink("final_a");
    let b = ctx.register_test_sink("final_b");
    let replies = ctx.register_test_sink("reply_sum");
    let code = indoc! {"
        final_a = test_sink()
        final_b = test_sink()
        reply_sum = test_sink()
        replies: Feed(_)
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in source1():
            with begin():
                a += x
                b += x
                replies << x
        for x in source2():
            with begin():
                b += x
        final_a << await_final(a)
        final_b << await_final(b)
        reply_sum << sum(replies)
    "};
    let mut program =
        compile_program(&mut ctx, &LoadedProgram::test(code), Box::new(|| {})).unwrap();
    deliver_one(&feeds[0], 0, 3);
    deliver_one(&feeds[1], 0, 100);
    let close = |i: usize| {
        feeds[i]
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::True)
    };
    let mut boundary = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, 1, &mut || {
        assert_eq!(b.written_so_far(), Err(SinkReadError::NothingWritten));
        match boundary {
            0 => {
                assert_eq!(a.written_so_far(), Err(SinkReadError::NothingWritten));
                assert_eq!(replies.written_so_far(), Err(SinkReadError::NothingWritten));
                close(0);
            }
            1 | 2 => {
                assert_eq!(single_value(&a.value().unwrap()), Value::Int(3));
                assert_eq!(single_value(&replies.value().unwrap()), Value::Int(3));
                if boundary == 1 {
                    deliver_one(&feeds[1], 1, 5);
                } else {
                    close(1);
                }
            }
            _ => panic!("both writers have closed"),
        }
        boundary += 1;
    })
    .unwrap();
    assert_eq!(boundary, 3);
    assert_eq!(single_value(&b.value().unwrap()), Value::Int(108));
}

/// A writer's attempt that waits for its input keeps the snapshot it read while another writer
/// commits past it. The waiting writer's store-slot release stops below that snapshot
/// (`TransactWriterProducer::consume_impl`), so its proposal still reads the store there, which a
/// debug build checks (`CommitEngine::attempt`). The driver retries the item at the newer frontier,
/// whether its old proposal reached the store or its body was still waiting: 100 less the sum for
/// each item of the first writer, and less each item of the second.
#[rstest_log::rstest]
fn a_waiting_attempt_reads_the_store_at_its_snapshot(#[values(1, usize::MAX)] rows: usize) {
    use crate::interpreter::commit_operator::RETRIES;
    RETRIES.with(|retries| retries.set(0));
    // The finite writer can park before the first live item. Later deliveries advance the
    // competing writer while the sum still needs EOF.
    let (value, _) = dispatched_live(
        indoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            for x in [1, 2, 3, 4, 5]:
                with begin():
                    pool := pool - sum(source1())
            for y in source1():
                with begin():
                    pool := pool - y
            out << await_final(pool)
        "},
        rows,
        an_empty_delivery_then_three(),
    );
    assert_eq!(value, Value::Int(100 - 5 * 15 - 15));
    assert!(
        RETRIES.with(std::cell::Cell::get) >= 1,
        "no waiting attempt fell behind the frontier"
    );
}

/// A stale decision's retry that reads a dependency its first attempt did not read waits for that
/// dependency, and commits once when it closes. Both writers read `pool` at 100 and decide without
/// the sum. One commits 99, and the other's decision goes stale. Its retry reads 99, takes the
/// branch over `sum(source1())`, and decides nothing while `source1` is open. The rejected
/// proposal is released, but its source item remains pending. The close decides the retry:
/// 99 less 7 and 5, once.
///
/// With `paused`, each drained boundary ends the run and a new run starts over the same program.
/// The new run discards the wait, and the stale item, still unreleased, is offered again.
///
/// The run has one worker, which runs both writers' first attempts against 100 before the first
/// drained boundary. With `CAMBRA_LOCAL_DOP` above 1, the `paused` variant reaches that boundary
/// with no decision stale.
#[rstest_log::rstest]
fn a_stale_retry_waits_for_a_dependency_its_first_attempt_did_not_read(
    #[values(1, usize::MAX)] rows: usize,
    #[values(false, true)] paused: bool,
) {
    use crate::interpreter::commit_operator::RETRIES;
    use crate::interpreter::dispatcher::{Ended, Targets};
    use crate::interpreter::{Predicate, SinkReadError};
    let mut ctx = GlobalContext::default();
    let feeds = live_int_sources(&mut ctx, &["source1", "gate"]);
    let settled = ctx.register_test_sink("settled");
    let source = indoc! {"
        settled = test_sink()
        pool: Cell(Int) := 100
        for x in [1]:
            with begin():
                if pool == 100:
                    pool := pool - x - sum(gate())
                else:
                    pool := pool - sum(source1())
        for y in [1]:
            with begin():
                if pool == 100:
                    pool := pool - y - sum(gate())
                else:
                    pool := pool - sum(source1())
        settled << await_final(pool)
    "};
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .expect("two conditional writers compile");
    let _operators = ctx.take_operator_map();
    RETRIES.with(|retries| retries.set(0));
    let mut boundaries = 0;
    let mut boundary = || {
        assert_eq!(settled.written_so_far(), Err(SinkReadError::NothingWritten));
        match boundaries {
            0 => feeds[1]
                .write()
                .unwrap()
                .set_yield_predicate(Predicate::True),
            1 => {
                assert!(
                    RETRIES.with(std::cell::Cell::get) >= 1,
                    "a decision went stale before the sum's source delivered anything"
                );
                deliver_one(&feeds[0], 0, 7);
            }
            2 => {
                let mut feed = feeds[0].write().unwrap_or_else(PoisonError::into_inner);
                feed.add_data(&[(Value::UInt(1), Value::Int(5))]);
                feed.set_yield_predicate(Predicate::True);
            }
            _ => panic!("the sum's source has closed"),
        }
        boundaries += 1;
    };
    match paused {
        false => {
            crate::interpreter::dispatcher::run_program_polling_with_workers(
                &mut program,
                rows,
                1,
                &mut boundary,
            )
            .unwrap();
        }
        true => {
            let mut targets = Targets::default();
            targets.add_sinks(&program);
            while let Ended::Paused(_) = targets
                .run_with_workers(rows, 1, &mut PauseAtOnce)
                .unwrap_or_else(|refused| panic!("{refused}"))
            {
                boundary();
            }
        }
    }
    assert_eq!(boundaries, 3);
    assert_eq!(
        single_value(&settled.value().unwrap()),
        Value::Int(99 - 7 - 5)
    );
}

/// A transaction store's pipeline is notified of a delivery's keys as the items of its writer's
/// source, read off the extents of its input and its live ranges. A writer over a concatenation of
/// the live source and a list has positions tagged by the arm they come from, so each delivery's
/// keys arrive under the live arm's tag, and the list arm's item with the first notification: 100
/// less the five items and 5.
#[rstest_log::rstest]
fn a_writer_over_a_concatenation_with_a_live_source(
    #[values(two_batches(), an_empty_delivery_then_three())] batches: Vec<Batch>,
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, planned) = dispatched_live(
        indoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            for r in [x for x in source1()] ++ [5]:
                with begin():
                    pool := pool - r
            out << await_final(pool)
        "},
        rows,
        batches,
    );
    assert_eq!(value, Value::Int(100 - 15 - 5));
    assert!(
        planned
            .iter()
            .any(|plan| plan.external_inputs > 0 && plan.name.starts_with("TransactDriver")),
        "the store's pipeline takes the live source's deliveries: {planned:?}"
    );
}

/// A writer over a concatenation whose arms `store_items` has no exact spelling of, or whose arm
/// over the live source another pipeline computes, commits every item once: 100 less every item
/// of the concatenation.
#[rstest_log::rstest]
#[case::a_union_nested_under_a_tag("ys = [1]", "([x for x in source1()] ++ ys) ++ [2]", 100 - 15 - 1 - 2)]
#[case::an_arm_computed_inline("ys = [1]", "[x for x in source1()] ++ [y * 10 for y in source1()]", 100 - 15 - 150)]
#[case::an_arm_a_let_bound_pipeline_computes(
    "ys = [y * 10 for y in source1()]",
    "[x for x in source1()] ++ ys",
    100 - 15 - 150
)]
fn a_writer_over_another_concatenation_with_a_live_source(
    #[case] binding: &str,
    #[case] concatenation: &str,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(
        &formatdoc! {"
            out = test_sink()
            pool: Cell(Int) := 100
            {binding}
            for r in {concatenation}:
                with begin():
                    pool := pool - r
            out << await_final(pool)
        "},
        rows,
        two_batches(),
    );
    assert_eq!(value, Value::Int(expected), "{concatenation}");
}

/// A transaction writer over a concatenation of a live source and a list commits each item as it
/// is available, whichever arm comes first: the list's item before the source delivers anything,
/// then each delivery's items before the next. Two live arms reply to each delivery under both
/// tags. The replies are keyed by the concatenation's tagged positions; that each item commits
/// once is the pool's value in `a_writer_over_a_concatenation_with_a_live_source`.
#[rstest_log::rstest]
#[case::the_source_first(
    "[x for x in source1()] ++ [5]",
    &[
        "[`1(u0): 5]",
        "[`0(u0): 1, `0(u1): 2, `1(u0): 5]",
        "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `1(u0): 5]",
        "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 5]",
    ],
)]
#[case::two_live_arms(
    "[x for x in source1()] ++ [x * 10 for x in source1()]",
    &[
        "",
        "[`0(u0): 1, `0(u1): 2, `1(u0): 10, `1(u1): 20]",
        "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `1(u0): 10, `1(u1): 20, \
          `1(u2): 30, `1(u3): 40]",
        "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 10, \
          `1(u1): 20, `1(u2): 30, `1(u3): 40, `1(u4): 50]",
    ],
)]
#[case::the_list_first(
    "[5] ++ [x for x in source1()]",
    &[
        "[`0(u0): 5]",
        "[`0(u0): 5, `1(u0): 1, `1(u1): 2]",
        "[`0(u0): 5, `1(u0): 1, `1(u1): 2, `1(u2): 3, `1(u3): 4]",
        "[`0(u0): 5, `1(u0): 1, `1(u1): 2, `1(u2): 3, `1(u3): 4, `1(u4): 5]",
    ],
)]
fn a_writer_over_a_concatenation_replies_each_available_item_before_the_source_closes(
    #[case] items: &str,
    #[case] expected: &[&str],
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = formatdoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in {items}:
            with begin():
                pool := pool - r
                out << r
    "};
    let mut written = Vec::new();
    let (value, _) =
        dispatched_live_observed(&source, rows, an_empty_delivery_then_three(), |sink, _| {
            assert!(
                sink.value().is_err(),
                "the replies stay open until the source ends"
            );
            written.push(
                sink.written_so_far()
                    .map(|partial| canonical(&partial))
                    .unwrap_or_default(),
            );
        });
    written.push(canonical(&value));
    assert_eq!(written, expected, "{items}");
}

/// A pipeline notified of a live source's arrivals reads the rows of another pipeline as keys of
/// its own, which no arrival names, from that pipeline's pushes: a let-bound map over the live
/// source pushes the keys each delivery adds, and each push queues the rows it names.
#[rstest_log::rstest]
#[case::in_a_sum(indoc! {"
    out = test_sink()
    ys = [y * 10 for y in source1()]
    out << sum([x for x in source1()] ++ ys)
"}, "165")]
#[case::a_sum_beside_a_constant(indoc! {"
    out = test_sink()
    s = sum(source1())
    out << sum([x + s for x in source1()] ++ [7])
"}, "97")]
#[case::at_main(indoc! {"
    ys = [y * 10 for y in source1()]
    [x for x in source1()] ++ ys
"}, "[`0(u0): 1, `0(u1): 2, `0(u2): 3, `0(u3): 4, `0(u4): 5, `1(u0): 10, `1(u1): 20, `1(u2): 30, `1(u3): 40, `1(u4): 50]")]
fn an_arm_of_a_live_concatenation_reading_a_live_map(
    #[case] source: &str,
    #[case] expected: &str,
    #[values(1, usize::MAX)] rows: usize,
) {
    let value = match source.starts_with("out") {
        true => dispatched_live(source, rows, two_batches()).0,
        false => dispatched_live_main(source, rows, two_batches()).value,
    };
    assert_eq!(rendered_in_key_order(&value), expected, "{source}");
}

/// A loop or a transaction over a live source whose body reads a sum of a second live source,
/// which yields everything only after the first does: the scope or the store is notified of its
/// whole input once the second also yields everything, when the sum is final.
#[rstest_log::rstest]
#[case::a_loop(indoc! {"
    out = test_sink()
    total := 0
    for x in source1():
        total += x + sum(source2())
    out << total
"}, 6 + 3 * 10)]
#[case::a_transaction(indoc! {"
    out = test_sink()
    pool: Cell(Int) := 100
    for x in source1():
        with begin():
            pool := pool - x - sum(source2())
    out << await_final(pool)
"}, 100 - 6 - 3 * 10)]
fn a_store_over_a_live_source_reading_a_sum_of_another(
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, usize::MAX)] rows: usize,
) {
    let mut ctx = GlobalContext::default();
    let feed = |name: &str| {
        TestDataSource::new(
            name,
            crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
        )
    };
    let (first, second) = (feed("source1"), feed("source2"));
    ctx.register_source(first.clone());
    ctx.register_source(second.clone());
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    first
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..3));
    first
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(crate::interpreter::Predicate::True);
    second
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..2));
    second
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(crate::interpreter::Predicate::at_or_below(Value::UInt(1)));
    let mut rest = Some(entries(2..4));
    let planned =
        crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
            let entries = rest
                .take()
                .expect("the run waits only for the second batch");
            second
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .add_data(&entries);
            second
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(crate::interpreter::Predicate::True);
        })
        .unwrap_or_else(|refused| panic!("{refused}"))
        .planned;
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let [binding] = written.as_function().as_slice() else {
        panic!("{source} writes one value: {written:?}")
    };
    assert_eq!(binding.output, Value::Int(expected), "{planned:?}");
}

/// A sum or a loop over a live source at the `main` output: the run notifies the aggregate's or
/// the loop's pipeline of each delivery, beneath the output's pipeline, and the output is sent
/// the scalar once the source yields everything.
#[rstest_log::rstest]
#[case::a_sum("sum(source1())", "Aggregate")]
#[case::a_loop(
    indoc! {"
        total := 0
        for x in source1():
            total += x
        total
    "},
    "InductionDriver"
)]
fn a_sum_over_a_live_source_at_main(
    #[case] source: &str,
    #[case] live: &str,
    #[values(1, usize::MAX)] rows: usize,
) {
    let LiveMain { value, planned, .. } = dispatched_live_main(source, rows, two_batches());
    assert_eq!(value, Value::Int(15));
    assert!(
        planned
            .iter()
            .all(|plan| (plan.external_inputs > 0) == plan.name.starts_with(live)),
        "the live source pipeline is the {live}'s alone: {planned:?}"
    );
}

/// A transaction over a live source seeded from a sum of a second live source, which yields
/// everything while the first is still delivering: the store holds the deliveries that arrive
/// before the seed is final, takes them once the second source yields everything, and takes each
/// later delivery as it arrives, before the first source yields everything.
#[rstest_log::rstest]
fn a_transaction_takes_each_delivery_once_its_seed_is_final(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {"
        out = test_sink()
        pool: Cell(Int) := sum(source2())
        for x in source1():
            with begin():
                pool := pool + x
        out << await_final(pool)
    "};
    let mut ctx = GlobalContext::default();
    let feed = |name: &str| {
        TestDataSource::new(
            name,
            crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
        )
    };
    let (items, seed) = (feed("source1"), feed("source2"));
    ctx.register_source(items.clone());
    ctx.register_source(seed.clone());
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    let up_to = |key: u64| crate::interpreter::Predicate::at_or_below(Value::UInt(key));
    items
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..2));
    items
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(up_to(1));
    seed.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..2));
    seed.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(up_to(1));
    let mut idle = 0;
    let mut released = Vec::new();
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        idle += 1;
        released.push(
            items
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
        );
        match idle {
            1 => {
                seed.write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .add_data(&entries(2..4));
                seed.write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(crate::interpreter::Predicate::True);
            }
            2 => {
                items
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .add_data(&entries(2..4));
                items
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(up_to(3));
            }
            3 => items
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(crate::interpreter::Predicate::True),
            _ => panic!("{source}: the run waits only for its three batches"),
        }
    })
    .unwrap_or_else(|refused| panic!("{refused}"));
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let [binding] = written.as_function().as_slice() else {
        panic!("{source} writes one value: {written:?}")
    };
    assert_eq!(binding.output, Value::Int(10 + 10));
    assert_eq!(
        released,
        [crate::interpreter::Predicate::False, up_to(1), up_to(3)],
        "the store releases nothing while its seed is open, the held deliveries once it is \
         final, and each later delivery as it arrives"
    );
}

/// A loop over a live source seeded from the final value of a transaction store over a let-bound
/// list: the store reads the list's pipeline whole, nothing live is beneath it, so it reads its
/// input at the start, and the loop takes each delivery as it arrives, before its source yields
/// everything.
#[rstest_log::rstest]
fn a_loop_seeded_from_a_static_store_takes_each_delivery(#[values(1, usize::MAX)] rows: usize) {
    let source = indoc! {"
        out = test_sink()
        rs = [10, 20]
        a: Cell(Int) := 100
        for r in rs:
            with begin():
                a := a - r
        last := await_final(a)
        for x in source1():
            last := last + x
        out << last
    "};
    let mut ctx = GlobalContext::default();
    let items = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
        crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
    );
    ctx.register_source(items.clone());
    let sink = ctx.register_test_sink("out");
    let loaded = LoadedProgram::test(source);
    let mut program = compile_program(&mut ctx, &loaded, Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    let up_to = |key: u64| crate::interpreter::Predicate::at_or_below(Value::UInt(key));
    items
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..2));
    items
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(up_to(1));
    let mut idle = 0;
    let mut released = Vec::new();
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        idle += 1;
        released.push(
            items
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
        );
        match idle {
            1 => {
                items
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .add_data(&entries(2..4));
                items
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .set_yield_predicate(up_to(3));
            }
            2 => items
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .set_yield_predicate(crate::interpreter::Predicate::True),
            _ => panic!("{source}: the run waits only for its two batches"),
        }
    })
    .unwrap_or_else(|refused| panic!("{refused}"));
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let [binding] = written.as_function().as_slice() else {
        panic!("{source} writes one value: {written:?}")
    };
    assert_eq!(binding.output, Value::Int(70 + 1 + 2 + 3 + 4));
    assert_eq!(
        released,
        [up_to(1), up_to(3)],
        "the loop takes each delivery before its source yields everything"
    );
}

/// A comprehension over a live source whose rows read a value another pipeline decides: a
/// transaction store's final value, a sum, a loop's final value. Each delivery's rows wait until
/// that pipeline has decided it, whether its push reaches the comprehension or the comprehension
/// reads it by pull.
#[rstest_log::rstest]
#[case::a_store_s_final_value(indoc! {"
    out = test_sink()
    rs = [10, 20]
    a: Cell(Int) := 100
    for r in rs:
        with begin():
            a := a - r
    out << [x + await_final(a) for x in source1()]
"}, &[(0, 71), (1, 72), (2, 73), (3, 74), (4, 75)])]
#[case::a_sum_in_a_filter(indoc! {"
    out = test_sink()
    ys = [1, 2]
    out << [x for x in source1() if x > sum(ys)]
"}, &[(3, 4), (4, 5)])]
#[case::a_loop_s_final_value(indoc! {"
    out = test_sink()
    t := 0
    for y in [1, 2]:
        t += y
    out << [x + t for x in source1()]
"}, &[(0, 4), (1, 5), (2, 6), (3, 7), (4, 8)])]
fn a_live_comprehension_reading_a_decided_value(
    #[case] source: &str,
    #[case] expected: &[(u64, i64)],
    #[values(1, usize::MAX)] rows: usize,
) {
    let (value, _) = dispatched_live(source, rows, two_batches());
    assert_eq!(keyed_ints(&value), expected, "{source}");
}

/// A sum whose rows read a live list and a sum over a second live source that becomes decided
/// between the list's two deliveries. Each row the list brings waits for inputs until the sum is
/// decided; the sum's decided push brings no row the list's already brought, so the outer sum reads
/// each once.
#[rstest_log::rstest]
#[case::a_sum_in_the_row(indoc! {"
    out = test_sink()
    xs = [x for x in source1()]
    out << sum([x * sum(source2()) for x in xs])
"})]
#[case::a_let_bound_sum(indoc! {"
    out = test_sink()
    xs = [x for x in source1()]
    n = sum(source2())
    out << sum([x * n for x in xs])
"})]
fn a_reader_of_two_pipelines_decided_apart(
    #[case] source: &str,
    #[values(1, usize::MAX)] rows: usize,
) {
    let mut ctx = GlobalContext::default();
    let feed = |name: &str| {
        TestDataSource::new(
            name,
            crate::ccl::Type::Base(crate::interpreter::BaseType::Int),
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::Int),
        )
    };
    let (list, summed) = (feed("source1"), feed("source2"));
    ctx.register_source(list.clone());
    ctx.register_source(summed.clone());
    let sink = ctx.register_test_sink("out");
    let mut program = compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {}))
        .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
    let _operators = ctx.take_operator_map();
    let entries = |keys: std::ops::Range<u64>| {
        keys.map(|key| (Value::UInt(key), Value::Int(key as i64 + 1)))
            .collect::<Vec<_>>()
    };
    let up_to = |key: u64| crate::interpreter::Predicate::at_or_below(Value::UInt(key));
    list.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..2));
    list.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(up_to(1));
    summed
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&entries(0..1));
    summed
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(up_to(0));
    let mut idle = 0;
    crate::interpreter::dispatcher::run_program_polling(&mut program, rows, &mut || {
        idle += 1;
        let (fed, keys) = match idle {
            1 => (&summed, 1..4),
            2 => (&list, 2..5),
            _ => panic!("{source}: the run waits only for its two batches"),
        };
        fed.write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(&entries(keys));
        fed.write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(crate::interpreter::Predicate::True);
    })
    .unwrap_or_else(|refused| panic!("{source}: {refused}"));
    let written = sink
        .value()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    // sum(x) over 1..=5 is 15 and sum(source2()) over 1..=4 is 10.
    let [binding] = written.as_function().as_slice() else {
        panic!("{source} writes one value: {written:?}")
    };
    assert_eq!(binding.output, Value::Int(150), "{source}");
}

/// A feed out of a loop over a let-bound filter of a live source: a delivery decides a position at
/// which the loop writes nothing, the key the filter drops, and the read of the feed states it
/// decided and absent, so the pipeline that consumed the store's push of it releases it.
#[rstest_log::rstest]
fn a_feed_out_of_a_loop_over_a_let_bound_filter_of_a_live_source(
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = indoc! {"
        out = test_sink()
        ys = [x for x in source1() if x != 2]
        n := 0
        for y in ys:
            n := n + y
            out << n
    "};
    let (written, _) = dispatched_live_written(source, rows, one_key_batches(4));
    assert_eq!(keyed_ints(&written), [(0, 1), (2, 4), (3, 8)]);
}

#[rstest::rstest]
#[case::materialized_map(indoc! {r#"
    out = test_sink()
    mm = map([("a", [1, 2]), ("b", [3, 4])])
    out << sum([sum([v for v in vs]) for vs in mm])
"#}, 10)]
#[case::jagged_map(indoc! {r#"
    out = test_sink()
    m = map([("a", box([1])), ("b", box([2, 3]))])
    out << sum([max(r) for r in m])
"#}, 4)]
#[case::filtered_group(indoc! {r#"
    out = test_sink()
    out << sum([sum([sum(s.xs) for s in g if s.q > 1]) for g in groupby([(k=a > 1, q=a, xs=[a * j for j in [1, 2]]) for a in [1, 2, 3]], \x -> x.k)])
"#}, 15)]
#[case::nominal_group_key(indoc! {r#"
    type Money = Int
    instance Equatable(Money, Money)
    instance Orderable(Money, Money)

    g = groupby([1, 2, 3, 4], \x -> Money::new(x + (x if x > 1 else 0)))
    out = test_sink()
    out << sum([max(grp) for grp in g])
"#}, 10)]
fn small_morsels_preserve_nested_collection_values(
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, 2, usize::MAX)] rows: usize,
) {
    assert_eq!(dispatched(source, rows).0, Value::Int(expected));
}

#[rstest::rstest]
#[case::accumulator(indoc! {r#"
    out = test_sink()
    store: Cell(Int) := 0
    cnt: Mut(Int) := 0
    for r in [10, 20, 30]:
        cnt := cnt + 1
        with begin():
            store := store + cnt
    out << await_final(store)
"#}, Value::Int(6))]
#[case::carried_read(indoc! {r#"
    out = test_sink()
    cnt := 0
    a: Cell(Int) := 0
    for x in [1, 2, 3, 4]:
        if x > 2:
            cnt := cnt + 1
        with begin():
            a := a + cnt
    out << await_final(a)
"#}, Value::Int(3))]
#[case::second_store(indoc! {r#"
    out = test_sink()
    cnt := 0
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    for x in [1, 2]:
        cnt := cnt + 1
        with begin():
            a := a + cnt
    for y in [10, 20]:
        with begin():
            b := b + y
    out << (await_final(a), await_final(b))
"#}, Value::Record(std::collections::HashMap::from([
    ("_0".into(), Value::Int(3)), ("_1".into(), Value::Int(30))
])))]
#[case::ordered_replies(indoc! {r#"
    out = test_sink()
    resps: Feed(_)
    store: Cell(Int) := 0
    cnt: Mut(Int) := 0
    for r in [10, 20, 30]:
        cnt := cnt + 1
        with begin():
            store := store + r
            resps << cnt
    out << resps
"#}, Value::Function(vec![
    crate::interpreter::FuncBinding { input: Value::UInt(0), output: Value::Int(1) },
    crate::interpreter::FuncBinding { input: Value::UInt(1), output: Value::Int(2) },
    crate::interpreter::FuncBinding { input: Value::UInt(2), output: Value::Int(3) },
]))]
#[case::gated_replies(indoc! {r#"
    out = test_sink()
    resps: Feed(_)
    pool: Cell(Int) := 100
    cnt: Mut(Int) := 0
    for r in [70, 50, 20]:
        cnt := cnt + 1
        with begin():
            if pool >= r:
                pool := pool - r
                resps << cnt
    out << resps
"#}, Value::Function(vec![
    crate::interpreter::FuncBinding { input: Value::UInt(0), output: Value::Int(1) },
    crate::interpreter::FuncBinding { input: Value::UInt(2), output: Value::Int(3) },
]))]
fn small_morsels_refresh_transaction_sources(
    #[case] source: &str,
    #[case] expected: Value,
    #[values(1, 2, usize::MAX)] rows: usize,
) {
    assert_eq!(dispatched(source, rows).0, expected);
}

/// A selector of a plain field states each row it holds complete, though the record's other field
/// still grows: over a list of two rows, the sink holds the final value from the first delivery.
/// Over rows of an outer live source the selected collection stays open until that source's rows
/// are complete, since the selector states only the rows it holds.
#[rstest_log::rstest]
#[case::rows_of_a_list(
    "xs = [(x, [y * x for y in source1()]) for x in [1, 2]]",
    "[u0: 1, u1: 2]",
    true
)]
#[case::rows_of_a_live_source(
    "xs = [(x, [y * x for y in [1, 2]]) for x in source1()]",
    "[u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]",
    false
)]
fn a_plain_field_of_rows_whose_other_field_grows_is_complete_once_held(
    #[case] rows_of: &str,
    #[case] expected: &str,
    #[case] complete_at_the_first_delivery: bool,
    #[values(1, usize::MAX)] rows: usize,
) {
    let source = formatdoc! {"
        out = test_sink()
        {rows_of}
        out << [p.0 for p in xs]
    "};
    let mut complete_at_idle = Vec::new();
    let (value, _) = dispatched_live_observed(&source, rows, three_batches(), |sink, _| {
        complete_at_idle.push(sink.value().is_ok());
    });
    assert_eq!(canonical(&single_value(&value)), expected, "{rows_of}");
    // The run is idle twice with the source open: after each of the first two of
    // `three_batches`' three deliveries.
    assert_eq!(
        complete_at_idle,
        vec![complete_at_the_first_delivery; 2],
        "{rows_of}: whether the sink holds its final value before the source ends"
    );
}

/// `value` with every collection's rows sorted, so two values compare equal whatever order their
/// rows arrived in.
fn canonical(value: &Value) -> String {
    match value {
        Value::Function(bindings) => {
            let mut rows: Vec<String> = bindings
                .iter()
                .map(|binding| {
                    format!(
                        "{}: {}",
                        canonical(&binding.input),
                        canonical(&binding.output)
                    )
                })
                .collect();
            rows.sort();
            format!("[{}]", rows.join(", "))
        }
        Value::Record(fields) => {
            let mut fields: Vec<String> = fields
                .iter()
                .map(|(name, value)| format!("{name}: {}", canonical(value)))
                .collect();
            fields.sort();
            format!("({})", fields.join(", "))
        }
        other => other.to_string(),
    }
}

/// A registered sink reading a live source through a widened pipeline holds each delivery's rows
/// before the next delivery, once each, at every morsel size and with one worker or four, where the
/// pool admits no pipeline that is queued reads again: through an equality join, a collection per
/// row, a record component, and a collection inside a tuple row. The value at each idle is the
/// source's keys 0 and 1, then keys 0 to 3, and the final value all five.
#[rstest_log::rstest]
#[case::equality_join(
    "out << [x for x in source1() for y in [2, 4] if x == y]",
    &[
        "[(_0: u1, _1: u0): 2]",
        "[(_0: u1, _1: u0): 2, (_0: u3, _1: u1): 4]",
        "[(_0: u1, _1: u0): 2, (_0: u3, _1: u1): 4]",
    ],
)]
#[case::collection_per_row(
    "out << [[y * x for y in source1()] for x in [1, 2]]",
    &[
        "[u0: [u0: 1, u1: 2], u1: [u0: 2, u1: 4]]",
        "[u0: [u0: 1, u1: 2, u2: 3, u3: 4], u1: [u0: 2, u1: 4, u2: 6, u3: 8]]",
        "[u0: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5], \
          u1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10]]",
    ],
)]
#[case::record_component(
    indoc! {"
        r = (n=1, xs=source1())
        out << r.xs
    "},
    &[
        "[u0: 1, u1: 2]",
        "[u0: 1, u1: 2, u2: 3, u3: 4]",
        "[u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]",
    ],
)]
fn a_sink_over_a_widened_live_read_holds_each_delivery_before_the_next(
    #[case] body: &str,
    #[case] expected: &[&str],
    #[values(1, usize::MAX)] rows: usize,
    #[values(1, 4)] workers: usize,
) {
    let source = formatdoc! {"
        out = test_sink()
        {body}
    "};
    let mut written = Vec::new();
    let (value, _) =
        dispatched_live_observed_on(&source, rows, workers, three_batches(), |sink, _| {
            assert_eq!(
                sink.value(),
                Err(crate::interpreter::SinkReadError::Incomplete),
                "the feed stays open until the source ends"
            );
            let partial = sink.written_so_far().unwrap_or_else(|error| {
                panic!("{body}: the delivery's rows reach the sink: {error}")
            });
            written.push(canonical(&single_value(&partial)));
        });
    written.push(canonical(&single_value(&value)));
    assert_eq!(written, expected, "{body}");
}

/// A live source read beneath the outermost keys, as a nest's inner range is, answers at morsels of
/// `rows` keys as at one whole push, with one worker or four. Both the concurrent
/// breaker and the ordered store take an arrival whole when its cuts reach the same
/// outer rows (`lands_as_morsels`).
#[rstest_log::rstest]
#[case::a_concurrent_breaker(
    "out << [sum([y * x for y in source1()]) for x in [1, 2]]",
    "[u0: 15, u1: 30]"
)]
#[case::an_ordered_store(
    indoc! {"
        total := 0
        for x in [1, 2]:
            for y in source1():
                total += x * y
        out << total
    "},
    "45"
)]
fn a_live_inner_range_cut_into_morsels_answers_as_a_whole_push(
    #[case] body: &str,
    #[case] expected: &str,
    #[values(1, usize::MAX)] rows: usize,
    #[values(1, 4)] workers: usize,
) {
    let source = format!("out = test_sink()\n{body}");
    let (value, _) =
        dispatched_live_observed_on(&source, rows, workers, three_batches(), |_, _| {});
    assert_eq!(
        canonical(&single_value(&value)),
        expected,
        "{body} at morsels of {rows}, {workers} workers"
    );
}

/// A row whose value is a record decides its fields one by one: a field that is final is
/// published under the row while a collection in another field still grows with a live source. A
/// sink over such rows therefore holds the rows at each idle, each collection field as far as the
/// source has delivered, and the value is complete once the source closes. How many idles a run
/// has depends on the batch size and the workers, so an idle's rows are those after one of the
/// deliveries before the last.
#[rstest_log::rstest]
#[case::collection_in_a_tuple_row(
    "out << [(x, [y * x for y in source1()]) for x in [1, 2]]",
    &[
        "[u0: (_0: 1, _1: [u0: 1, u1: 2]), u1: (_0: 2, _1: [u0: 2, u1: 4])]",
        "[u0: (_0: 1, _1: [u0: 1, u1: 2, u2: 3, u3: 4]), \
          u1: (_0: 2, _1: [u0: 2, u1: 4, u2: 6, u3: 8])]",
    ],
    "[u0: (_0: 1, _1: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]), \
      u1: (_0: 2, _1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10])]"
)]
#[case::a_bound_tuple_row(
    "xs = [(x, [y * x for y in source1()]) for x in [1, 2]]\nout << xs",
    &[
        "[u0: (_0: 1, _1: [u0: 1, u1: 2]), u1: (_0: 2, _1: [u0: 2, u1: 4])]",
        "[u0: (_0: 1, _1: [u0: 1, u1: 2, u2: 3, u3: 4]), \
          u1: (_0: 2, _1: [u0: 2, u1: 4, u2: 6, u3: 8])]",
    ],
    "[u0: (_0: 1, _1: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5]), \
      u1: (_0: 2, _1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10])]"
)]
#[case::the_collection_field_of_a_bound_tuple_row(
    "xs = [(x, [y * x for y in source1()]) for x in [1, 2]]\nout << [p.1 for p in xs]",
    &[
        "[u0: [u0: 1, u1: 2], u1: [u0: 2, u1: 4]]",
        "[u0: [u0: 1, u1: 2, u2: 3, u3: 4], u1: [u0: 2, u1: 4, u2: 6, u3: 8]]",
    ],
    "[u0: [u0: 1, u1: 2, u2: 3, u3: 4, u4: 5], \
      u1: [u0: 2, u1: 4, u2: 6, u3: 8, u4: 10]]"
)]
fn a_sink_over_live_tuple_rows_writes_each_delivery_before_the_source_closes(
    #[case] body: &str,
    #[case] at_idle: &[&str],
    #[case] expected: &str,
    #[values(1, usize::MAX)] rows: usize,
    #[values(1, 4)] workers: usize,
) {
    let source = format!("out = test_sink()\n{body}\n");
    let mut idles = 0;
    let (value, _) =
        dispatched_live_observed_on(&source, rows, workers, three_batches(), |sink, _| {
            idles += 1;
            assert_eq!(
                sink.value(),
                Err(crate::interpreter::SinkReadError::Incomplete),
                "{body}: the value stays open until the source closes"
            );
            let written = sink.written_so_far().unwrap_or_else(|error| {
                panic!("{body}: the delivered rows reach the sink: {error}")
            });
            let written = canonical(&single_value(&written));
            assert!(
                at_idle.contains(&written.as_str()),
                "{body}: an idle holds the rows after a delivery, not {written}"
            );
        });
    assert!(idles > 0, "{body}: the run idles before the source closes");
    assert_eq!(canonical(&single_value(&value)), expected, "{body}");
}

/// A loop over a map literal inside another loop: the inner loop's `MapAggregate` reads a
/// `MapResult` chain whose inner `MapResult` restates the outermost keys only. Its packages
/// name the inner level, and a pull of the chain there pulls that `MapResult` at its outermost
/// keys and cuts the answer (`TileProducer::get`), so each number of workers answers what one
/// worker answers.
#[test]
fn a_fold_over_a_chain_refusing_its_inner_level_answers_at_each_dop() {
    let source = indoc! {r#"
        out = test_sink()
        for i in [1, 2]:
            for q in map(["a": 1, "b": 2]):
                out << q
    "#};
    let written = |workers: usize| {
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let mut program =
            compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
        let _operators = ctx.take_operator_map();
        crate::interpreter::dispatcher::run_program_with_workers(&mut program, 1, workers)
            .unwrap_or_else(|refused| panic!("{source} dispatches: {refused:?}"));
        sink.value()
            .unwrap_or_else(|error| panic!("{source} writes: {error:?}"))
    };
    let one = written(1);
    assert_eq!(
        one.to_string(),
        r#"Function [ {u0, "a"}: 1, {u0, "b"}: 2, {u1, "a"}: 1, {u1, "b"}: 2 ]"#
    );
    for workers in [2, 4] {
        assert_eq!(written(workers), one, "{workers} workers");
    }
}
