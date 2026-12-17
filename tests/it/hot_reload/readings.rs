//! A reading has a fixed history, as a mutable variable does, so where a reload evaluates a reading
//! again the new version reads the value the run recorded (`docs/chl-spec.md`, "Inputs from outside
//! the program").
//!
//! Each program's value is a collection over the live source `source1()`, which no consumer
//! releases, so the replacement pulls again every position its predecessor delivered.

use cambra::{
    ccl::{
        Type,
        context::GlobalContext,
        load::{InMemory, LoadedProgram, RootFile},
    },
    interpreter::{BaseType, ColumnValue, Extent, Predicate, TestDataSource, Tile, Value},
    live_program::{LiveProgram, MAIN_BRANCH},
};
use indoc::indoc;
use std::sync::PoisonError;

use super::serving::no_main;

/// `text`, loaded against the std root, whose `std::random::next()` is the random reading.
fn program(text: &str) -> LoadedProgram {
    let root = RootFile {
        path: "main.cambra".to_owned(),
        module: None,
        text: text.to_owned(),
    };
    LoadedProgram::load(root, &mut InMemory::default())
}

/// The values of a collection of integers, by key.
fn values(tile: &Tile) -> Vec<i64> {
    let Tile::DataFunction {
        domain, codomain, ..
    } = tile
    else {
        panic!("a collection, got {tile:?}");
    };
    let Tile::Scalar(ColumnValue::Ints(values)) = &**codomain else {
        panic!("integers, got {codomain:?}");
    };
    let mut keyed: Vec<(Value, i64)> = (0..domain.len())
        .map(|row| (domain.index_at(row), values.as_small().unwrap()[row]))
        .collect();
    keyed.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("keys are ordered"));
    keyed.into_iter().map(|(_, v)| v).collect()
}

/// Run `v1` over a live `source1()` holding one integer, reload it to `v2`, deliver a second,
/// and answer the program's value before the reload and after it.
fn across_a_reload(v1: &str, v2: &str) -> (Vec<i64>, Vec<i64>) {
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let mut live = LiveProgram::start(&mut ctx, &program(v1), &no_main).expect("v1 compiles");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::uint_from_row(0), Value::int(1))]);
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(0)));
    let before = values(&crate::it::serving::run_branch_to_idle(
        &mut live,
        MAIN_BRANCH,
    ));
    live.reload(&mut ctx, MAIN_BRANCH, &program(v2), &no_main)
        .expect("v2 replaces v1");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::uint_from_row(1), Value::int(2))]);
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(1)));
    let after = values(&crate::it::serving::run_branch_to_idle(
        &mut live,
        MAIN_BRANCH,
    ));
    (before, after)
}

/// A reading keeps its value across a reload that leaves its call alone: here only the
/// comprehension using it is edited.
#[test]
fn a_reading_keeps_its_value() {
    let (before, after) = across_a_reload(
        indoc! {"
            import std::random
            t = random::next()
            [t + x for x in source1()]
        "},
        indoc! {"
            import std::random
            t = random::next()
            [t + x * 10 for x in source1()]
        "},
    );
    let t = before[0] - 1;
    assert_eq!(after, [t + 20], "before: {before:?}");
}

/// A reading keeps its value across a reload that edits the expression holding its call.
///
/// Wrong today: the run records readings per compile and pairs a reading with its predecessor
/// only where the code around the call is unchanged, so the new version takes the reading again.
/// Which call continues which across a reload is open in the spec.
// Pinned on the failure rather than deferred, as `tests/it/http_server.rs` explains.
#[test]
#[should_panic(expected = "the reload took the reading again")]
fn a_reading_keeps_its_value_when_the_code_around_it_changes() {
    let (before, after) = across_a_reload(
        indoc! {"
            import std::random
            t = random::next()
            [t + x for x in source1()]
        "},
        indoc! {"
            import std::random
            t = random::next() + 0
            [t + x * 10 for x in source1()]
        "},
    );
    // The run after the reload answers only the row it emits, as `a_reading_keeps_its_value`'s
    // does. The row count is checked first, under its own message, so the pin's expected panic
    // comes from the reading's value alone, and a fix to the reading makes the pin fail.
    assert_eq!(
        after.len(),
        1,
        "the reload emits one row: before: {before:?}, after: {after:?}"
    );
    let t = before[0] - 1;
    assert_eq!(
        after,
        [t + 20],
        "the reload took the reading again: before: {before:?}, after: {after:?}"
    );
}

/// A loop whose step reads its item from inside another loop keeps the rows it took across a
/// reload of the same program. Its step shares its input among the arms of a zip, whose memo
/// releases each row of the source once it holds it, as the loop a reading's operand reads its
/// position from does: the program's value is kept, and the rows with it.
#[test]
fn a_loop_whose_step_reads_its_item_keeps_its_rows() {
    let program = indoc! {"
        [sum([x * y for y in [1, 2]]) for x in source1()]
    "};
    let (before, after) = across_a_reload(program, program);
    assert_eq!((before, after), (vec![3], vec![6]));
}

/// A resumed loop emits only the new source position; its prior output has been released.
#[test]
fn a_reading_in_a_loop_advances_after_a_reload() {
    let program = indoc! {"
        import std::random
        [random::next() for x in source1()]
    "};
    let (before, after) = across_a_reload(program, program);
    assert_eq!(before.len(), 1);
    assert_eq!(after.len(), 1);
}

/// A mutable variable holding a reading keeps it across a reload, whatever else the reload
/// changes: here the loop that writes it is edited, so its store is rebuilt and the variable takes
/// the value its predecessor held. A position delivered after the reload reads that value.
#[test]
fn a_mutable_variable_keeps_its_reading() {
    let (before, after) = across_a_reload(
        indoc! {"
            import std::random
            t := 0
            ys: Feed(_)
            for x in source1():
                if t == 0:
                    t := random::next()
                ys << t + x
            [y for y in ys]
        "},
        indoc! {"
            import std::random
            t := 0
            ys: Feed(_)
            for x in source1():
                if t == 0:
                    t := random::next()
                ys << t + x * 10
            [y for y in ys]
        "},
    );
    let t = before[0] - 1;
    assert_eq!(
        after.last(),
        Some(&(t + 20)),
        "before: {before:?}, after: {after:?}"
    );
}

/// A top-level mutable variable holding a reading keeps it across a reload that edits its
/// initializer: the declaration already ran, so the new initializer is not evaluated.
///
/// Wrong today: mutability elimination lowers a top-level `t := e` outside every loop to a plain
/// binding, so `t` has no store and no `VarPath`, the reload carries nothing for it, and the new
/// version takes the reading again. Carrying it is not a matter of carrying write-less variables:
/// a top-level variable's straight-line writes and its loops' writes are one history, and a reload
/// has to carry that history over the positions it has decided, statement positions included.
// Pinned on the failure rather than deferred, as `tests/it/http_server.rs` explains.
#[test]
#[should_panic(expected = "the reload took the reading again")]
fn a_top_level_mutable_variable_keeps_its_reading() {
    let (before, after) = across_a_reload(
        indoc! {"
            import std::random
            t := random::next()
            [t + x for x in source1()]
        "},
        indoc! {"
            import std::random
            t := random::next() + 1
            [t + x * 10 for x in source1()]
        "},
    );
    let t = before[0] - 1;
    assert_eq!(
        after.last(),
        Some(&(t + 20)),
        "the reload took the reading again: before: {before:?}, after: {after:?}"
    );
}

/// A root cell holding a reading keeps it across a reload that edits its
/// initializer: the declaration already ran, so the new initializer is not evaluated. A block
/// that only reads `t` is a transaction of its store, so `t` is a key the reload carries.
#[test]
fn a_transactional_variable_keeps_its_reading() {
    let (before, after) = across_a_reload(
        indoc! {"
            import std::random
            t: Cell(Int) := random::next()
            ys: Feed(_)
            for x in source1():
                with begin():
                    ys << t + x
            [y for y in ys]
        "},
        indoc! {"
            import std::random
            t: Cell(Int) := random::next() + 1
            ys: Feed(_)
            for x in source1():
                with begin():
                    ys << t + x * 10
            [y for y in ys]
        "},
    );
    let t = before[0] - 1;
    assert_eq!(
        after.last(),
        Some(&(t + 20)),
        "the reload took the reading again: before: {before:?}, after: {after:?}"
    );
}

#[test]
fn direct_path_reload_keeps_the_map_and_resumes_the_reply_loop() {
    let source = indoc! {"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        counts: Cell(Map(Int, Int)) := empty_map()
        replies: Feed(_)
        for x in source1():
            with begin():
                next_count = or_zero(counts[1]) + x
                counts[1] := next_count
                replies << next_count
        [y for y in replies]
    "};
    let replacement = indoc! {"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        counts: Cell(Map(Int, Int)) := empty_map()
        replies: Feed(_)
        for x in source1():
            with begin():
                next_count = or_zero(counts[1]) + x * 10
                counts[1] := next_count
                counts[2] := x
                replies << next_count
        [y for y in replies]
    "};
    let (before, after) = across_a_reload(source, replacement);
    assert_eq!(before, [1]);
    assert_eq!(
        after,
        [21],
        "the new writer reads the first writer's committed entry"
    );
}
