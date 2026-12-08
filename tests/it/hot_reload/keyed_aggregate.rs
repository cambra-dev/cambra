//! A group-by's aggregation folds the rows into the groups their keys name
//! (`src/ccl/design/optimization.md`, "A group-by's aggregation folds the rows"): over a live
//! source, a group is final only once the source is complete, and a reload that leaves the fold
//! unchanged keeps what it folded.

use cambra::{
    ccl::{
        SourceDefinition, Type,
        context::{GlobalContext, ReuseTally},
        load::{InMemory, LoadedProgram, RootFile},
    },
    interpreter::{BaseType, ColumnValue, Extent, Predicate, TestDataSource, Tile, Value},
    live_program::{LiveProgram, MAIN_BRANCH},
};
use indoc::indoc;
use std::sync::PoisonError;

use super::serving::no_main;

const SUMS: &str = r"[sum([x for x in g]) for g in groupby(source1(), \x -> x // 2)]";

fn program(text: &str) -> LoadedProgram {
    let root = RootFile {
        path: "main.cambra".to_owned(),
        module: None,
        text: text.to_owned(),
    };
    LoadedProgram::load(root, &mut InMemory::default())
}

/// The groups' keys and sums of a collection of integers keyed by integers.
fn sums(tile: &Tile) -> Vec<(i64, i64)> {
    let Tile::DataFunction {
        domain, codomain, ..
    } = tile
    else {
        panic!("a collection, got {tile:?}");
    };
    let Tile::Scalar(ColumnValue::Ints(values)) = &**codomain else {
        panic!("integers, got {codomain:?}");
    };
    let mut keyed: Vec<(i64, i64)> = (0..domain.len())
        .map(|row| (domain.index_at(row).as_int(), values[row]))
        .collect();
    keyed.sort();
    keyed
}

/// A live `source1()` of integers.
fn live_source(ctx: &mut GlobalContext) -> SourceDefinition<TestDataSource> {
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    source
}

/// Deliver `values` at the positions from `first` on, and state the source complete through
/// them, or wholly where `closed`.
fn deliver(source: &SourceDefinition<TestDataSource>, first: usize, values: &[i64], closed: bool) {
    let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
    let rows: Vec<(Value, Value)> = values
        .iter()
        .enumerate()
        .map(|(i, &v)| (Value::uint_from_row(first + i), Value::Int(v)))
        .collect();
    source.add_data(&rows);
    source.set_yield_predicate(match closed {
        true => Predicate::True,
        false => Predicate::at_or_below(Value::uint_from_row(first + values.len() - 1)),
    });
}

/// A row of any key can still arrive while the source is open, so no group is final until it
/// closes.
#[test]
fn a_group_is_final_only_once_the_source_is_complete() {
    let mut ctx = GlobalContext::default();
    let source = live_source(&mut ctx);
    let mut live = LiveProgram::start(&mut ctx, &program(SUMS), &no_main).expect("compiles");
    deliver(&source, 0, &[1, 2, 3], false);
    let open = crate::it::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    assert_eq!(sums(&open), [], "no group is final while rows can arrive");
    deliver(&source, 3, &[4], true);
    let closed = crate::it::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    assert_eq!(sums(&closed), [(0, 1), (1, 5), (2, 4)]);
}

/// A reload that leaves the fold unchanged keeps its operator, with the rows it folded before the
/// reload. The test source never releases a row, so a rebuilt fold would answer the same sums;
/// the reuse tally is what tells the two apart.
#[test]
fn a_reload_keeps_an_unchanged_folds_groups() {
    let v1 = indoc! {r"
        sums = [sum([x for x in g]) for g in groupby(source1(), \x -> x // 2)]
        sums
    "};
    let v2 = indoc! {r"
        unrelated = 1
        sums = [sum([x for x in g]) for g in groupby(source1(), \x -> x // 2)]
        sums
    "};
    let mut ctx = GlobalContext::default();
    let source = live_source(&mut ctx);
    let mut live = LiveProgram::start(&mut ctx, &program(v1), &no_main).expect("v1 compiles");
    deliver(&source, 0, &[1, 2, 3], false);
    crate::it::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    let report = live
        .reload(&mut ctx, MAIN_BRANCH, &program(v2), &no_main)
        .expect("v2 replaces v1");
    let ReuseTally { kept, bound } = report.reuse;
    assert_eq!(
        kept,
        bound - 1,
        "every binding but `unrelated` is kept, got {kept}/{bound}"
    );
    deliver(&source, 3, &[4], true);
    let after = crate::it::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    assert_eq!(sums(&after), [(0, 1), (1, 5), (2, 4)]);
}
