//! A reader a reload rebuilds over a kept fan-out whose readers disagree about what
//! they have released.
//!
//! `FanOutSlot::subscribe` seeds a rebuilt reader's slot with the release of the
//! reader it replaces, read off that reader's slot, and the reader starts its own
//! release record there (`src/ccl/design/program-evolution.md`, "Where a rebuilt
//! reader picks up"). The intersection of every slot's release only reclaims, so a
//! sibling that lags does not move where the rebuilt reader starts.
//!
//! The binary case cuts a live feed between lines. The finite case checks collection reuse at
//! supported execution boundaries.
//!
//! `rebuilt_readers_state_the_prefix_their_predecessors_released_complete` reloads two sinks'
//! readers of a kept feed between dispatched runs and runs the program to its end.
//!
//! `a_replacement_held_behind_its_sibling_starts_at_its_predecessors_release`
//! drives two sinks whose readers share a kept feed's fan-out through four versions, so that
//! one reader's replacement starts behind the release its sibling's replacement reaches.
//!
//! A reload subscribes every replacement before a run releases anything, so no case here
//! releases between two replacements' subscriptions. The fan-out's unit tests
//! `retired_slots_hold_reclamation_back_until_the_handover_settles` and
//! `a_slot_that_dies_during_the_handover_holds_reclamation_back_until_it_settles` check that
//! order.

use indoc::{formatdoc, indoc};

use cambra::{
    ccl::{SourceDefinition, Type, context::GlobalContext},
    interpreter::{
        BaseType, ColumnValue, Extent, Predicate, TestDataSource, TestSink, Tile, Value,
    },
    live_program::{LiveProgram, MAIN_BRANCH},
};

use super::harness::{OneFile, stdin_across_reload};

const ITEMS: &str = r#"["a", "b", "c", "d", "e", "f", "g", "h"]"#;

/// A feed of `n` over `source`, plus a second writer to the same feed that loops
/// over a collection that is always empty.
///
/// With `reads_n`, the second writer reads the final value of `n`. Its loop never
/// runs, so `MapResultToConst` never pulls that value (see the laziness comment in
/// `MapResultToConstProducer::get_impl`), and the `StoreDenseRead` under the
/// `ExtractFinal` reads the store's fan-out without taking anything. It releases once the
/// loop is done: `MapResultToConst` releases its constant when its consumer releases
/// everything.
///
/// `mark` is the edit: it changes only the second writer.
fn feed(source: &str, reads_n: bool, mark: &str) -> String {
    format!("{}out\n", feed_body(source, reads_n, mark))
}

fn feed_body(source: &str, reads_n: bool, mark: &str) -> String {
    let second = if reads_n { "n + y" } else { "y" };
    format!(
        indoc! {r#"
            out: Feed(_)
            n := ""
            for x in {source}:
                n := n + x
                out << n
            for y in [z for z in ["q"] if z == "x"]:
                out << {second} + "{mark}"
        "#},
        source = source,
        second = second,
        mark = mark,
    )
}

/// A subprocess reload of a feed with an edited empty writer starts the rebuilt tap reader
/// after the last value the old version printed. With `a` and `b` sent before the reload and
/// `c` after, the output is `["a", "ab", "abc"]`.
///
/// The store's recurrence has not released the last position when `--control` reloads, so the
/// intersection of every slot's release trails the tap reader's own; the rebuilt reader starts
/// at its predecessor's release, not at the intersection.
#[test]
fn a_stdin_feed_resumes_after_the_cut_when_its_other_writer_is_edited() {
    let program = |mark| {
        let body = feed_body("stdin::lines()", true, mark);
        indoc::formatdoc! {r#"
            import std::io::stdout
            import std::io::stdin
            {body}for value in out:
                stdout::writeln(value)
            "#}
    };
    let (reply, out) = stdin_across_reload(&program(""), &program("!"), "a\nb", "c");
    assert!(
        reply.contains("reloaded"),
        "the reload is accepted: {reply}"
    );
    crate::it::cli::assert_stdout_lines(out.as_bytes(), &["a", "ab", "abc"]);
}

/// The values a feed of [`DELIVERED`] over a live `source1()` emits when the items arrive one at
/// a time and a reload that edits the second writer comes before each batch named in `cuts`,
/// each run to a drained boundary at `morsel_rows` rows to a morsel.
fn feed_across_reloads(reads_n: bool, cuts: &[usize], morsel_rows: usize) -> Vec<String> {
    let mut feed = LiveFeed::start(reads_n);
    let mut emitted = Vec::new();
    let mut reloads = 0;
    for at in 0..DELIVERED.len() {
        if cuts.contains(&at) {
            reloads += 1;
            feed.reload(MAIN_BRANCH, &"!".repeat(reloads));
        }
        feed.deliver(at);
        emitted.extend(feed.run(MAIN_BRANCH, morsel_rows));
    }
    feed.complete();
    emitted.extend(feed.run(MAIN_BRANCH, morsel_rows));
    emitted
}

/// The items a [`LiveFeed`] delivers, one per position of `source1()`.
const DELIVERED: [&str; 8] = ["a", "b", "c", "d", "e", "f", "g", "h"];

/// A [`feed`] over a live `source1()` that delivers [`DELIVERED`] one at a time, and the branches
/// running it, each run to a drained boundary.
struct LiveFeed {
    ctx: GlobalContext,
    live: LiveProgram,
    source: SourceDefinition<TestDataSource>,
    reads_n: bool,
}

impl LiveFeed {
    /// The feed's first version over a `source1()` that has delivered nothing.
    fn start(reads_n: bool) -> Self {
        use cambra::ccl::Type;
        use cambra::interpreter::{BaseType, Extent, TestDataSource};
        let mut ctx = GlobalContext::default();
        let source = TestDataSource::new(
            "source1",
            Type::Base(BaseType::String),
            Extent::Base(BaseType::String),
        );
        ctx.register_source(source.clone());
        let live = LiveProgram::start_text(&mut ctx, &feed("source1()", reads_n, ""))
            .expect("v1 compiles");
        Self {
            ctx,
            live,
            source,
            reads_n,
        }
    }

    /// Deliver the item at position `at` and yield every position through it.
    fn deliver(&mut self, at: usize) {
        use cambra::interpreter::{Predicate, Value};
        let mut source = self
            .source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        source.add_data(&[(
            Value::uint_from_row(at),
            Value::String(DELIVERED[at].into()),
        )]);
        source.set_yield_predicate(Predicate::at_or_below(Value::uint_from_row(at)));
    }

    /// Yield every position, so the source completes.
    fn complete(&mut self) {
        self.source
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .set_yield_predicate(Predicate::True);
    }

    /// Reload `branch` with the second writer marked `mark`.
    fn reload(&mut self, branch: &str, mark: &str) {
        self.live
            .reload_text(
                &mut self.ctx,
                branch,
                &feed("source1()", self.reads_n, mark),
            )
            .expect("only the second writer changed");
    }

    /// Run `branch` to a drained boundary at `morsel_rows` rows to a morsel, and return
    /// what its `main` emitted.
    fn run(&mut self, branch: &str, morsel_rows: usize) -> Vec<String> {
        struct Pause;
        impl cambra::interpreter::dispatcher::RunObserver for Pause {
            fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
                std::ops::ControlFlow::Break(())
            }
        }
        let output = std::sync::Arc::new(Emitted::default());
        self.live
            .run_branch(branch, morsel_rows, &|_| output.clone(), &mut Pause)
            .expect("the branch dispatches");
        output.0.lock().unwrap().clone()
    }
}

/// A sink that keeps every string value a run emitted, in order.
#[derive(Default)]
struct Emitted(std::sync::Mutex<Vec<String>>);

impl cambra::interpreter::DataSink for Emitted {
    fn process(&self, tile: &Tile) {
        let Tile::DataFunction { codomain, .. } = tile else {
            return;
        };
        let Tile::Scalar(ColumnValue::Strings(values)) = codomain.as_ref() else {
            return;
        };
        self.0
            .lock()
            .unwrap()
            .extend(values.iter().map(|v| v.to_string()));
    }
}

/// Every running value of `n`, once each.
fn every_value_once() -> Vec<String> {
    [
        "a", "ab", "abc", "abcd", "abcde", "abcdef", "abcdefg", "abcdefgh",
    ]
    .map(String::from)
    .to_vec()
}

/// A feed whose tap reader a reload rebuilds while a sibling of it lags, the second writer
/// that takes nothing (`reads_n`) or the recurrence a position behind (`!reads_n`), emits each
/// value once at every cut, after one reload and after two. The rebuilt reader starts at its
/// predecessor's release, not at the intersection the lagging sibling holds back.
#[rstest::rstest]
#[case::before_the_first_item(vec![0])]
#[case::partway(vec![3])]
#[case::before_the_last_item(vec![7])]
#[case::twice(vec![2, 5])]
#[case::twice_in_a_row(vec![4, 5])]
fn a_feed_resumes_after_each_cut_while_a_sibling_lags(
    #[case] cuts: Vec<usize>,
    #[values(false, true)] reads_n: bool,
    #[values(1, usize::MAX)] morsel_rows: usize,
) {
    assert_eq!(
        feed_across_reloads(reads_n, &cuts, morsel_rows),
        every_value_once(),
        "cuts {cuts:?}, reads_n {reads_n}, morsel_rows {morsel_rows}"
    );
}

/// A loop added at a drained finite boundary reads the complete fixed collection, before or
/// after the existing fold finishes. Mid-pull cuts are not execution boundaries.
#[test]
fn a_loop_added_over_a_finite_collection_reads_its_whole_prefix() {
    let fold = |added: &str, result: &str| {
        format!(
            indoc! {r#"
                items = {items}
                n := ""
                for x in items:
                    n := n + x
                {added}{result}
            "#},
            items = ITEMS,
            added = added,
            result = result,
        )
    };
    let added = indoc! {r#"
        p := ""
        for y in items:
            p := p + y
    "#};
    let mut changed = Vec::new();
    for completed in [false, true] {
        let mut ctx = GlobalContext::default();
        let mut live = LiveProgram::start_text(&mut ctx, &fold("", "n")).expect("compiles");
        if completed {
            super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
        }
        live.reload_text(&mut ctx, MAIN_BRANCH, &fold(added, r#"n + "|" + p"#))
            .expect("a loop over a list literal is a collection this version can build again");
        let value = drive_to_terminal(&mut ctx, &mut live);
        // The added loop folds `items` from the element the kept fold is on.
        let pinned = "abcdefgh|abcdefgh";
        if value != pinned {
            changed.push(format!(
                "completed={completed}: actual {value}, pinned {pinned}"
            ));
        }
    }
    assert!(
        changed.is_empty(),
        "the added loop's fold changed. If the lost prefix was fixed, pin the correct \
         abcdefgh|abcdefgh at every cut instead:\n  {}",
        changed.join("\n  "),
    );
}

fn drive_to_terminal(_ctx: &mut GlobalContext, live: &mut LiveProgram) -> String {
    let Tile::Scalar(ColumnValue::Strings(values)) =
        super::serving::run_branch_to_idle(live, MAIN_BRANCH)
    else {
        panic!("a final string")
    };
    values[0].to_string()
}

/// The most names one slot answers to, over the fan-outs `branch` holds.
fn most_names_held_by(live: &LiveProgram, branch: &str) -> usize {
    live.held_operators(branch)
        .expect("the branch exists")
        .iter()
        .filter_map(std::sync::Weak::upgrade)
        .map(|fan| fan.most_names_of_a_slot())
        .max()
        .unwrap_or(0)
}

/// A reader kept across reloads answers to the names of the versions still held. A branch
/// created from `main` holds an older version while `main` reloads six times. After each reload a
/// kept slot answers to three names: the version `main` runs, the version it replaced, whose names
/// go at the next compaction, and the branch's. Without dropping the names of versions no longer
/// held, the count grows by one each reload. Reloading the branch finds its predecessors by the
/// branch's own names, so its feed emits each value it had not emitted once. Once the branch is
/// deleted and `main` reloads again, a slot answers to two names. `main`'s feed emits each value
/// once throughout.
#[test]
fn reloads_beside_a_kept_branch_keep_only_the_names_of_versions_still_held() {
    let mut feed = LiveFeed::start(false);
    feed.deliver(0);
    let mut emitted = feed.run(MAIN_BRANCH, usize::MAX);
    feed.live
        .create_branch_text(
            &mut feed.ctx,
            "old",
            MAIN_BRANCH,
            &self::feed("source1()", false, ""),
        )
        .expect("the branch compiles");
    let mut most = Vec::new();
    for at in 1..=6 {
        feed.reload(MAIN_BRANCH, &"!".repeat(at));
        most.push(most_names_held_by(&feed.live, MAIN_BRANCH));
        feed.deliver(at);
        emitted.extend(feed.run(MAIN_BRANCH, usize::MAX));
    }
    assert_eq!(
        most, [3; 6],
        "a kept slot's names stay bounded across reloads"
    );
    feed.reload("old", "#");
    let old = feed.run("old", usize::MAX);
    assert_eq!(
        old,
        every_value_once()[1..7],
        "the branch branched after `a`"
    );
    feed.live
        .delete_branch(&mut feed.ctx, "old")
        .expect("the branch is deleted");
    feed.reload(MAIN_BRANCH, "?");
    assert_eq!(
        most_names_held_by(&feed.live, MAIN_BRANCH),
        2,
        "deleting the branch drops its version's names"
    );
    feed.deliver(7);
    feed.complete();
    emitted.extend(feed.run(MAIN_BRANCH, usize::MAX));
    assert_eq!(emitted, every_value_once());
}

/// Two sinks read the feed `f` through one kept fan-out. Version `k` writes `v * k` to each,
/// and a sink marked as waiting adds the sum of a source that has not completed, so its
/// reader takes nothing from the fan-out while it waits.
fn two_readers_of_a_feed(k: i64, a_waits: bool, b_waits: bool) -> String {
    let wait = |waits: bool, source: &str| {
        if waits {
            format!(" + sum({source}())")
        } else {
            String::new()
        }
    };
    formatdoc! {r#"
        a = test_sink()
        b = test_sink()
        f: Feed(_)
        n := 0
        for x in nums():
            n := n + x
            f << n
        for v in f:
            a << v * {k}{a_wait}
        for v in f:
            b << v * {k}{b_wait}
    "#,
        a_wait = wait(a_waits, "hold_a"),
        b_wait = wait(b_waits, "hold_b"),
    }
}

/// A test source of integers named `name`, registered with `ctx`.
fn int_source(ctx: &mut GlobalContext, name: &str) -> SourceDefinition<TestDataSource> {
    let source = TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
    ctx.register_source(source.clone());
    source
}

/// Add rows `from..=to` of `nums`, row `i` holding `i + 1`, and declare every row up to `to`
/// complete.
fn add_nums(nums: &SourceDefinition<TestDataSource>, from: u64, to: u64) {
    let rows: Vec<(Value, Value)> = (from..=to)
        .map(|i| {
            (
                Value::UInt(i),
                Value::int(i64::try_from(i).expect("fits") + 1),
            )
        })
        .collect();
    let mut nums = nums
        .write()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    nums.add_data(&rows);
    nums.set_yield_predicate(Predicate::at_or_below(Value::UInt(to)));
}

/// Run every branch to a drained boundary, so every sink has taken what the program decided.
fn run_to_drained(live: &mut LiveProgram) {
    struct Pause;
    impl cambra::interpreter::dispatcher::RunObserver for Pause {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    let output = std::sync::Arc::new(Emitted::default());
    live.run(1, &|_| output.clone(), &mut Pause)
        .expect("the program dispatches");
}

/// What `sink` holds, as the value written at each position of `nums`, in position order.
fn by_position(sink: &TestSink) -> Vec<(u64, i64)> {
    let Value::Function(bindings) = sink.value().expect("the sink is complete") else {
        panic!("a feed reads as a function");
    };
    let mut written: Vec<(u64, i64)> = bindings
        .iter()
        .map(|b| match (&b.input, &b.output) {
            (Value::UInt(position), Value::Int(value)) => (*position, value.to_i64().unwrap()),
            other => panic!("a position and an integer, got {other:?}"),
        })
        .collect();
    written.sort_unstable();
    written
}

/// Readers that two reloads rebuild over a kept feed state the positions their predecessors
/// released complete, so the run to the program's end finishes and each sink holds each position
/// once, written by the version that decided it. Version `k` writes `v * k`, and each version
/// decides two positions.
///
/// A rebuilt reader's slot starts at its predecessor's release, and the fan-out's input pushes only
/// the positions it still holds. The slot announces the inherited region to its reader, so the
/// memo above it states that region complete. Without the announcement, the memo states only the
/// positions it read, and the run-end check fails.
#[test]
fn rebuilt_readers_state_the_prefix_their_predecessors_released_complete() {
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &two_readers_of_a_feed(1, false, false))
        .expect("v1 compiles");
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    for (k, through) in [(2, 3), (3, 5)] {
        live.reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &two_readers_of_a_feed(k, false, false),
        )
        .expect("only the writes changed");
        add_nums(&nums, through - 1, through);
        run_to_drained(&mut live);
    }
    add_nums(&nums, 6, 7);
    nums.write()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    run_to_drained(&mut live);
    assert!(live.poll_finished(), "both sinks complete");
    let each_position_once = [
        (0, 1),
        (1, 3),
        (2, 12),
        (3, 20),
        (4, 45),
        (5, 63),
        (6, 84),
        (7, 108),
    ];
    assert_eq!(by_position(&a), each_position_once, "`a`");
    assert_eq!(by_position(&b), each_position_once, "`b`");
}

/// Readers rebuilt by a reload that no later row reaches state the positions their predecessors
/// released complete. The run after the reload adds no row, and the source then closes with no new
/// row, so every morsel the rebuilt readers take names only inherited positions and the source's
/// end. Each sink holds each position once, written by the version that decided it.
#[rstest::rstest]
#[case::drained_before_the_close(true)]
#[case::closed_at_once(false)]
fn rebuilt_readers_with_no_later_row_state_the_inherited_prefix_complete(
    #[case] drains_first: bool,
) {
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &two_readers_of_a_feed(1, false, false))
        .expect("v1 compiles");
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &two_readers_of_a_feed(2, false, false),
    )
    .expect("only the writes changed");
    if drains_first {
        run_to_drained(&mut live);
        assert!(!live.poll_finished(), "the source is still open");
    }
    nums.write()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    run_to_drained(&mut live);
    assert!(live.poll_finished(), "both sinks complete");
    assert_eq!(by_position(&a), [(0, 1), (1, 3)], "`a`");
    assert_eq!(by_position(&b), [(0, 1), (1, 3)], "`b`");
}

/// A reader rebuilt to read the feed directly states the positions its predecessor released
/// complete, though its first morsel names nothing else. Version 1 writes `v * 2` to `a`, and
/// `b` waits on `hold_b`, so the fan-out still holds positions 0 through 3 when version 2 makes
/// `a` read `v` itself. The memo version 2 builds over `a`'s slot starts where its predecessor
/// released, and the fan-out pushes the positions it holds, all of which that release covers. The
/// memo has stated none of them, so it reads the morsel, and the run finishes with each position
/// written once, by the version that decided it.
#[test]
fn a_rebuilt_direct_reader_states_positions_its_sibling_still_holds() {
    let program = |a_reads_directly: bool| {
        let a_writes = if a_reads_directly { "v" } else { "v * 2" };
        formatdoc! {r#"
            a = test_sink()
            b = test_sink()
            f: Feed(_)
            n := 0
            for x in nums():
                n := n + x
                f << n
            for v in f:
                a << {a_writes}
            for v in f:
                b << v + sum(hold_b())
        "#}
    };
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let hold_b = int_source(&mut ctx, "hold_b");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &program(false)).expect("v1 compiles");
    add_nums(&nums, 0, 3);
    run_to_drained(&mut live);
    live.reload_text(&mut ctx, MAIN_BRANCH, &program(true))
        .expect("only `a`'s write changed");
    run_to_drained(&mut live);
    assert!(!live.poll_finished(), "the sources are still open");
    nums.write()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    {
        let mut hold_b = hold_b
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        hold_b.add_data(&[(Value::UInt(0), Value::int(0))]);
        hold_b.set_yield_predicate(Predicate::True);
    }
    run_to_drained(&mut live);
    assert!(live.poll_finished(), "both sinks complete");
    assert_eq!(
        by_position(&a),
        [(0, 2), (1, 6), (2, 12), (3, 20)],
        "`a` from version 1"
    );
    assert_eq!(
        by_position(&b),
        [(0, 1), (1, 3), (2, 6), (3, 10)],
        "`b` once held"
    );
}

/// A rebuilt reader can acknowledge old keys at a quiet boundary, without replaying any
/// writes or waiting for the open source to produce another position.
#[test]
fn inherited_feed_keys_reach_rebuilt_readers_before_the_next_source_row() {
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &two_readers_of_a_feed(1, false, false))
        .expect("the first version compiles");
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &two_readers_of_a_feed(2, false, false),
    )
    .expect("the replacement compiles");
    let fans: Vec<_> = live
        .held_operators(MAIN_BRANCH)
        .unwrap()
        .iter()
        .filter_map(std::sync::Weak::upgrade)
        .collect();
    let before = [a.written_so_far().unwrap(), b.written_so_far().unwrap()];
    assert!(
        fans.iter()
            .any(|fan| !fan.pending_inherited_keys().is_empty())
    );
    run_to_drained(&mut live);
    assert!(
        !fans
            .iter()
            .any(|fan| !fan.pending_inherited_keys().is_empty()),
        "the quiet plan acknowledged the inherited keys"
    );
    run_to_drained(&mut live);
    assert_eq!(
        [a.written_so_far().unwrap(), b.written_so_far().unwrap()],
        before
    );
    add_nums(&nums, 2, 2);
    nums.write().unwrap().set_yield_predicate(Predicate::True);
    run_to_drained(&mut live);
    assert_eq!(by_position(&a), [(0, 1), (1, 3), (2, 12)]);
    assert_eq!(by_position(&b), [(0, 1), (1, 3), (2, 12)]);
}

#[test]
fn a_rebuilt_reader_releases_inherited_collection_keys_inside_a_shared_record() {
    use cambra::interpreter::{Projection, Tiling};
    let program = |factor: i64| {
        formatdoc! {r#"
            a = test_sink()
            b = test_sink()
            pair = (xs=nums(), ys=others())
            for x in pair.xs:
                a << x * {factor}
            for y in pair.ys:
                b << y
        "#}
    };
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let others = int_source(&mut ctx, "others");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &program(2)).unwrap();
    add_nums(&nums, 0, 1);
    add_nums(&others, 0, 0);
    run_to_drained(&mut live);
    let writes = |sink: &TestSink| {
        sink.written_so_far()
            .unwrap()
            .as_function()
            .iter()
            .map(|b| (b.input.as_uint(), b.output.as_int().to_i64().unwrap()))
            .collect::<Vec<_>>()
    };
    assert_eq!(writes(&a), [(0, 2), (1, 4)]);
    assert_eq!(writes(&b), [(0, 1)]);
    live.reload_text(&mut ctx, MAIN_BRANCH, &program(3))
        .unwrap();
    let records: Vec<_> = live
        .held_operators(MAIN_BRANCH)
        .unwrap()
        .iter()
        .filter_map(std::sync::Weak::upgrade)
        .filter(|fan| matches!(fan.tiling(), Tiling::Record(fields) if fields.contains_key("xs")))
        .collect();
    let pending = || {
        records
            .iter()
            .flat_map(|fan| fan.pending_inherited_keys())
            .collect::<Vec<_>>()
    };
    let inherited = pending();
    let prefix = Projection::admitting(Predicate::at_or_below(Value::UInt(1)));
    assert!(
        inherited.iter().any(|keys| keys.field("xs") == prefix),
        "rebuilt field reader must inherit its released prefix: {inherited:?}"
    );
    run_to_drained(&mut live);
    assert!(
        pending().is_empty(),
        "the quiet plan acknowledged the inherited keys"
    );
    assert_eq!(writes(&a), [(0, 2), (1, 4)]);
    assert_eq!(writes(&b), [(0, 1)]);
    assert!(!live.poll_finished());
    add_nums(&nums, 2, 2);
    run_to_drained(&mut live);
    assert_eq!(writes(&a), [(0, 2), (1, 4), (2, 9)]);
    assert_eq!(writes(&b), [(0, 1)]);
    assert!(!live.poll_finished());
    nums.write().unwrap().set_yield_predicate(Predicate::True);
    others.write().unwrap().set_yield_predicate(Predicate::True);
    run_to_drained(&mut live);
    assert!(live.poll_finished());
    assert_eq!(by_position(&a), [(0, 2), (1, 4), (2, 9)]);
    assert_eq!(by_position(&b), [(0, 1)]);
}

/// A replacement whose predecessor was held behind its sibling starts at its predecessor's
/// release, and its sibling's replacement releasing further reclaims nothing it still reads.
/// Each sink holds each position's value once, written by the version that decided it:
///
/// ```text
/// a: 1, 3 (v1)  12, 20 (v2)  60, 84, 112, 144 (v4)
/// b: 1, 3 (v1)  24, 40, 60, 84, 112, 144 (v4)
/// ```
///
/// The four versions place the cut. Version 1 has both readers release through position 1.
/// Version 2 holds `b` back, and `a` releases through 3. Version 3 holds both back while the
/// fold decides positions 4 and 5. Version 4 releases `a`, so `a`'s replacement can take
/// positions 4 and 5 and release through 5 while `b`'s replacement starts at its predecessor's
/// release, through 1 (`src/ccl/design/program-evolution.md`, "Where a rebuilt reader picks
/// up").
#[test]
fn a_replacement_held_behind_its_sibling_starts_at_its_predecessors_release() {
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    int_source(&mut ctx, "hold_a");
    let hold_b = int_source(&mut ctx, "hold_b");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &two_readers_of_a_feed(1, false, false))
        .expect("v1 compiles");
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    for (k, a_waits, b_waits, through) in [(2, false, true, 3), (3, true, true, 5)] {
        live.reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &two_readers_of_a_feed(k, a_waits, b_waits),
        )
        .expect("only the writes changed");
        add_nums(&nums, through - 1, through);
        run_to_drained(&mut live);
    }
    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &two_readers_of_a_feed(4, false, true),
    )
    .expect("only the writes changed");
    add_nums(&nums, 6, 7);
    nums.write()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    {
        let mut hold_b = hold_b
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        hold_b.add_data(&[(Value::UInt(0), Value::int(0))]);
        hold_b.set_yield_predicate(Predicate::True);
    }
    run_to_drained(&mut live);
    assert!(live.poll_finished(), "both sinks complete");
    assert_eq!(
        by_position(&a),
        [
            (0, 1),
            (1, 3),
            (2, 12),
            (3, 20),
            (4, 60),
            (5, 84),
            (6, 112),
            (7, 144)
        ],
        "`a` holds each position once"
    );
    assert_eq!(
        by_position(&b),
        [
            (0, 1),
            (1, 3),
            (2, 24),
            (3, 40),
            (4, 60),
            (5, 84),
            (6, 112),
            (7, 144)
        ],
        "`b`'s replacement starts after position 1"
    );
}

#[test]
fn a_rebuilt_sink_over_a_tagged_live_collection_resumes_without_replay() {
    use cambra::interpreter::Tiling;
    let program = |factor| {
        formatdoc! {r#"
        type Streams(T):
            live(T)
            other(T)
        a = test_sink()
        b = test_sink()
        stream = Streams::live(nums())
        def scaled(s):
            match s:
                case Streams::live(xs):
                    [x * {factor} for x in xs]
                case Streams::other(ys):
                    ys
        def plain(s):
            match s:
                case Streams::live(xs):
                    xs
                case Streams::other(ys):
                    ys
        for x in scaled(stream):
            a << x
        for y in plain(stream):
            b << y
    "#}
    };
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &program(2)).unwrap();
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    let writes = |sink: &TestSink| {
        sink.written_so_far()
            .unwrap()
            .as_function()
            .iter()
            .map(|b| (b.input.as_uint(), b.output.as_int().to_i64().unwrap()))
            .collect::<Vec<_>>()
    };
    assert_eq!(writes(&a), [(0, 2), (1, 4)]);
    assert_eq!(writes(&b), [(0, 1), (1, 2)]);
    live.reload_text(&mut ctx, MAIN_BRANCH, &program(3))
        .unwrap();
    let fans: Vec<_> = live
        .held_operators(MAIN_BRANCH)
        .unwrap()
        .iter()
        .filter_map(std::sync::Weak::upgrade)
        .filter(|fan| matches!(fan.tiling(), Tiling::Union(_)))
        .collect();
    assert!(
        !fans.is_empty(),
        "the compiled graph retains a tagged fan-out"
    );
    run_to_drained(&mut live);
    assert_eq!(writes(&a), [(0, 2), (1, 4)]);
    assert_eq!(writes(&b), [(0, 1), (1, 2)]);
    add_nums(&nums, 2, 2);
    run_to_drained(&mut live);
    assert_eq!(writes(&a), [(0, 2), (1, 4), (2, 9)]);
    assert_eq!(writes(&b), [(0, 1), (1, 2), (2, 3)]);
}

#[test]
fn a_reply_reader_rebuilt_over_a_kept_store_resumes_after_its_own_release() {
    let code = |suffix: &str| {
        formatdoc! {"
        replies: Feed(_)
        pool: Cell(Int) := 100
        for request in source1():
            answer = with begin():
                pool := pool - request
                pool
            replies << answer{suffix}
        replies
    "}
    };
    let mut ctx = GlobalContext::default();
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let mut live = LiveProgram::start_text(&mut ctx, &code("")).unwrap();
    let deliver = |key, amount, done| {
        let mut feed = source.write().unwrap();
        feed.add_data(&[(Value::UInt(key), Value::int(amount))]);
        feed.set_yield_predicate(if done {
            Predicate::True
        } else {
            Predicate::at_or_below(Value::UInt(key))
        });
    };
    deliver(0, 30, false);
    let read = |live: &mut LiveProgram| {
        let tile = super::serving::run_branch_to_idle(live, MAIN_BRANCH);
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a reply collection")
        };
        (*domain, *codomain)
    };
    assert_eq!(
        read(&mut live),
        (
            Tile::from_uints(vec![0]),
            Tile::Scalar(ColumnValue::ints(vec![70]))
        )
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &code(" + 1"))
        .unwrap();
    deliver(1, 50, true);
    assert_eq!(
        read(&mut live),
        (
            Tile::from_uints(vec![1]),
            Tile::Scalar(ColumnValue::ints(vec![21]))
        ),
        "rebuilding the expression preserves the committed state and suppresses earlier delivery"
    );
}

#[test]
fn two_rebuilt_readers_of_one_transaction_reply_resume_at_different_positions() {
    let code = |factor: i64| {
        formatdoc! {"
        a = test_sink()
        b = test_sink()
        replies: Feed(_)
        pool: Cell(Int) := 0
        for x in nums():
            with begin():
                pool := pool + x
                replies << pool
        for v in replies:
            a << v * {factor}
        for v in replies:
            b << v * {factor} + sum(hold_b())
    "}
    };
    let mut ctx = GlobalContext::default();
    let nums = int_source(&mut ctx, "nums");
    let hold = int_source(&mut ctx, "hold_b");
    let a = ctx.register_test_sink("a");
    let b = ctx.register_test_sink("b");
    let mut live = LiveProgram::start_text(&mut ctx, &code(1)).unwrap();
    add_nums(&nums, 0, 1);
    run_to_drained(&mut live);
    for factor in [2, 3] {
        live.reload_text(&mut ctx, MAIN_BRANCH, &code(factor))
            .unwrap();
        add_nums(&nums, factor as u64, factor as u64);
        run_to_drained(&mut live);
    }
    nums.write().unwrap().set_yield_predicate(Predicate::True);
    {
        let mut hold = hold.write().unwrap();
        hold.add_data(&[(Value::UInt(0), Value::int(0))]);
        hold.set_yield_predicate(Predicate::True);
    }
    run_to_drained(&mut live);
    assert!(
        live.poll_finished(),
        "both reply readers finish after the hold closes"
    );
    assert_eq!(
        by_position(&a),
        [(0, 1), (1, 3), (2, 12), (3, 30)],
        "the fast reader resumes after its own release"
    );
    assert_eq!(
        by_position(&b),
        [(0, 3), (1, 9), (2, 18), (3, 30)],
        "the lagging reader retains every reply through both reloads"
    );
}
