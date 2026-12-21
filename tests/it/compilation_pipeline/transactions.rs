//! Transactional stores (`Cell(V)` + `with begin():`) — the commit-operator
//! path. Batch (finite-loop and standalone) single-variable transactions run
//! end-to-end: `x: Cell(V)` folds into a commit store shared with the mutable variables
//! some transaction relates it to, and each `with begin():` block is a writer.
//!
//! **Reading a mutable variable: two constructs, and the difference is what these tests assert.** A
//! mutable variable read inside a `with begin():` block, a block that only reads included, is a
//! snapshot read at the place the engine gives that transaction in the commit order, and a reply it
//! feeds is keyed by the reading loop's item. Such a read has no assertable value unless the
//! program orders its transaction after the commits. `await_final(x)` is the **terminal** read:
//! `x`'s final committed value once every writer has drained, compiled to `StoreFinalRead`, and it
//! consumes `x`. The batch tests below read their result with `await_final`, which is what makes a
//! scalar-valued expected tile a *semantic* assertion.
//!
//! Translated from the prototype's transaction suite (its `txn x = e` introducer
//! is the `x: Cell(V) := e` annotation here).

use std::sync::PoisonError;
use std::time::Duration;

use bit_set::BitSet;
use cambra::ccl::Type;
use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program, render_errors};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{BaseType, ColumnValue, Extent, Predicate, TestDataSource, Tile, Value};
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::*;
use indoc::{formatdoc, indoc};

/// Assert `code` fails to compile with an error whose rendering contains
/// `needle` (pins the specific failure).
fn check_compile_error(code: &str, needle: &str) {
    let mut ctx = GlobalContext::default();
    let loaded = LoadedProgram::from_text("<transactional-test>", code);
    let err = match compile_program(&mut ctx, &loaded) {
        Ok(_) => panic!("expected a compile error containing {needle:?}; program compiled"),
        Err(e) => e,
    };
    let rendered = render_errors(&err, loaded.sources());
    assert!(
        rendered.contains(needle),
        "expected compile error to contain {needle:?}; got:\n{rendered}"
    );
}

// NOTE — **`await_final` pins when these reads happen, not the order the commits
// land in.** The read is semantic: it waits for completeness, so the value it reports
// is the store's last, not whichever one the scheduler happened to leave visible. It
// supplies no commit order, and these programs pin none either: a literal-list loop
// leaves the order to the engine's serialization
// (`drain_start`). The only context that pins commit order is a loop over a live
// external stream (a `DataSource`), where real arrival order is a denotational
// anchor. These transactions depend only on program start (no source arrival, no
// cross-transaction data dependence), and program start is a single event that
// imposes no order *among* the transactions it triggers — so the event model *defines*
// their commit order as mutually unordered, and the engine may serialize them any
// way, correct under all of them. That is the contract, not a defect; see
// `src/ccl/design/mutability.md` "Ordering and concurrency".
//
// So an expected value here is pinned exactly when the body is order-insensitive.
// Commutative draws (`pool := pool - r`) are: every serialization agrees, and the
// assertion is a real one. A body whose outcome differs per serialization has no
// single answer to assert, which is why `grant_deny_two_writers_single_commit`
// asserts a disjunction rather than a number.
#[rstest]
#[timeout(Duration::from_secs(10))]
// Single writer draws down a pool: 100 − 10 − 20 − 30 = 40.
#[case::counter(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [10, 20, 30]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    40
)]
// TODO(refined-txn-body): a transaction body writing a *refined* mutable variable
// (`pool: Cell({Int where _ >= 0})`) has no case here, blocked twice over.
//
// A `^+` write records its sum, so `pool := pool ^+ 1` types the written value
// `{Int | __elem == pool + 1}` — a predicate naming the mutable binder.
// `close_let_type` holds a `:=` definiens back from the closing discharge (a
// history denotes no value to substitute), so nothing eliminates the name and
// `check_scope_valid` reports a `ScopeViolation` on a well-typed program.
//
// A plain `-` write is the second: `pool := pool - r` under `if pool - r >= 0`
// types the written value `Int`, which does not entail `__elem >= 0`. Reading the
// guard as a refinement on its branch is path sensitivity, which the type system
// does not do.

// Two writers over one mutable variable: the operator serializes + retries, conserving the
// total: 100 − 30 − 40 = 30.
#[case::two_writers(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [30]:
            with begin():
                pool := pool - r
        for r in [40]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    30
)]
// Multi-statement body: a leading `let fee`, a guard, then the write. A: 100 − 33
// = 67; B: 67 ≥ 44 → 67 − 44 = 23.
#[case::multi_stmt(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [30]:
            with begin():
                fee = r // 10
                if pool >= r + fee:
                    pool := pool - r - fee
        for r in [40]:
            with begin():
                fee = r // 10
                if pool >= r + fee:
                    pool := pool - r - fee
        await_final(pool)
    "#},
    23
)]
// Computed (non-literal) init `sum([40,30,30]) = 100`, read from an acyclic init
// operator at tick 0; one writer draws 60 → 40.
#[case::computed_init(
    indoc! {r#"
        pool: Cell(Int) := sum([40, 30, 30])
        for r in [60]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    40
)]
// Writer source bound *after* the mutable variable declaration (`reqs` between `pool` and
// the loop). The mutable variable letrec is spliced below every source binding, so the
// writer's `Var(reqs)` is in scope — previously this crashed with an internal
// unrecognised-variable error. 100 − 10 − 20 − 30 = 40.
#[case::source_bound_after_store(
    indoc! {r#"
        pool: Cell(Int) := 100
        reqs = [10, 20, 30]
        for r in reqs:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    40
)]
// A single standalone transaction (no enclosing `for`): one commit over a
// synthesized singleton source: 100 − 10 = 90.
#[case::standalone_single(
    indoc! {r#"
        pool: Cell(Int) := 100
        with begin():
            pool := pool - 10
        await_final(pool)
    "#},
    90
)]
// Two standalone transactions in sequence: two commits on one clock → 70.
#[case::standalone_sequential(
    indoc! {r#"
        pool: Cell(Int) := 100
        with begin():
            pool := pool - 10
        with begin():
            pool := pool - 20
        await_final(pool)
    "#},
    70
)]
// A standalone transaction composes with loop-based ones on the shared mutable variable:
// 100 − 1 − 10 − 20 = 69.
#[case::standalone_then_loop(
    indoc! {r#"
        pool: Cell(Int) := 100
        with begin():
            pool := pool - 1
        for r in [10, 20]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    69
)]
// Two writers, each drawing several amounts, over one mutable variable. The operator
// serializes + retries across all four commits; subtraction conserves the
// total regardless of interleaving: 100 − 10 − 20 − 5 − 15 = 50.
#[case::multi_writer_contention(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [10, 20]:
            with begin():
                pool := pool - r
        for r in [5, 15]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    50
)]
// Three writers on one mutable variable compose the same as one: 100 − 10 − 20 − 30 = 40.
#[case::three_writers(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [10]:
            with begin():
                pool := pool - r
        for r in [20]:
            with begin():
                pool := pool - r
        for r in [30]:
            with begin():
                pool := pool - r
        await_final(pool)
    "#},
    40
)]
// Two writers contend for a pool too small for both draws: whichever the
// operator serializes first commits (pool → 40); the other re-reads 40, fails
// `40 >= 60`, and denies. Order-independent final: 40.
#[case::multi_writer_grant_deny(
    indoc! {r#"
        pool: Cell(Int) := 100
        for r in [60]:
            with begin():
                if pool >= r:
                    pool := pool - r
        for r in [60]:
            with begin():
                if pool >= r:
                    pool := pool - r
        await_final(pool)
    "#},
    40
)]
// Semantic change: the deny guard is no longer transaction-scoped. A spine
// (unconditional) write beside an `if` commits unconditionally (`commit = p ∨
// true → true`), so the spine write lands even when the guard is false. Here the
// spine `x := x + 1` commits (x → 101) though `if x > 1000` never fires — under
// the old transaction-scoped deny, a false guard would have denied the whole
// transaction and left x = 100.
#[case::spine_write_commits_beside_false_guard(
    indoc! {r#"
        x: Cell(Int) := 100
        with begin():
            x := x + 1
            if x > 1000:
                x := x + 10
        await_final(x)
    "#},
    101
)]
// A transaction per position of a product, whose positions are records.
#[case::over_a_product(
    indoc! {r#"
        t: Cell(Int) := 0
        for y in [a + b for a in [1] for b in [9, 19]]:
            with begin():
                t := t * 100 + y
        await_final(t)
    "#},
    1020
)]
// A tuple pattern binds inside a transaction block as it does anywhere.
#[case::a_tuple_pattern_in_the_block(
    indoc! {r#"
        t: Cell(Int) := 0
        with begin():
            a, b = (1, 2)
            t := a * 10 + b
        await_final(t)
    "#},
    12
)]
fn test_transactional_stores(#[case] code: &str, #[case] expected: i64) {
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// A binding whose value is a conditional, reading an earlier binding inside an arm. The
/// `if`/`else` compiles to a domain restrict, so the earlier binding travels into each arm
/// rather than being read at the writer's domain. One writer commits its positions in order.
#[test]
fn a_binding_read_inside_a_conditional_binding_s_arm() {
    let source = indoc! {r#"
        m: Cell(Int) := 0
        out = test_sink()
        for r in [1, 2, 3, 4]:
            with begin():
                a = r * 10
                b = (m + a if r > 2 else a)
                m := b
                out << b
    "#};
    check_sink(source, "[10, 20, 50, 90]");
}

/// A nested guard holding a partial op its enclosing guard protects. The commit gate and the
/// feed's fire path read the inner guard only where the outer one holds.
#[test]
fn a_nested_guard_is_evaluated_only_under_its_enclosing_guard() {
    let source = indoc! {r#"
        pool: Cell(Int) := 0
        out = test_sink()
        for i in [0, 1, 2, 3]:
            with begin():
                if i != 0:
                    if 10 // i > 3:
                        pool := pool + 1
                        out << pool
    "#};
    check_sink(source, "[1: 1, 2: 2]");
}

/// The value of an `if` or `match` whose branches write merges as a written variable does,
/// and the write commits only where its branch runs.
#[rstest]
#[case::if_value(indoc! {r#"
    pool: Cell(Int) := 100
    out = test_sink()
    for i in [1, 2, 3]:
        with begin():
            t = if i > 1:
                    pool := pool + i
                    pool * 2
                else:
                    0
            out << t
"#}, "[0, 204, 210]")]
#[case::match_value(indoc! {r#"
    pool: Cell(Int) := 0
    out = test_sink()
    for i in [1, 2, 3]:
        with begin():
            o = Option::some(i) if i != 2 else Option::none
            t = match o:
                    case Option::some(v):
                        pool := pool + v
                        v
                    case Option::none:
                        0
            out << t + pool
"#}, "[2, 1, 7]")]
fn a_writing_branch_value_merges_as_a_variable(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

/// A binding read by a `match` arm that ignores its payload. The arm is the input at
/// the positions tagged `none`, so the binding is read there only, not at every key.
#[test]
fn a_binding_read_inside_a_match_arm_that_ignores_its_payload() {
    let source = indoc! {r#"
        m: Cell(Int) := 0
        out = test_sink()
        for r in [1, 2, 3, 4]:
            with begin():
                a = r * 10
                o = Option::some(r)
                b = (match o: case Option::some(v): v + a case Option::none: a)
                m := b
                out << b
    "#};
    check_sink(source, "[11, 22, 33, 44]");
}

/// A fed value whose type reads the loop variable, `r ^+ a`. The transaction stores the row
/// outside the writer, where the loop variable is not bound, so the stored type keeps no
/// refinement that reads it.
#[test]
fn a_fed_value_refined_by_the_loop_variable() {
    let source = indoc! {r#"
        m: Cell(Int) := 0
        out = test_sink()
        for r in [1, 2, 3, 4]:
            with begin():
                a = r * 10
                b = r ^+ a
                m := b
                out << b
    "#};
    check_sink(source, "[11, 22, 33, 44]");
}

// ---------------------------------------------------------------------------
// Multiple variables in one transaction + read-your-writes (multi-key mutable variable)
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Both keys read at completion (`await_final(a)`, `await_final(b)`) — one
// consistent view of the finished mutable variable, with no dependence on where a sample
// would have landed. `a` and `b` update atomically each iteration: a := sum([1,2,3]) = 6, b := sum of
// squares = 14 → a*100 + b := 614.
#[case::multi_var(
    indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2, 3]:
            with begin():
                a := a + x
                b := b + x * x
        await_final(a) * 100 + await_final(b)
    "#},
    614
)]
// Cross-variable read: `b = b + a` reads `a`'s snapshot before `a = a + x`, so a
// runs 5,6,8 → b := 19, a ends 11 → 1119.
#[case::multi_var_cross_read(
    indoc! {r#"
        a: Cell(Int) := 5
        b: Cell(Int) := 0
        for x in [1, 2, 3]:
            with begin():
                b := b + a
                a := a + x
        await_final(a) * 100 + await_final(b)
    "#},
    1119
)]
// Read-your-writes across keys: `b = a` after `a = a + x` sees the new `a`. a:
// 0→1→3→6, b: 1,3,6 → final a=6, b=6 → 606.
#[case::read_your_writes_cross_key(
    indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2, 3]:
            with begin():
                a := a + x
                b := a
        await_final(a) * 100 + await_final(b)
    "#},
    606
)]
// Same key written twice: the second `a = a + 1` reads the first write's value.
// x=10: 0→10→11; x=20: 11→31→32 → 32.
#[case::read_your_writes_same_key(
    indoc! {r#"
        a: Cell(Int) := 0
        for x in [10, 20]:
            with begin():
                a := a + x
                a := a + 1
        await_final(a)
    "#},
    32
)]
// Read-only mutable variable key: `limit` is read in the guard but written nowhere. x=10
// commits (10 ≤ 25); 20/30 denied → total := 10.
#[case::multi_var_readonly_key(
    indoc! {r#"
        limit: Cell(Int) := 25
        total: Cell(Int) := 0
        for x in [10, 20, 30]:
            with begin():
                if total + x <= limit:
                    total := total + x
        await_final(total)
    "#},
    10
)]
// Two writers touching *disjoint* keys — no footprint overlap, so neither ever
// invalidates the other. `a` = 1+2 = 3, `b` = 10+20 = 30 → 3*100 + 30 = 330.
#[case::multi_writer_disjoint_keys(
    indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
        for y in [10, 20]:
            with begin():
                b := b + y
        await_final(a) * 100 + await_final(b)
    "#},
    330
)]
// Two writers with *overlapping* footprints: writer 1 writes {a, b}, writer 2
// writes {b, c}. The shared `b` forces serialization, but the sums are
// order-independent: a := 3, b := 1+2+10+20 = 33, c := 30 → 3*10000 + 33*100 + 30
// = 33330.
#[case::multi_writer_overlapping_keys(
    indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        c: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
                b := b + x
        for y in [10, 20]:
            with begin():
                b := b + y
                c := c + y
        await_final(a) * 10000 + await_final(b) * 100 + await_final(c)
    "#},
    33330
)]
// Three keys updated atomically per transaction, all read together under one
// snapshot: a := sum = 6, b := sum of squares = 14, c := count = 3 → 6*10000 +
// 14*100 + 3 = 61403.
#[case::read_three_vars_one_snapshot(
    indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        c: Cell(Int) := 0
        for x in [1, 2, 3]:
            with begin():
                a := a + x
                b := b + x * x
                c := c + 1
        await_final(a) * 10000 + await_final(b) * 100 + await_final(c)
    "#},
    61403
)]
fn test_multi_variable_transactions(#[case] code: &str, #[case] expected: i64) {
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

// ---------------------------------------------------------------------------
// Per-commit progress feeds (`out << e` *inside* the transaction)
// ---------------------------------------------------------------------------

/// A reply stream: `values` keyed by the positions of the items that replied. A feed inside
/// a `with begin():` block replies once per committed transaction, keyed by the item the
/// transaction ran for, so a denied transaction contributes no entry.
fn reply_stream(positions: &[u64], values: &[i64]) -> Tile {
    Tile::data_function(
        Tile::from_indices(positions.to_vec()),
        Box::new(Tile::Scalar(ColumnValue::ints(values.to_vec()))),
        Predicate::True,
        BitSet::new(),
    )
}

/// Drive a program whose result is an `await_final` read and return the `Value` it
/// settles on. A compound (tuple/record) mutable variable reads back boxed
/// (`Scalar(Record)`) or struct-of-arrays depending on the read path; both fold to
/// the same `Value` through `scalar_tile_to_column_value`, so this asserts on the
/// *value* rather than the (path-dependent) tile shape.
fn final_mut_var_value(code: &str) -> Value {
    tile_value(run_pipeline(code))
}

/// The one `Value` a final read's tile holds, whichever shape the read path gives it.
fn tile_value(tile: Tile) -> Value {
    use cambra::interpreter::tile_operators::scalar_tile_to_column_value;
    // A **keyed** mutable variable reads back as the collection it is, one key per row.
    // Fold it to the single map value the callers assert on, which is the shape-independence
    // this helper exists for.
    if let Tile::DataFunction {
        domain, codomain, ..
    } = &tile
    {
        let values = scalar_tile_to_column_value((**codomain).clone());
        return Value::Function(
            (0..domain.len())
                .map(|i| cambra::interpreter::FuncBinding {
                    input: domain.index_at(i),
                    output: values.index_at(i),
                })
                .collect(),
        );
    }
    let column = scalar_tile_to_column_value(tile);
    assert_eq!(
        column.len(),
        1,
        "a final mutable variable value is one value"
    );
    column.index_at(0)
}

// ---------------------------------------------------------------------------
// Compound (tuple / record) root cells
//
// A `Cell({Int, Int})` / `Cell({x: Int})` mutable variable holds one compound
// `Value`; the commit-store path already threads it (it decodes its seed through the same
// `seed_value` the induction path does, and materializes and opens at the value-Case
// decision merge). Enabling it needed only the tuple/record type annotation
// forms in `lower_type_annotation`.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Unconditional tuple mutable variable: (100,0) −10/+10 → (90,10) −20/+20 → (70,30).
#[case(indoc! {r#"
    p: Cell({Int, Int}) := (100, 0)
    for r in [10, 20]:
        with begin():
            p := (p.0 - r, p.1 + r)
    await_final(p)
"#}, make_tuple(&[Value::int(70), Value::int(30)]))]
// Conditional tuple write with a deny: r=60 commits (100≥60 → (40,60)); r=60 again
// denies (40≥60 false) → stays (40,60).
#[case(indoc! {r#"
    p: Cell({Int, Int}) := (100, 0)
    for r in [60, 60]:
        with begin():
            if p.0 >= r:
                p := (p.0 - r, p.1 + r)
    await_final(p)
"#}, make_tuple(&[Value::int(40), Value::int(60)]))]
// if/else both arms write a tuple: r=3 → r>2 arm → (3, 30).
#[case(indoc! {r#"
    p: Cell({Int, Int}) := (0, 0)
    for r in [1, 2, 3]:
        with begin():
            if r > 2:
                p := (r, r * 10)
            else:
                p := (r, r)
    await_final(p)
"#}, make_tuple(&[Value::int(3), Value::int(30)]))]
// Named record mutable variable.
#[case(indoc::indoc! {r#"

    p: Cell({x: Int, y: Int}) := (x=100, y=0)
    for r in [10, 20]:
        with begin():
            p := (x=p.x - r, y=p.y + r)
    await_final(p)"#}, make_record(&[("x", Value::int(70)), ("y", Value::int(30))]))]
// Mixed multi-key store: a scalar key `s` and a tuple key `p`, atomic per commit.
// s = 10+20 = 30; p = (70, 30); both read at completion.
#[case(indoc! {r#"
    s: Cell(Int) := 0
    p: Cell({Int, Int}) := (100, 0)
    for r in [10, 20]:
        with begin():
            s := s + r
            p := (p.0 - r, p.1 + r)
    (await_final(s), await_final(p))
"#}, make_tuple(&[Value::int(30), make_tuple(&[Value::int(70), Value::int(30)])]))]
fn test_compound_txn_mut_var(#[case] code: &str, #[case] expected: Value) {
    assert_eq!(final_mut_var_value(code), expected);
}

/// A value whose declared type holds a sum enters that sum through `box` wherever the sum sits:
/// a record field or a tuple component, of a seed written as a literal or bound first, or of a
/// write (`mut_elim::view_values_at_value_type`).
///
/// Every map here holds two keys. A one-key map, whose key domain carries a second refinement, is
/// [`a_one_key_map_inside_a_product`].
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::record_seed(
    indoc! {r#"
        s: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1), ("y", 2)])))
        n: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                n := n + s.a
        await_final(n)
    "#},
    15
)]
#[case::tuple_seed(
    indoc! {r#"
        s: Cell({Int, Map(String, Int)}) := (5, box(map([("x", 1), ("y", 2)])))
        n: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                n := n + s.0
        await_final(n)
    "#},
    15
)]
#[case::bound_record_seed(
    indoc! {r#"
        init = (a=5, b=box(map([("x", 1), ("y", 2)])))
        s: Cell({a: Int, b: Map(String, Int)}) := init
        n: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                n := n + s.a
        await_final(n)
    "#},
    15
)]
#[case::record_write(
    indoc! {r#"
        s: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1), ("y", 2)])))
        for r in [1, 2, 3]:
            with begin():
                s := (a=s.a + 1, b=box(map([("z", 3), ("w", 4)])))
        await_final(s).a
    "#},
    8
)]
fn a_sum_inside_a_product_enters_its_declared_sum(#[case] code: &str, #[case] expected: i64) {
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![expected])));
}

/// The same shape over a **one-key** map. Its key domain keeps the literal's singleton
/// refinement beside the membership one: `{String | __elem == "x", __elem ▷ (([("x", 1)] ≫ .0) ▷
/// collection_contains)}`. `box_intro` shares one variable between its parameter's domain and its
/// sum's sole candidate (`src/ccl/infer/schemes.rs`), and compaction reads both as invariant
/// positions, so the two spell the one domain. A map of two or more keys joins its key types to
/// the bare `String`, which would leave a disagreement between the two unobservable.
#[test]
fn a_one_key_map_inside_a_product() {
    check_tile(
        indoc! {r#"
            s: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1)])))
            for r in [1, 2, 3]:
                with begin():
                    s := (a=s.a + 1, b=box(map([("z", 3)])))
            await_final(s).a
        "#},
        Tile::Scalar(ColumnValue::ints(vec![8])),
    );
}

/// A whole-variable write of a boxed collection enters the variable's declared sum, as its
/// seed does.
#[test]
fn a_boxed_write_enters_its_declared_sum() {
    assert_eq!(
        final_mut_var_value(indoc! {r#"
            m: Cell(Map(String, Int)) := box(map([("x", 1)]))
            for r in [1, 2, 3]:
                with begin():
                    m := box(map([("z", 3)]))
            await_final(m)
        "#}),
        Value::Function(vec![cambra::interpreter::FuncBinding {
            input: Value::String("z".into()),
            output: Value::int(3),
        }]),
    );
}

/// A field projected off a tuple root cell's completion read.
#[test]
fn test_compound_txn_mut_var_field() {
    assert_eq!(
        final_mut_var_value(indoc! {r#"
                p: Cell({Int, Int}) := (100, 0)
                for r in [10, 20]:
                    with begin():
                        p := (p.0 - r, p.1 + r)
                await_final(p).0
            "#}),
        Value::int(70),
    );
}

/// `out << pool` *inside* the transaction reports each transaction's committed
/// (read-your-writes) value: `pool - r` after the write — 90, 70, 40 for items 0, 1, 2. The
/// feed rides the writer decision as a `to_out` tap, committed atomically with the mutable
/// variable write and keyed by the item. Contrast `await_final(pool)` (one scalar, the
/// completed 40) and a block that only reads, `with begin(): out << pool`, which reads at its
/// own place in the commit order.
#[test]
fn progress_feed_inside_tx() {
    check_tile(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10, 20, 30]:
                with begin():
                    pool := pool - r
                    out << pool
            out
        "#},
        reply_stream(&[0, 1, 2], &[90, 70, 40]),
    );
}

/// A reply fed inside a block over a concatenated source is keyed by the item it answers, a
/// position of the concatenation. The tap keeps the tagged position from the original proposal.
#[test]
fn a_reply_over_a_concatenation_is_keyed_by_its_item() {
    check_sink(
        indoc! {r#"
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20] ++ [30]:
                with begin():
                    pool := pool - r
                    out << r
        "#},
        "[`0(0): 10, `0(1): 20, `1(0): 30]",
    );
}

/// A denied transaction contributes no reply — the feed tap rides `commit`, so
/// the engine appends nothing for a `commit: false` decision. 70 commits (pool →
/// 30, reply 30); 50 fails `30 >= 50` → deny. So `out` is [30] at item 0 alone.
///
/// The reply is keyed by the item it answers, so its key has the loop's position type.
#[test]
fn progress_feed_grant_deny() {
    let mut ctx = GlobalContext::default();
    let (ast, tile) = run_pipeline_with_ctx(
        &mut ctx,
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [70, 50]:
                with begin():
                    if pool >= r:
                        pool := pool - r
                        out << pool
            out
        "#},
    );
    assert_eq!(ast.ty.to_string(), "(0..2 ⤇ Int)");
    assert_eq!(tile, reply_stream(&[0], &[30]));
}

/// Replies from two `with begin():` sites join into one channel whose arms are each keyed by
/// their own site's items: the loop's positions, and the standalone block's singleton.
#[test]
fn reply_union_over_two_sites_is_keyed_by_item() {
    let mut ctx = GlobalContext::default();
    let (ast, _) = run_pipeline_with_ctx(
        &mut ctx,
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10, 20]:
                with begin():
                    if pool >= r:
                        pool := pool - r
                        out << pool
            with begin():
                pool := pool - 5
                out << pool
            out
        "#},
    );
    assert_eq!(
        ast.ty.to_string(),
        "({`out<<{0..2} | `out<<#1{0..1}} ⤇ Int)"
    );
}

// ---------------------------------------------------------------------------
// Value types: a root cell holds any base value, not just int
// ---------------------------------------------------------------------------

/// A `bool`-valued root cell: both writers set `flag = True`, so the
/// completion read reports `True`.
#[test]
fn bool_valued_store() {
    check_tile(
        indoc! {r#"
            flag: Cell(Bool) := False
            for x in [1, 2]:
                with begin():
                    flag := True
            await_final(flag)
        "#},
        Tile::Scalar(ColumnValue::Bools(vec![true; 1])),
    );
}

/// A `str`-valued root cell: the final commit sets `name = "bob"`.
#[test]
fn string_valued_store() {
    check_tile(
        indoc! {r#"
            name: Cell(String) := "init"
            for x in [1, 2]:
                with begin():
                    name := "bob"
            await_final(name)
        "#},
        Tile::Scalar(ColumnValue::Strings(vec![SmolStr::new("bob")])),
    );
}

// ---------------------------------------------------------------------------
// Multiple reply feeds from one transaction
// ---------------------------------------------------------------------------

/// One writer feeds *two* distinct reply streams inside the same transaction; the
/// program returns both as a tuple. Each rides the writer decision as its own
/// `__to_<defer>` tap and is read back keyed by item: `a` = 1,3,6 and `b` (sum
/// of squares) = 1,5,14 over items 0,1,2.
///
/// The tuple is a value, so each component is a materialized collection keyed by
/// item rather than one collection of pairs. The two feeds have their own
/// domains, and a pair of collections is not a collection of pairs.
#[test]
fn two_reply_feeds_one_transaction() {
    check_collection_tile(
        indoc! {r#"
            outa: Feed(_)
            outb: Feed(_)
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    a := a + x
                    b := b + x * x
                    outa << a
                    outb << b
            (outa, outb)
        "#},
        // A pair of collections, each keeping its own item domain — not one
        // collection of pairs, which is what zipping the two would have made.
        Tile::tuple(vec![
            Tile::data_function(
                Tile::from_indices(vec![0, 1, 2]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 3, 6]))),
                Predicate::True,
                BitSet::new(),
            ),
            Tile::data_function(
                Tile::from_indices(vec![0, 1, 2]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 5, 14]))),
                Predicate::True,
                BitSet::new(),
            ),
        ]),
    );
}

/// A reply feed under **one arm of cross-key routing**: the feed `out << x` sits
/// inside `if x >= 2` (which writes `a`), while the `else` writes `b`. Both arms
/// write, so *every* iteration commits — but the feed must fire only on its own
/// route (`x >= 2`), not on the sibling `else` route's commit. The tap carries a
/// `__fire` gate the engine honors, so over `[1, 2, 3]` (items 0, 1, 2)
/// `out` receives 2 and 3 (items 1, 2) — not a value at item 0. (Without the
/// gate the tap would over-fire on every commit.)
#[test]
fn reply_feed_under_one_route_does_not_overfire() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            out: Feed(_)
            for x in [1, 2, 3]:
                with begin():
                    if x >= 2:
                        a := a + x
                        out << x
                    else:
                        b := b + x
            out
        "#},
        Tile::data_function(
            Tile::from_indices(vec![1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// **Both arms feed** in a *committing* transaction: each arm writes the mutable variable `a`
/// and replies on `out`. Both taps ride the same commit but must fire only on
/// their own route — each carries its own `__fire` gate. x=1 → else (a += 100,
/// out << 0); x=2 → if (a += 2, out << 2); x=3 → if (a += 3, out << 3). Every
/// position commits (both arms write), so `out` is [0, 2, 3] keyed by item.
#[test]
fn both_arms_feed_in_committing_transaction() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            out: Feed(_)
            for x in [1, 2, 3]:
                with begin():
                    if x >= 2:
                        a := a + x
                        out << x
                    else:
                        a := a + 100
                        out << 0
            out
        "#},
        // Both taps fan out into a tagged-union channel (each fires on its own
        // route): arm `out<<` is the `if` arm (x=2,3 → 2,3), arm `out<<#1` the
        // `else` (x=1 → 0). Same union shape as the read-only both-arms reply, over the
        // feed indexing of a committing transaction (cf. `reply_feed_under_one_route`).
        Tile::data_function(
            channel_union(
                &["out<<", "out<<#1"],
                &[0, 0, 1],
                vec![Tile::from_indices(vec![1, 2]), Tile::from_indices(vec![0])],
            ),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3, 0]))),
            channel_predicate(&["out<<", "out<<#1"]),
            BitSet::new(),
        ),
    );
}

/// **Read-your-writes of a conditionally-written key, after the `Case`.** The
/// spine feed `out << a` reads `a`'s post-`Case` value: the written value on the
/// guard path, the carry (prior committed value) on the deny path. `a := a + 10`
/// under `if x >= 2`, then `out << a`. x=1 → deny → a carries 0 → out 0; x=2 →
/// a = 10 → out 10; x=3 → a = 20 → out 20. The spine feed commits every position.
#[test]
fn ryw_of_conditionally_written_key_after_case() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            out: Feed(_)
            for x in [1, 2, 3]:
                with begin():
                    if x >= 2:
                        a := a + 10
                    out << a
            out
        "#},
        Tile::data_function(
            Tile::from_indices(vec![0, 1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 10, 20]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A **conditional feed in a `with begin():` block that only reads** — a conditional
/// reply that reads a mutable variable (`if r > 1: resp << pool`). The transaction writes no
/// mutable variable, and its reply tap fires on the guard's path. `pool` is never written, so
/// every snapshot holds its init (100), replied at the guard-passing positions (r = 2, 3 →
/// domain 1, 2).
#[test]
fn conditional_reply_in_readonly_transaction() {
    check_tile(
        indoc! {r#"
            resp: Feed(_)
            pool: Cell(Int) := 100
            for r in [1, 2, 3]:
                with begin():
                    if r > 1:
                        resp << pool
            resp
        "#},
        Tile::data_function(
            Tile::from_indices(vec![1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 100]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// An `if/else` conditional reply in a read-only transaction: both arms
/// feed, so the fan-out refines the source on each arm (the `else` with predicate
/// `¬(r > 1)`) — the read-only-transaction counterpart of the pure-feed `if/else`
/// fan-out. As a function: r=1 → 0 (else), r=2 → 2, r=3 → 3 (both variants).
#[test]
fn conditional_if_else_reply_in_readonly_transaction() {
    check_tile(
        indoc! {r#"
            resp: Feed(_)
            pool := 100
            for r in [1, 2, 3]:
                with begin():
                    if r > 1:
                        resp << r
                    else:
                        resp << 0
            resp
        "#},
        Tile::data_function(
            channel_union(
                &["resp<<", "resp<<#1"],
                &[0, 0, 1],
                vec![Tile::from_indices(vec![1, 2]), Tile::from_indices(vec![0])],
            ),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![2, 3, 0]))),
            channel_predicate(&["resp<<", "resp<<#1"]),
            BitSet::new(),
        ),
    );
}

// ---------------------------------------------------------------------------
// Multiple writers feeding one defer
// ---------------------------------------------------------------------------

/// Assert a per-commit reply stream is *some* valid serialization of a pool
/// drawdown: one reply per commit, and — since all draws are positive so the
/// pool strictly decreases with each commit — the reply values sorted
/// descending are the running pool, whose successive decrements from `initial`
/// are a permutation of `draws`. This is order-independent: the round-robin
/// commit drain may serialize the (conflicting) draws in any order, so the exact
/// value at each tick is schedule-dependent, but every draw commits exactly once
/// and the pool is conserved.
fn assert_drawdown_replies(tile: &Tile, initial: i64, draws: &[i64]) {
    let Tile::DataFunction { codomain, .. } = tile else {
        panic!("expected a Function reply stream, got {tile:?}");
    };
    let Tile::Scalar(ColumnValue::Ints(vals)) = codomain.as_ref() else {
        panic!("expected an Ints reply codomain, got {codomain:?}");
    };
    assert_eq!(vals.len(), draws.len(), "one reply per committed draw");
    let mut sorted = vals.as_small().unwrap().to_vec();
    sorted.sort_unstable_by(|a, b| b.cmp(a)); // descending = running pool in commit order
    let mut decrements = Vec::with_capacity(sorted.len());
    let mut prev = initial;
    for v in &sorted {
        decrements.push(prev - v);
        prev = *v;
    }
    decrements.sort_unstable();
    let mut expected = draws.to_vec();
    expected.sort_unstable();
    assert_eq!(
        decrements, expected,
        "each draw committed exactly once (any serialization); replies {vals:?}"
    );
}

/// Two writers both feed `out` (the reply of each transaction's committed
/// value). Each writer's reply appears at its own item, unioned across
/// the two sites. The two draws conflict on the pool, so
/// the round-robin drain may serialize them either way — asserted as a valid
/// drawdown rather than a fixed per-tick stream.
#[test]
fn multi_writer_single_defer_feed() {
    // Two writers each reply their committed pool value. They conflict on `pool`,
    // so the round-robin drain may serialize them in either order — the per-tick
    // values are schedule-dependent, but both draws commit exactly once and the
    // pool is conserved (final 70).
    let tile = run_pipeline(indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
                    out << pool
            for r in [20]:
                with begin():
                    pool := pool - r
                    out << pool
            out
        "#});
    assert_drawdown_replies(&tile, 100, &[10, 20]);
}

/// Three writers feeding one defer: one reply per commit at its own tick,
/// unioned across the three sites (any serialization — see the two-writer case).
#[test]
fn three_writers_single_defer_feed() {
    // Three writers, one reply per commit. Order is schedule-dependent (they
    // conflict on `pool`); the invariant is one commit per draw and conservation
    // (final 40 = 100 − 10 − 20 − 30).
    let tile = run_pipeline(indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
                    out << pool
            for r in [20]:
                with begin():
                    pool := pool - r
                    out << pool
            for r in [30]:
                with begin():
                    pool := pool - r
                    out << pool
            out
        "#});
    assert_drawdown_replies(&tile, 100, &[10, 20, 30]);
}

/// Two conflicting guarded draws (70 and 50) from a pool of 100. Whichever the
/// round-robin drain serializes first commits; the other then reads the reduced
/// pool and denies (100−70=30 < 50, and 100−50=50 < 70). So exactly one commits
/// and the final pool is 30 or 50 — schedule-dependent but always a single
/// valid, non-negative outcome. (A fixed declaration-order engine always gave
/// 30; under round-robin fairness either serialization is admissible.)
/// `await_final` is what makes the read report a *settled* value rather than
/// whichever position the scheduler left visible — but it supplies no commit order,
/// which is why the assertion is a disjunction and not a number.
#[test]
fn grant_deny_two_writers_single_commit() {
    let tile = run_pipeline(indoc! {r#"
            pool: Cell(Int) := 100
            for r in [70]:
                with begin():
                    if pool >= r:
                        pool := pool - r
            for r in [50]:
                with begin():
                    if pool >= r:
                        pool := pool - r
            await_final(pool)
        "#});
    let Tile::Scalar(ColumnValue::Ints(vals)) = &tile else {
        panic!("expected a scalar final value, got {tile:?}");
    };
    let vals = vals.as_small().unwrap();
    assert_eq!(vals.len(), 1, "one final value");
    assert!(
        vals[0] == 30 || vals[0] == 50,
        "exactly one draw committed; pool = {}",
        vals[0]
    );
}

// Two writers each draw ten times from one pool. Both can read the same snapshot, so
// a rejected proposal is released and its item retries at the next snapshot. Every draw
// commits once, leaving the pool at 980.
#[test]
fn sustained_contention_conserves_pool() {
    let ones = "[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]";
    let code = formatdoc! {"
        pool: Cell(Int) := 1000
        for r in {ones}:
            with begin():
                pool := pool - r
        for r in {ones}:
            with begin():
                pool := pool - r
        await_final(pool)
    "};
    check_tile(&code, Tile::Scalar(ColumnValue::ints(vec![980])));
}

/// A writer whose unfired arm carries a key does not overwrite another writer's commit to
/// that key.
///
/// Each carrying writer's decision writes `b` and its own counter on every route: `b := 0`
/// never fires, so each commit writes `b` back at the snapshot value. That carry is sound only
/// because `collect_footprint` puts every key written inside an `if` arm into the read set,
/// so a carry whose snapshot an increment of `b` has since passed goes stale and retries.
/// Without the read, a carry committing after an increment from an older snapshot overwrites
/// it, and `b` finishes below 10.
///
/// Within one pull the commit drain serializes writers in index order from a rotating start,
/// and each writer's proposal is built against the frontier from before the pull. A carry
/// overwrites an increment only when it drains after one, so the incrementing writer comes
/// before both carrying ones: in each round it commits first, and the carries that follow
/// propose from the snapshot before it.
#[test]
fn an_unfired_arm_carries_its_key_past_a_concurrent_write() {
    let xs = "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]";
    let carry = |counter: &str| {
        formatdoc! {"
            for x in {xs}:
                with begin():
                    if x > 100:
                        b := 0
                    else:
                        {counter} := {counter} + x
        "}
    };
    let (carry_a, carry_c) = (carry("a"), carry("c"));
    let code = formatdoc! {"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        c: Cell(Int) := 0
        for r in {xs}:
            with begin():
                b := b + 1
        {carry_a}\
        {carry_c}\
        (await_final(a), await_final(b), await_final(c))
    "};
    let Tile::Record { fields, .. } = run_pipeline(&code) else {
        panic!("expected a record of the three final reads")
    };
    assert_eq!(
        fields.get("_1"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![10]))),
        "every increment of `b` survives the carrying writers' commits"
    );
    for counter in ["_0", "_2"] {
        assert_eq!(
            fields.get(counter),
            Some(&Tile::Scalar(ColumnValue::ints(vec![55])))
        );
    }
}

/// Two writer sites writing distinct keys of one map both land.
///
/// `keyed_writes_at_distinct_keys_compose_across_transactions` covers one site, whose
/// transactions never overlap. Here the sites run concurrently, and each `m[k] := v` commits
/// the whole collection as `m := insert(m, k, v)`. Every key lands only because each write
/// reads `m` and goes stale when the other site commits after its snapshot. A footprint
/// narrowed to the written key loses the keys the other site committed in between.
#[test]
fn keyed_writes_from_two_sites_at_distinct_keys_both_land() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 0)]))
        for x in [1, 2, 3, 4, 5]:
            with begin():
                m[x] := x
        for y in [6, 7, 8, 9, 10]:
            with begin():
                m[y] := y
        await_final(m)
    "#});
    assert_eq!(
        map_entries_int(&value),
        (0..=10).map(|k| (k, k)).collect::<Vec<_>>()
    );
}

// ---------------------------------------------------------------------------
// A loop of transactions over a feed
//
// One loop feeds a `Feed` and a second loop runs a transaction per element of it. The
// consumer's store reads the feed's channel, and a channel declared next to it can read the
// consumer's store, as the `stdout` a later `await_final` writes to does, so channelization
// binds each channel at its own first reader rather than the whole cluster at the first.
// ---------------------------------------------------------------------------

/// Transactions over a feed write a cell that `await_final` reads, whether the feed is filled by
/// a loop over a literal, by transactions, or copied into a list first, in the default realm or
/// a named one, and through two stages of feeds. The sink `out` is declared beside the feed, and
/// its channel reads the store of the loop that consumes the feed.
#[rstest]
#[case::fed_from_a_literal_loop(
    indoc! {r#"
        out = test_sink()
        mirror: Cell(Int) := 0
        changes: Feed(Int)
        for x in [1, 2, 3]:
            changes << x
        for c in changes:
            with begin():
                mirror += c
        out << await_final(mirror)
    "#},
    6
)]
#[case::fed_from_transactions(
    indoc! {r#"
        src: Cell(Int) := 0
        out = test_sink()
        mirror: Cell(Int) := 0
        changes: Feed(Int)
        for x in [1, 2, 3]:
            with begin():
                src += x
                changes << x
        for c in changes:
            with begin():
                mirror += c * 10
        out << await_final(src) + await_final(mirror)
    "#},
    66
)]
#[case::copied_into_a_list(
    indoc! {r#"
        out = test_sink()
        mirror: Cell(Int) := 0
        changes: Feed(Int)
        for x in [1, 2, 3]:
            changes << x
        saved = [c for c in changes]
        for c in saved:
            with begin():
                mirror += c
        out << await_final(mirror)
    "#},
    6
)]
#[case::in_a_named_realm(
    indoc! {r#"
        import std::txn
        type Analytics = {}
        instance txn::Realm(Analytics)
        out = test_sink()
        src: Cell(Int) := 0
        mirror: Cell(Int, Analytics) := 0
        changes: Feed(Int)
        for x in [1, 2, 3]:
            with begin():
                src += x
                changes << x
        for c in changes:
            with begin(Analytics):
                mirror += c * 10
        out << await_final(src) + await_final(mirror)
    "#},
    66
)]
#[case::two_stages(
    indoc! {r#"
        out = test_sink()
        src: Cell(Int) := 0
        mid: Cell(Int) := 0
        last: Cell(Int) := 0
        first: Feed(Int)
        second: Feed(Int)
        for x in [1, 2, 3]:
            with begin():
                src += x
                first << x
        for a in first:
            with begin():
                mid += a
                second << a * 10
        for b in second:
            with begin():
                last += b
        out << await_final(src) * 10000 + await_final(mid) * 100 + await_final(last)
    "#},
    60660
)]
fn transactions_over_a_feed(#[case] code: &str, #[case] expected: i64) {
    check_sink(code, &format!("[(): {expected}]"));
}

/// A transaction over a feed that itself feeds rides its reply on its commit, keyed by the
/// consumed feed's positions.
#[test]
fn a_transaction_over_a_feed_feeds_on_its_commit() {
    let source = indoc! {r#"
        total: Cell(Int) := 0
        out = test_sink()
        changes: Feed(Int)
        for x in [1, 2, 3]:
            changes << x
        for c in changes:
            with begin():
                total += c
                out << c * 100
    "#};
    check_sink(source, "[100, 200, 300]");
}

/// **A feed carries no commit order.** The consumer's transactions commit in an order the engine
/// picks (`docs/chl-spec.md`, "8.5 Ordering and concurrency": commit order is not position order),
/// and the feed's elements are keyed by the feeding loop's positions under each feeding site, not
/// by the commits that sent them. So a consumer that installs each element (`mirror := c`) may
/// finish on an element that is not the producer's last commit: the engine applies one site's
/// elements before the other's, and here leaves `mirror` at 1 while `src` ends at 3. Both are
/// serializations the language allows. The producer's `if` and `else` feed the same value: the two
/// branches exist to make two feeding sites.
///
/// A consumer that depends on the producer's commit order carries it in the element: the
/// producer feeds a counter it reads in its transaction, and the consumer keeps the element of the
/// highest rank, which every serialization agrees on.
#[rstest]
#[case::installs_each_element(
    indoc! {r#"
        src: Cell(Int) := 0
        mirror: Cell(Int) := 0
        changes: Feed(Int)
        for x in [1, 2]:
            with begin():
                src += x
                if x == 2:
                    changes << src
                else:
                    changes << src
        for c in changes:
            with begin():
                mirror := c
        await_final(src) * 10 + await_final(mirror)
    "#},
    &[31, 33]
)]
#[case::keeps_the_highest_commit_rank(
    indoc! {r#"
        src: Cell(Int) := 0
        rank: Cell(Int) := 0
        mirror: Cell(Int) := 0
        applied: Cell(Int) := 0
        changes: Feed({value: Int, rank: Int})
        for x in [1, 2]:
            with begin():
                src += x
                rank += 1
                if x == 2:
                    changes << (value=src, rank=rank)
                else:
                    changes << (value=src, rank=rank)
        for c in changes:
            with begin():
                if c.rank > applied:
                    applied := c.rank
                    mirror := c.value
        await_final(src) * 10 + await_final(mirror)
    "#},
    &[33]
)]
fn a_feed_carries_no_commit_order(#[case] code: &str, #[case] allowed: &[i64]) {
    let Tile::Scalar(ColumnValue::Ints(values)) = run_pipeline(code) else {
        panic!("expected one Int");
    };
    let value = values.as_small().unwrap()[0];
    assert!(
        allowed.contains(&value),
        "{value} is not among the serializations {allowed:?}"
    );
}

// ---------------------------------------------------------------------------
// `await_final`: the terminal read
//
// The cases above use it as their result, so its ordinary path is covered
// throughout. What is pinned here is what makes it a different read from a
// transaction's snapshot read, and the rules that make "final" well-defined.
// ---------------------------------------------------------------------------

/// **The point of the primitive.** The same mutable variable, read both ways in one program:
/// a block that only reads it reads at its own place in the commit order, and
/// `await_final` reports the completed value.
///
/// Only the completion read's value is asserted. The block's read is asserted to be
/// *present* and not to be anything in particular — that is the difference between the
/// two constructs, and pinning its number would pin whichever place the engine gave it.
#[test]
fn await_final_and_a_snapshot_read_the_same_mut_var() {
    let code = indoc! {r#"
        out: Feed(_)
        pool: Cell(Int) := 100
        for r in [10, 20]:
            with begin():
                pool := pool - r
        with begin():
            out << pool
        (sum(out), await_final(pool))
    "#};
    let Tile::Record { fields, .. } = run_pipeline(code) else {
        panic!("expected a record of both reads")
    };
    // 100 − 10 − 20 = 70, and it is the *completed* value, not a sample of it.
    assert_eq!(
        fields.get("_1"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![70])))
    );
    assert!(
        fields.get("_0").is_some_and(|t| !t.is_empty()),
        "the block's read replies"
    );
}

/// A completeness read stays one **inside a reading loop**. Broadcast over a
/// two-element loop, `await_final(pool)` is the same settled 70 at both positions: the
/// loop indexes the broadcast, not the mutable variable.
#[test]
fn await_final_broadcast_over_a_reading_loop_stays_final() {
    check_tile(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10, 20]:
                with begin():
                    pool := pool - r
            for q in [1, 2]:
                out << await_final(pool) + q
            out
        "#},
        reply_stream(&[0, 1], &[71, 72]),
    );
}

/// A **bound** await, read inside a feed loop. `channelize` closes the channel over the
/// bindings its contribution names, so `let f = ⟨read⟩` is copied in directly above the
/// broadcast, and `f` stays the completed 90 at both positions.
#[test]
fn await_final_bound_then_read_in_a_feed_loop_stays_final() {
    check_tile(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
            f = await_final(pool)
            for q in [1, 2]:
                out << f + q
            out
        "#},
        reply_stream(&[0, 1], &[91, 92]),
    );
}

/// Bound to a name and used downstream: the await need not be the program's tail.
/// The letrec splice moves above the `let` that reads the history binding, which is
/// what keeps `hist_pool` in scope there.
#[test]
fn await_final_bound_then_computed_with() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10, 20, 30]:
                with begin():
                    pool := pool - r
            final = await_final(pool)
            final * 2
        "#},
        Tile::Scalar(ColumnValue::ints(vec![80])),
    );
}

/// A refined operation over `await_final`: its result type reads the awaited value, so that
/// value is bound opaquely and the type names the binder rather than the mutable variable.
#[rstest]
#[case::inline("await_final(a) ^+ 1")]
#[case::named("final = await_final(a)\nfinal ^+ 1")]
fn refined_op_over_await_final(#[case] tail: &str) {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a ^+ x
    "#};
    check_tile(
        &format!("{code}{tail}\n"),
        Tile::Scalar(ColumnValue::ints(vec![4])),
    );
}

/// Every transaction denies, so nothing is ever committed and the final value is
/// the seed — `final_or_default`'s default, which is what the CHL spec means by
/// "or the initializer if it was never committed".
#[test]
fn await_final_of_an_all_deny_history_is_the_seed() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 5
            for r in [10, 20]:
                with begin():
                    if pool >= r:
                        pool := pool - r
            await_final(pool)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![5])),
    );
}

/// A mutable variable **no writer touches** has no commit history at all, so its final
/// value is statically its seed. Distinct from the all-deny case above: there a
/// commit store exists and reports nothing, here there is no store to build.
#[test]
fn await_final_of_a_writer_free_mut_var_is_the_seed() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 100
            await_final(pool)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![100])),
    );
}

/// A writer-free mutable variable **alongside** writers: `spare` is a key of no site, so it
/// gets no history binding even though a commit store is built for `pool`. Its await
/// resolves to its seed, and `pool`'s to the store's final — the two paths in one
/// program. 100 − 10 = 90, then `90 * 100 + 7`.
#[test]
fn await_final_mixes_a_writer_free_mut_var_with_a_written_one() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 100
            spare: Cell(Int) := 7
            for r in [10]:
                with begin():
                    pool := pool - r
            await_final(pool) * 100 + await_final(spare)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![9007])),
    );
}

/// A later block that **writes the awaited mutable variable** extends a history the
/// await already reduced. This is the linearity rule reaching a `MutWrite` target, not a
/// blanket ban on blocks after an await — see
/// `await_final_permits_a_later_block_on_another_mut_var` for the shape that is fine.
#[test]
fn write_to_awaited_mut_var_in_a_later_block_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
            f = await_final(pool)
            for r in [1]:
                with begin():
                    pool := pool - r
            f
        "#},
        "unreferenceable after `await_final(pool)`",
    );
}

/// A later block that **reads** the awaited mutable variable is the same violation reaching a
/// `Var` in the writer body.
#[test]
fn read_of_awaited_mut_var_in_a_later_block_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
            f = await_final(a)
            for r in [1]:
                with begin():
                    b := b + a
            f
        "#},
        "unreferenceable after `await_final(a)`",
    );
}

/// **A block after an await is otherwise fine.** It writes another mutable variable, so
/// it touches nothing the await consumed; it joins the same store, which the
/// await was always going to wait for. `a` = 100 - 10 = 90, `b` = 5 -> 9005.
#[test]
fn await_final_permits_a_later_block_on_another_mut_var() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
            fa = await_final(a)
            for r in [5]:
                with begin():
                    b := b + r
            fa * 100 + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![9005])),
    );
}

/// A writer's iteration source bound **after** an await, which the splice has to keep
/// above the letrec while the await's read rides below it. `b` = 1 + 2 = 3 -> 9003.
#[test]
fn await_final_permits_a_later_writer_source_binding() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
            fa = await_final(a)
            reqs = [1, 2]
            for r in reqs:
                with begin():
                    b := b + r
            fa * 100 + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![9003])),
    );
}

/// An **induction** accumulator seeded from an await: a different recurrence, so there
/// is no cycle. 100 - 10 - 20 = 70, then 70 + 1 + 2 = 73.
#[test]
fn induction_accumulator_seeded_from_an_await() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10, 20]:
                with begin():
                    pool := pool - r
            x := await_final(pool)
            for i in [1, 2]:
                x := x + i
            x
        "#},
        Tile::Scalar(ColumnValue::ints(vec![73])),
    );
}

/// The await **consumes** the mutable variable, which is what closes its writer set and so
/// makes "final" a fixed value. A second await is a reference to a consumed
/// mutable variable.
#[test]
fn awaiting_a_mut_var_twice_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
            await_final(pool) + await_final(pool)
        "#},
        "unreferenceable after `await_final(pool)`",
    );
}

/// Consumption also covers a **borrowed argument**, the one mutable variable mention
/// lowering's read gate lets through (a `Mut`-typed argument is a bare `Var` by rule).
/// Inlining beta-reduces it into the callee body, where it becomes the write the
/// occurrence check finds — which is why that check runs post-inline.
#[test]
fn borrow_after_await_final_rejected() {
    check_compile_error(
        indoc! {r#"
            def draw(p: Mut(Int), amt: Int):
                p := p - amt

            pool: Cell(Int) := 100
            with begin():
                draw(&pool, 10)
            f = await_final(pool)
            with begin():
                draw(&pool, 20)
            f
        "#},
        "unreferenceable after `await_final(pool)`",
    );
}

/// Inside a `with begin():` block, the await would wait on the very history that transaction
/// extends. A transaction's mutable variable read is the bare snapshot, and that is its only
/// read.
#[test]
fn await_final_inside_a_block_rejected() {
    check_compile_error(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - r
            with begin():
                out << await_final(pool)
            out
        "#},
        "would wait on the commit history that transaction extends",
    );
}

/// An induction accumulator has no commit history — its final value is read by
/// naming it after its loop, which is the trailing induction read.
#[test]
fn await_final_of_an_induction_accumulator_rejected() {
    check_compile_error(
        indoc! {r#"
            x := 0
            for i in [1, 2, 3]:
                x := x + i
            await_final(x)
        "#},
        "is not declared as a root cell",
    );
}

/// `@LoadFrom` names a mutable variable of the previous version. The variable it
/// names belongs to the version this source replaces, so there is nothing for an
/// expression in that position to evaluate against.
#[test]
fn load_from_an_expression_rejected() {
    check_compile_error(
        indoc! {r#"
            @LoadFrom(1 + 1)
            n: Int
            n
        "#},
        "parse error",
    );
}

/// One name, and no `@LoadFrom(x, default)`: a default would turn the
/// missing-predecessor error back into a silent wrong answer.
#[test]
fn load_from_with_a_default_rejected() {
    check_compile_error(
        indoc! {r#"
            @LoadFrom(m, 0)
            n: Int
            n
        "#},
        "parse error",
    );
}

/// A load binds a plain value, so `Mut(…)` on its annotation is a contradiction and is
/// named as one. Lowering the annotation without the check reports `Mut` as a type
/// application nothing defines, about a type constructor the language has.
#[test]
fn load_from_with_a_mut_annotation_rejected() {
    check_compile_error(
        indoc! {r#"
            @LoadFrom(n)
            held: Mut(Int)
            held
        "#},
        "declares a mutable, but a load binds a plain value",
    );
}

/// `LoadFrom` is the only decorator, and an unknown one is reported by name
/// rather than as a failure to find `@`.
#[test]
fn an_unknown_decorator_rejected() {
    check_compile_error(
        indoc! {r#"
            @LoadsFrom(m)
            n: Int
            n
        "#},
        "unknown decorator `LoadsFrom`",
    );
}

/// A declaration with no value introduces a feed. Any other type needs its value, and
/// a mutable variable its first one.
#[test]
fn a_bare_annotation_without_a_value_rejected() {
    check_compile_error(
        indoc! {r#"
            n: Int
            n
        "#},
        "`n` is declared with no value, which only a feed is: declare it `n: Feed(T)`",
    );
    check_compile_error(
        indoc! {r#"
            n: Mut(Int)
            n
        "#},
        "a mutable variable is introduced with its first value: `n: Mut(…) := e`",
    );
    check_compile_error(
        indoc! {r#"
            out <: Feed(Int)
            out << 1
            out
        "#},
        "`out <: Feed(…)` bounds a feed by its own type",
    );
}

/// A load is a declaration, and a loop body takes statements rather than
/// declarations. The value is a snapshot, so a per-iteration one would be the
/// same constant every time.
#[test]
fn load_in_a_loop_body_rejected() {
    check_compile_error(
        indoc! {r#"
            m: Cell(Int) := 0
            for k in [1]:
                @LoadFrom(n)
                held: Int
                with begin():
                    m := m + held
            await_final(m)
        "#},
        "A declaration goes above the loop, `@LoadFrom` included",
    );
}

/// The same inside a `with begin():` block, which takes the writes and reads of
/// one transaction.
#[test]
fn load_in_a_transaction_block_rejected() {
    check_compile_error(
        indoc! {r#"
            m: Cell(Int) := 0
            for k in [1]:
                with begin():
                    @LoadFrom(n)
                    held: Int
                    m := m + held
            await_final(m)
        "#},
        "A declaration goes above the block, `@LoadFrom` included",
    );
}

/// A source containing `@LoadFrom` is an upgrade of a specific predecessor and
/// cannot be compiled from nothing — the cold-start rule, as an ordinary compile
/// error.
#[test]
fn load_from_without_a_predecessor_rejected() {
    check_compile_error(
        indoc! {r#"
            @LoadFrom(m)
            seed: Int
            n: Cell(Int) := seed + 1
            for r in [1]:
                with begin():
                    n := n + r
            await_final(n)
        "#},
        "has no previous version to read from",
    );
}

/// **Phase separation** — drain one transaction, seed the next from its final value.
/// The shape a single program-wide store made impossible: `b`'s seed names `a`'s
/// completion, so with one store `b`'s tick-0 value would await the store `b` itself
/// writes. No transaction mentions `a` and `b` together, so they partition into two stores
/// and the dependency is an ordinary one-way edge between two letrecs — `hist_a` bound
/// outside, `hist_b`'s seed reading it. `a` reaches 1 + 1 = 2, seeding `b`, which
/// reaches 3.
#[test]
fn a_mut_var_seeded_from_another_store_s_final_value() {
    let code = indoc! {r#"
        a: Cell(Int) := 1
        for r in [1]:
            with begin():
                a := a + r
        b: Cell(Int) := await_final(a)
        for r in [1]:
            with begin():
                b := b + r
        await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "Txn[b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![3])));
}

/// Phase separation through a writer's **iteration source** rather than a seed: the
/// second transaction runs over an extent computed from the first's final value. Same
/// two-store partition, so the source is an ordinary read of a completed store. `a`
/// drains to 100 - 10 = 90, so `reqs` is `[91, 92]` and `b` reaches 183.
#[test]
fn a_writer_source_computed_from_another_store_s_final_value() {
    let code = indoc! {r#"
        a: Cell(Int) := 100
        b: Cell(Int) := 0
        for r in [10]:
            with begin():
                a := a - r
        fa = await_final(a)
        reqs = [x + fa for x in [1, 2]]
        for r in reqs:
            with begin():
                b := b + r
        await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "Txn[b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![183])));
}

/// A refusal, and what reaching one takes: the await must reach a writer of its **own**
/// store. The first block relates `a` and `b` (it writes both), so they share a store, and
/// the second block's transactions commit into that same store while its decision depends on
/// `a`'s completion. One store is one recurrence, so the value cannot re-enter it.
///
/// Note the shape the sibling key is doing work for: `b := b + fa` cannot name `a`
/// directly, because `await_final` consumes its mutable variable (`check_await_final_linearity`)
/// and would reject the mention first. A store-mate is the only way to reach back in, which
/// is why the check is wider than the rule it enforces —
/// `a_block_writing_only_a_read_only_store_mate_of_an_await_rejected` is that width at its
/// widest, with no transaction writing both variables at all.
#[test]
fn writer_body_depending_on_its_own_store_s_await_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
                    b := b + r
            fa = await_final(a)
            for r in [1]:
                with begin():
                    b := b + fa
            await_final(b)
        "#},
        "body depends on `await_final(a)`",
    );
}

/// The same cycle through a writer's **iteration source** — the writer's extent, rather than
/// its decision, would await the store it commits into.
#[test]
fn writer_source_depending_on_its_own_store_s_await_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
                    b := b + r
            fa = await_final(a)
            reqs = [x + fa for x in [1, 2]]
            for r in reqs:
                with begin():
                    b := b + r
            await_final(b)
        "#},
        "iteration source depends on `await_final(a)`",
    );
}

/// And through a **seed**: `c` joins `a`'s store (its transaction reads store-mate `b`) while
/// its tick-0 value awaits that store's completion.
#[test]
fn a_seed_depending_on_its_own_store_s_await_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
                    b := b + r
            c: Cell(Int) := await_final(a)
            for r in [1]:
                with begin():
                    c := c + b
            await_final(c)
        "#},
        "seed of root cell `c` depends on `await_final(a)`",
    );
}

/// The same cycle **laundered through an induction accumulator's in-loop write**.
/// `acc`'s seed is a constant, so the taint enters only at `acc := acc + fa` — a name
/// acquires a value by being written, not just by being introduced, and the cycle is
/// the same one whichever way the await reaches the writer's decision.
#[test]
fn writer_body_depending_on_an_await_laundered_through_an_accumulator_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
                    b := b + r
            fa = await_final(a)
            acc := 0
            for x in [1, 2]:
                acc := acc + fa
            for r in [1]:
                with begin():
                    b := b + acc
            await_final(b)
        "#},
        "body depends on `await_final(a)`",
    );
}

/// **The refusal is checked per store; the rule it enforces is stated per variable.** Nothing a
/// writer of `a` needs may depend on `await_final(a)`; what is checked is that nothing a writer of
/// `a`'s store needs does. No transaction here writes both variables. The one thing relating them
/// is a transaction that reads `a` while writing `b`, the partition being over `reads ∪ writes`,
/// and `a`'s only writer drains before the await, so per-key closure settles `await_final(a)` and
/// the last transaction writes `b` alone. The per-variable rule permits this program; the check
/// refuses it, because one store is one recurrence and a value read out of it cannot feed a writer
/// back into it.
///
/// Splitting a store at a key's closure point would lift the refusal, so this test fails
/// when it narrows. The mechanism is in `src/ccl/design/mutability.md`, "`await_final`".
#[test]
fn a_block_writing_only_a_read_only_store_mate_of_an_await_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            for r in [10]:
                with begin():
                    a := a - r
            for r in [1]:
                with begin():
                    b := b + a
            fa = await_final(a)
            for r in [1]:
                with begin():
                    b := b + fa
            await_final(b)
        "#},
        "body depends on `await_final(a)`",
    );
}

// ---------------------------------------------------------------------------
// Commit-store partitioning
//
// A program gets one commit store per set of mutable variables some transaction
// relates — not one store for the whole program. These assert the
// partition end to end, on the planned graph rather than only on values: two
// programs can agree on every number and differ in how many stores they built.
// ---------------------------------------------------------------------------

/// The `Transact`s in a planned program, as `domain[keys]`, **outermost
/// first**. Reads the *structure* the value tests cannot see — a `Txn` domain is a
/// commit store, an extent domain an induction loop, and the order is the nesting.
fn stores_in(ast: &cambra::ccl::Expr) -> Vec<String> {
    fn walk(e: &cambra::ccl::Expr, out: &mut Vec<String>) {
        if let cambra::ccl::TypedExprNode::Transact { keys, domain, .. } = &e.node {
            out.push(format!(
                "{domain}[{}]",
                keys.iter()
                    .map(|k| k.name.base().to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            ));
        }
        e.walk_children(|c| walk(c, out));
    }
    let mut out = Vec::new();
    walk(ast, &mut out);
    out
}

/// [`stores_in`] for a program that registers no data source.
fn commit_stores(code: &str) -> Vec<String> {
    let mut ctx = GlobalContext::default();
    let (ast, _) = run_pipeline_with_ctx(&mut ctx, code);
    stores_in(&ast)
}

/// Each `with begin():` writer's footprint in `code`, `reads⇒writes`, in the order the
/// writers stand.
fn writer_footprints(code: &str) -> Vec<String> {
    fn names(keys: &[cambra::ccl::Name]) -> String {
        keys.iter()
            .map(|k| k.base().to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
    fn walk(e: &cambra::ccl::Expr, out: &mut Vec<String>) {
        if let cambra::ccl::TypedExprNode::Transact { writers, .. } = &e.node {
            out.extend(
                writers
                    .iter()
                    .map(|w| format!("[{}]⇒[{}]", names(&w.read_keys), names(&w.write_keys))),
            );
        }
        e.walk_children(|c| walk(c, out));
    }
    let mut ctx = GlobalContext::default();
    let (ast, _) = run_pipeline_with_ctx(&mut ctx, code);
    let mut out = Vec::new();
    walk(&ast, &mut out);
    out
}

/// A key a transaction writes on some paths and never reads is not in its read set: a path that
/// leaves it alone writes nothing to it, so no snapshot stands in for it there, and a commit
/// to it elsewhere does not make the transaction stale. Each case is the footprint and the
/// final value.
#[rstest]
#[case::under_a_guard(indoc! {"
    for r in [1, 2, 3]:
        with begin():
            if r == 2:
                x := r * 10
"}, "[]⇒[x]", 20)]
#[case::in_nested_branches(indoc! {"
    for r in [1, 2, 3]:
        with begin():
            if r > 1:
                if r == 3:
                    x := r * 10
"}, "[]⇒[x]", 30)]
#[case::routed_with_another_key(indoc! {"
    for r in [1, 2, 3]:
        with begin():
            if r == 3:
                x := r * 10
            elif r == 2:
                y := r
"}, "[]⇒[x,y]", 30)]
#[case::then_on_the_spine(indoc! {"
    for r in [1, 2, 3]:
        with begin():
            if r == 2:
                x := 5
            x := 40
"}, "[]⇒[x]", 40)]
#[case::beside_a_feed_sharing_its_binding(indoc! {"
    out: Feed(_)
    for r in [1, 2, 3]:
        with begin():
            if r == 2:
                t = r * 3
                x := t
                out << t
"}, "[]⇒[x]", 6)]
#[case::read_after_the_branch(indoc! {"
    out: Feed(_)
    for r in [1, 2, 3]:
        with begin():
            if r == 2:
                x := 50
            out << x
"}, "[x]⇒[x]", 50)]
fn a_key_written_on_some_paths_and_never_read_is_not_read(
    #[case] body: &str,
    #[case] footprint: &str,
    #[case] expected: i64,
) {
    let code = format!("x: Cell(Int) := 0\ny: Cell(Int) := 0\n{body}\nawait_final(x)\n");
    assert_eq!(writer_footprints(&code), vec![footprint]);
    check_scalar(&code, Value::int(expected));
}

/// Two mutable variables written by separate transactions, with no transaction mentioning
/// them together, have no operation relating them — so they get their own stores, and their
/// own commit clocks, and their own completion.
/// `mut_vars_read_together_share_a_store` is this program plus the one thing that does
/// relate them: a transaction reading both.
#[test]
fn unrelated_mut_vars_get_separate_stores() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
        for y in [10, 20]:
            with begin():
                b := b + y
        (await_final(a), await_final(b))
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "Txn[b]"]);
    check_tile(
        code,
        Tile::record(std::collections::HashMap::from([
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![3]))),
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![30]))),
        ])),
    );
}

/// **A block's store follows its type.** A block in a polymorphic definition takes, in each
/// specialization, the footprint its use's arguments give it, so `atomically` passed `bump_a`
/// and `bump_b` is two specializations whose blocks write `a` and `b` apart, and the stores
/// stay separate (`src/ccl/design/type-inference.md`, "Transaction footprints").
#[test]
fn a_block_in_a_polymorphic_definition_takes_each_uses_footprint() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        def atomically(f):
            with begin():
                _ = f(1)
        def bump_a(n: Int) => Int:
            a := a + n
            n
        def bump_b(n: Int) => Int:
            b := b + 2 * n
            n
        atomically(bump_a)
        atomically(bump_b)
        await_final(a) * 10 + await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "Txn[b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![12])));
}

/// A block mentions what its type states, a write a function's clause declares and its body
/// does not perform included, and a top `WriteCell(*)` holds every variable: either puts the
/// block in a store with what it names, though no statement of it writes there
/// (`docs/chl-spec.md`, "Discharging requirements and effects").
#[rstest]
#[case::a_declared_write("causes WriteCell(b)")]
#[case::a_top("causes only WriteCell(*)")]
#[timeout(Duration::from_secs(10))]
fn a_declared_capability_puts_a_block_in_its_store(#[case] clause: &str) {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        def bump_a(n: Int) => Int {clause}:
            a := a + n
            n
        for x in [1, 2]:
            with begin():
                bump_a(x)
        for y in [10, 20]:
            with begin():
                b := b + y
        (await_final(a), await_final(b))
    "#}
    .replace("{clause}", clause);
    assert_eq!(commit_stores(&code), vec!["Txn[a,b]"]);
    check_tile(
        &code,
        Tile::record(std::collections::HashMap::from([
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![3]))),
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![30]))),
        ])),
    );
}

/// A block calling a callback whose clauses are the tops `requires Context` and `causes
/// Effect` (less a nested commit and a raise) cannot know which cells the callback reaches, so it
/// plans every cell as read and written: it joins the store of a variable only another
/// transaction writes, and both commits still land.
#[test]
fn a_block_calling_an_effect_callback_reaches_every_cell() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        def atomically(f: (Int => Int requires Context causes Effect except (RunTransaction, Raise(*)))):
            with begin():
                _ = f(1)
        def bump_a(n: Int) => Int:
            a := a + n
            n
        atomically(bump_a)
        for y in [10, 20]:
            with begin():
                b := b + y
        (await_final(a), await_final(b))
    "#};
    assert_eq!(writer_footprints(code)[0], "[a,b]⇒[a,b]");
    assert_eq!(commit_stores(code), vec!["Txn[a,b]"]);
    check_tile(
        code,
        Tile::record(std::collections::HashMap::from([
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1]))),
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![30]))),
        ])),
    );
}

/// **Atomicity holds the store together.** One transaction writing both keys means they
/// advance at one commit tick, so they stay one store however the program is
/// otherwise shaped.
#[test]
fn registers_written_in_one_transaction_share_a_store() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
                b := b - x
        await_final(a) * 100 + await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a,b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![297])));
}

/// A block that only reads reads every variable it names at one snapshot, its transaction's,
/// while another loop's transactions write them: each writing transaction keeps `a + b` at
/// zero, so every read sees zero, wherever the engine places it among the writes.
#[test]
fn a_reading_transaction_sees_one_snapshot_of_two_variables_a_writer_moves_together() {
    check_sink(
        indoc! {r#"
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            out = test_sink()
            for i in [1, 2, 3, 4, 5]:
                with begin():
                    a := i
                    b := 0 - i
            for r in [1, 2, 3, 4, 5]:
                with begin():
                    out << a + b
        "#},
        "[0, 0, 0, 0, 0]",
    );
}

/// **Snapshot consistency** holds a store together too, and writes alone do not show it:
/// nothing writes both mutable variables, but one transaction reads both at one snapshot, so
/// they must come from one history record. The writers are
/// exactly those of `unrelated_mut_vars_get_separate_stores` — only this read is added.
///
/// The read stays a `with begin():` block because it *is* the subject; what is dropped is
/// any assertion on the value it feeds. That value is read at the place the engine gives the
/// reading transaction in the commit order, so pinning a number would pin a scheduling
/// artifact.
#[test]
fn mut_vars_read_together_share_a_store() {
    let code = indoc! {r#"
        out: Feed(_)
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
        for y in [10, 20]:
            with begin():
                b := b + y
        with begin():
            out << a * 100 + b
        out
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a,b]"]);
}

/// A mutable variable a *writing* transaction reads to decide its commit is read at that commit's
/// snapshot, so the read alone pulls it into the store — no write to `limit` is
/// needed. (`limit` is never written, so it is a read-only key of the store. Keys are in
/// declaration order.)
#[test]
fn a_mut_var_read_by_a_writing_transaction_joins_its_store() {
    let code = indoc! {r#"
        limit: Cell(Int) := 25
        total: Cell(Int) := 0
        for x in [10, 20]:
            with begin():
                if total + x <= limit:
                    total := total + x
        await_final(total)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[limit,total]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![10])));
}

/// A mutable variable a block that only reads it reads at its transaction's snapshot, as a
/// writing transaction's does: the block is a transaction of the store, so the read pulls `lim`
/// into `tot`'s store though nothing writes it.
#[test]
fn a_mut_var_read_by_a_reading_transaction_joins_its_store() {
    let code = indoc! {r#"
        out: Feed(_)
        lim: Cell(Int) := 5
        tot: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                tot := tot + x
        with begin():
            out << tot + lim
        out
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[lim,tot]"]);
}

/// A defer fed **inside** a store is consumed inside it. The tap that carries `out`
/// is bound by the store's own body, so a consumer left above the letrec would name a
/// binding that does not exist there. The consumption is a `let` rather than the tail
/// expression on purpose: a tail is placed by the walk's base case, so only a
/// statement exercises the level assignment.
#[test]
fn a_defer_fed_inside_a_store_is_consumed_inside_it() {
    let code = indoc! {r#"
        out: Feed(_)
        a: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
                out << a
        t = sum(out)
        t
    "#};
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![4])));
}

/// The same, for the feed of a block that only reads. That block is a site of the store
/// it reads, so its feed is a tap the store's body binds, and the code consuming the defer
/// is carried into the store.
///
/// Compiling and evaluating is the assertion; the fed value is read at the place the engine
/// gives the transaction in the commit order and is not pinned.
#[test]
fn a_defer_fed_by_a_read_only_transaction_is_consumed_inside_its_store() {
    let code = indoc! {r#"
        out: Feed(_)
        a: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
        with begin():
            out << a
        t = sum(out)
        t
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]"]);
}

/// A **cross-domain induction read** alongside a second, unrelated store, pinning the
/// nesting: `cnt` is an induction accumulator a commit decision reads, so its letrec has
/// to be outside the store that reads it. With two stores to be outside of, the fold
/// stays **outermost**, wrapping the whole nest rather than interleaving — which is why
/// the `Transact`s come out induction-first. `a` accumulates 1 + 2 = 3 as `cnt` reaches 2;
/// `b` is untouched by any of it.
#[test]
fn a_cross_domain_read_coexists_with_a_second_store() {
    let code = indoc! {r#"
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
        (await_final(a), await_final(b))
    "#};
    assert_eq!(commit_stores(code), vec!["0..2[cnt]", "Txn[a]", "Txn[b]"]);
    check_tile(
        code,
        Tile::record(std::collections::HashMap::from([
            ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![3]))),
            ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![30]))),
        ])),
    );
}

/// **A cross-domain read carries across the positions that did not write it.** `cnt` is
/// written under a guard, so its changelog holds positions 2 and 3 only, while the commit
/// decision reads it at every request position: `a` folds `cnt` as 0, 0, 1, 2 and lands on
/// 3. The two positions the guard skipped are the whole point — they hold a value the
/// changelog does not record, so the read that serves them has to supply it.
///
/// [`a_cross_domain_read_coexists_with_a_second_store`] writes `cnt` unconditionally, where
/// every position is a change and a reader could get away with folding the changelog alone.
#[test]
fn a_cross_domain_read_carries_across_the_positions_that_did_not_write_it() {
    let code = indoc! {r#"
        cnt := 0
        a: Cell(Int) := 0
        for x in [1, 2, 3, 4]:
            if x > 2:
                cnt := cnt + 1
            with begin():
                a := a + cnt
        await_final(a)
    "#};
    assert_eq!(commit_stores(code), vec!["0..4[cnt]", "Txn[a]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![3])));
}

/// **Phase separation through a writer's iteration source.** The extent of `b`'s writer
/// is computed from `a`'s final value, so the source binding is carried into `a`'s store
/// and `b`'s letrec — nested inside it — reads it there. Legal, and the shape the
/// nesting order exists for: `a`'s writers all precede the await, so `a`'s store is
/// always the outer one.
#[test]
fn a_writer_source_may_be_computed_from_an_earlier_store_s_await() {
    let code = indoc! {r#"
        a: Cell(Int) := 100
        for r in [10]:
            with begin():
                a := a - r
        fa = await_final(a)
        reqs = [x + fa for x in [1, 2]]
        b: Cell(Int) := 0
        for r in reqs:
            with begin():
                b := b + r
        await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "Txn[b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![183])));
}

/// A cross-domain accumulator that itself **depends on an await** does not go
/// outermost. `acc` is seeded from `await_final(a)`, so its letrec has to be inside
/// `a`'s store — while still being outside `b`'s store, which reads it. The store list
/// is the assertion: the induction `Transact` sits *between* the two commit stores rather
/// than wrapping both.
///
/// The two demands cannot conflict. `a`'s writers all precede the await (a later
/// mention is rejected by linearity) and `b`'s block follows the accumulator's loop, so
/// `a`'s keys always occur first and `b`'s store is always the inner one; and the two
/// cannot be one store, which is the cycle `check_store_acyclicity` rejects.
#[test]
fn a_cross_domain_accumulator_depending_on_an_await_nests_inside_that_store() {
    let code = indoc! {r#"
        a: Cell(Int) := 100
        for r in [10]:
            with begin():
                a := a - r
        acc := await_final(a)
        for x in [1, 2]:
            acc := acc + 1
        b: Cell(Int) := 0
        for r in [1]:
            with begin():
                b := b + acc
        await_final(b)
    "#};
    assert_eq!(commit_stores(code), vec!["Txn[a]", "0..2[acc]", "Txn[b]"]);
    check_tile(code, Tile::Scalar(ColumnValue::ints(vec![92])));
}

/// A finite mutable variable completes even though an unrelated one never does.
///
/// `b` is driven by a live source that never ends, so `await_final(b)` cannot resolve —
/// correctly, since there is no final value to report. `a`'s writers are a finite loop,
/// so its completion read resolves, unlike `b`'s. The companion
/// `a_finite_mut_var_completes_despite_a_live_writer_it_shares_a_transaction_with` is the
/// same claim where the two are keys of one store, which is the harder half.
///
/// The two halves of the reply are the assertion: one settles, the other stays
/// unresolved, in the same program and the same pull.
#[test]
fn a_finite_mut_var_completes_despite_a_live_unrelated_writer() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
        for req in source1():
            with begin():
                b := b + req
        (await_final(a), await_final(b))
    "#};

    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    assert_eq!(stores_in(&compiled.ast), vec!["Txn[a]", "Txn[b]"]);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // One request arrives, and the source is left **open** — no
    // terminal yield predicate — so `b`'s writer never drains.
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(100))]);

    let result = producer.run();

    let Tile::Record { fields, .. } = &result else {
        panic!("expected a record of both replies, got {result:?}");
    };
    assert_eq!(
        fields.get("_0"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![3]))),
        "the finite mutable variable's completion read must settle; got {result:?}"
    );
    assert!(
        fields.get("_1").is_some_and(Tile::is_empty),
        "the live mutable variable has no final value to report; got {result:?}"
    );
}

/// The same claim where the two variables are **keys of one store**: a transaction writes both,
/// so they share a commit clock, and `b` then gets a second writer off a live source.
/// Nothing can write `a` after the finite loop drains, so `await_final(a)` settles —
/// completion is a property of `a`'s own writers, not of every writer that commits
/// alongside it (the CHL spec, "`await_final`").
///
/// This is the case store-level completion got wrong: `Txn[a,b]` is one store, one
/// `terminal` flag, and that flag stays false forever because `b`'s writer is live. The
/// store-count assertion is what pins the two variables together — without it the
/// program could pass by being partitioned rather than by closing per key.
#[test]
fn a_finite_mut_var_completes_despite_a_live_writer_it_shares_a_transaction_with() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a := a + x
                b := b + x
        for req in source1():
            with begin():
                b := b + req
        (await_final(a), await_final(b))
    "#};

    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    assert_eq!(
        stores_in(&compiled.ast),
        vec!["Txn[a,b]"],
        "the shared transaction must put both keys in one store, or this tests nothing"
    );
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(100))]);

    let result = producer.run();

    let Tile::Record { fields, .. } = &result else {
        panic!("expected a record of both replies, got {result:?}");
    };
    assert_eq!(
        fields.get("_0"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![3]))),
        "`a`'s writers have all drained, so its completion read must settle even though \
         its store-mate `b` is still committing; got {result:?}"
    );
    assert!(
        fields.get("_1").is_some_and(Tile::is_empty),
        "`b` still has a live writer, so it has no final value to report; got {result:?}"
    );
}

/// Completing one key emits its scalar reply while a reply requiring both keys remains pending.
#[test]
fn final_key_notifications_wait_for_every_requested_key() {
    let code = indoc! {r#"
        finite = test_sink()
        pair = test_sink()
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a += x
                b += x
        for x in source1():
            with begin():
                b += x
        final_a = await_final(a)
        finite << final_a
        pair << (final_a, await_final(b))
    "#};
    let mut ctx = GlobalContext::default();
    let finite = ctx.register_test_sink("finite");
    let pair = ctx.register_test_sink("pair");
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let loaded = LoadedProgram::test(code);
    let mut program = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(100))]);
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));
    crate::it::serving::dispatch_until_idle(&mut program);
    let Value::Function(rows) = finite.value().expect("a is complete") else {
        panic!("sink rows")
    };
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].output, Value::int(3));
    assert!(pair.value().is_err(), "b is still live");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut program);
    let Value::Function(rows) = pair.value().expect("both keys are complete") else {
        panic!("sink rows")
    };
    assert_eq!(rows.len(), 1);
    assert_eq!(
        rows[0].output,
        make_tuple(&[Value::int(3), Value::int(103)])
    );
}

/// A key a transaction only **reads** has a statically empty write history, so its terminal read
/// is its seed — settled even while a live writer keeps that store open.
///
/// `{reads ∪ writes}` is one store (`src/ccl/design/mutability.md`, "How many commit stores
/// a program has"), so `limit` shares `total`'s commit clock though nothing writes `limit`.
/// `resolve_writer_free_awaits` gates on the **write** footprints for exactly this reason:
/// gated on footprint keys instead, `limit` would reach a runtime completion read and wait
/// on a store that never closes. The store-count assertion pins the two keys together —
/// without it the program could pass by being partitioned instead.
#[test]
fn a_read_only_mentioned_key_completes_while_a_live_writer_runs() {
    let code = indoc! {r#"
        total: Cell(Int) := 0
        limit: Cell(Int) := 100
        for req in source1():
            with begin():
                total := total + req + limit
        await_final(limit)
    "#};

    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    assert_eq!(
        stores_in(&compiled.ast),
        vec!["Txn[total,limit]"],
        "the read must put both keys in one store, or this tests nothing"
    );
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(5))]);

    let result = producer.run();
    assert_eq!(
        result,
        Tile::Scalar(ColumnValue::ints(vec![100])),
        "nothing writes `limit`, so its terminal read is its initializer even though \
         `total`'s live writer keeps the store open; got {result:?}"
    );
}

// ---------------------------------------------------------------------------
// Read rules and rejected shapes
// ---------------------------------------------------------------------------

/// A root cell may be read only inside a `with begin():` block, and
/// that is permanent rather than a current limitation (the CHL spec, "8.3 Reads"): reading
/// it requires `Transaction`, which only a block's body supplies. The diagnostic names both
/// legal reads: in a block, or with `await_final`.
#[test]
fn bare_txn_read_outside_tx_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            with begin():
                pool := pool - 10
            pool
        "#},
        "this requires `Transaction` outside a `with begin():` block, whose body is what \
         supplies one: it reads or writes a root cell, or calls a function that \
         does; `await_final(x)` reads `x`'s final committed value outside a block",
    );
}

/// A captured cell read outside a function's transaction requires a transaction of its caller.
#[test]
fn captured_read_outside_a_transaction_requires_the_callers() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            def draw(amt):
                before = pool
                with begin():
                    pool := pool - amt
            draw(10)
            await_final(pool)
        "#},
        "this requires `Transaction` outside a `with begin():` block",
    );
}

/// A dereference outside the callee's transaction adds a realm requirement to the call.
#[test]
fn dereference_outside_a_transaction_requires_the_callers() {
    check_compile_error(
        indoc! {r#"
            def draw(p: Ref(Int), amt):
                before = *p
                with begin():
                    *p := *p - amt
            pool: Cell(Int) := 100
            draw(ref(pool), 10)
            await_final(pool)
        "#},
        "this requires `Transaction` outside a `with begin():` block",
    );
}

/// A *computed* live cross-endpoint read (`resp << latest + 1`) compiles: the GET block is a
/// transaction whose reply tap holds the computed value.
#[test]
fn computed_live_cross_endpoint_read_compiles() {
    let code = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="0", method="POST", path="/s") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="0", method="GET", path="/g") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]
        latest: Cell(String) := ""
        for msg in set_reqs:
            with begin():
                latest := msg
            http_set_resps_replies << http_api::ok_text("ok")
        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(latest + "!")
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)

    "#};
    let mut ctx = GlobalContext::default();
    let _ = compile_program(&mut ctx, &LoadedProgram::test(code))
        .expect("a computed live cross-endpoint read should compile");
}

/// A live cross-endpoint read that combines the *request element* with a mutable variable
/// read (`resp << a + req`) compiles: the GET block's decision reads the request item beside
/// its snapshot of `a`. The end-to-end value is checked in
/// `live_reply_combines_request_and_store`.
#[test]
fn live_read_combining_request_and_store_compiles() {
    let code = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="0", method="POST", path="/set") as http_set_resps
        http_set_resps_replies: Feed(http_api::Response)
        set_reqs = [request.body() for request in http_set_resps::requests]
        run std::http::serve(port="0", method="GET", path="/get") as http_get_resps
        http_get_resps_replies: Feed(http_api::Response)
        get_reqs = [request.body() for request in http_get_resps::requests]
        a: Cell(String) := "a0"
        for msg in set_reqs:
            with begin():
                a := msg
            http_set_resps_replies << http_api::ok_text("ok\n")
        for req in get_reqs:
            with begin():
                http_get_resps_replies << http_api::ok_text(a + req)
        http_set_resps::respond(http_set_resps_replies)
        http_get_resps::respond(http_get_resps_replies)

    "#};
    let mut ctx = GlobalContext::default();
    let _ = compile_program(&mut ctx, &LoadedProgram::test(code))
        .expect("a live reply combining the request with a mutable variable read should compile");
}

/// End-to-end live check of the request-plus-variable reply (3b): a batch loop
/// commits the mutable variable to 60, then a **live** source drives replies
/// `resps << store + req`, each pairing the request with its transaction's snapshot of the
/// store, driven incrementally.
///
/// The requests are delivered only after the store has drained, which is what makes
/// 65 and 75 assertable: a request's transaction reads at its own place in the commit
/// order, so a request arriving mid-drain would legally observe 0, 10 or 30 instead.
#[test]
fn live_reply_combines_request_and_store() {
    use cambra::ccl::context::CompileResultExt;
    use cambra::ccl::{BaseType, Type};
    use cambra::interpreter::{Extent, TestDataSource, Value, sort_function_by_domain};

    let code = indoc! {r#"
        resps: Feed(_)
        store: Cell(Int) := 0
        for r in [10, 20, 30]:
            with begin():
                store := store + r
        for req in source1():
            with begin():
                resps << store + req
        resps
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // Drain the commit store first, with no request present: the reader pulls the
    // store on every `get`, and the writer's self-re-arm steps one commit per pull.
    for _ in 0..16 {
        producer.run();
    }

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(5)),
            (Value::UInt(1), Value::int(15)),
        ]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);

    let mut result = producer.run();
    result.compact();
    assert_eq!(
        sort_function_by_domain(result),
        sort_function_by_domain(make_int_stream(&[65, 75])),
    );
}

/// The retired `with tx():` marker is rejected; the marker is `begin()`.
#[test]
fn old_tx_marker_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            with tx():
                pool := pool - 10
        "#},
        "begin()",
    );
}

/// Nested transactions are rejected.
#[test]
fn nested_transactions_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            with begin():
                with begin():
                    pool := pool - 1
        "#},
        "nested",
    );
}

/// An `if`/`else` inside a `with begin():` block **routes** across keys: each
/// arm's writes are scoped to its path, and the transaction commits
/// unconditionally (both arms write). Over `[1, 2, 3]`: x=1 → else → b += 1;
/// x=2 → a += 2; x=3 → a += 3. Final a = 5, b = 1 — read via the mutable variable carry
/// (`get_prev_txn`), each iteration one commit.
#[test]
fn tx_if_else_routes_across_keys() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    if x >= 2:
                        a := a + x
                    else:
                        b := b + x
            await_final(a) + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![6])),
    );
}

/// **Absolute** (non-RMW) conditional writes routing across keys: each arm sets
/// its key outright (`a := 5`, not `a := a + x`), so neither key is read in the
/// transaction. The key an arm does *not* write must still **carry** its prior
/// committed value — which is only expressible as that key's read snapshot, so
/// `collect_footprint` finalizes each conditionally-written key into the read set
/// (a plain write-only key would have no snapshot to carry). Over `[1, 2, 3]`:
/// x=1 → else → b := 6 (a carries 0); x=2, x=3 → a := 5 (b carries 6). Final
/// a = 5, b = 6, so `out << a + b` = 11.
#[test]
fn tx_if_else_absolute_writes_route_across_keys() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    if x >= 2:
                        a := 5
                    else:
                        b := 6
            await_final(a) + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![11])),
    );
}

/// An `elif` chain (no `else`) inside a transaction: first-match per position,
/// the trailing implicit arm the deny (a position matching no guard does not
/// commit). `a := 0`, over `[3, 2, 1]`: x=3 → `if` → a += 3; x=2 → `elif` →
/// a += 1; x=1 → neither → deny. Final a = 4, which `await_final` reports whatever
/// order the three positions commit in.
#[test]
fn tx_if_elif_first_match() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            for x in [3, 2, 1]:
                with begin():
                    if x >= 3:
                        a := a + x
                    elif x >= 2:
                        a := a + 1
            await_final(a)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![4])),
    );
}

/// The same chain **leading with a deny**: `x=1` matches no guard, so the first
/// transaction commits nothing and the store's first commit lands at a later position.
/// `await_final` reports 4 regardless, because it reduces the whole history rather than
/// sampling it — the ordering of commits within the store never reaches the value.
#[test]
fn tx_if_elif_leading_deny() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    if x >= 3:
                        a := a + x
                    elif x >= 2:
                        a := a + 1
            await_final(a)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![4])),
    );
}

/// Multiple sibling `if cond:` guards in one block: each scopes only its own
/// write, and the transaction commits on the disjunction of the write paths (a
/// write under a passing guard is no longer dropped when an unrelated guard
/// fails — the path-scoped deny semantics). Over `[5]`: `a >= 0` holds → a += 5;
/// `r > 100` fails → b carries. Final a = 5.
#[test]
fn multiple_if_guards_route_independently() {
    check_tile(
        indoc! {r#"
            a: Cell(Int) := 0
            b: Cell(Int) := 0
            for r in [5]:
                with begin():
                    if a >= 0:
                        a := a + r
                    if r > 100:
                        b := b + r
            await_final(a)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![5])),
    );
}

/// `Txn` is never inferred: a root cell must be spelled
/// `Cell(V)`. A fully-inferred bare `:=` mutable variable is an *induction* accumulator, so
/// writing it inside a `with begin():` block is rejected — the block did not
/// silently promote it to a `Txn` mutable variable.
#[test]
fn txn_domain_never_inferred() {
    check_compile_error(
        indoc! {r#"
            x := 0
            with begin():
                x := x + 1
            x
        "#},
        "`x` is written inside a `with begin():` block whose transaction commits no root cell",
    );
}

/// C2: an induction accumulator (`Mut(…)`, non-`Txn`) written inside a `with
/// begin():` block is rejected at lowering — `transact_phase` folds only
/// transactional writes, so an induction write would be silently swallowed
/// (a block-local shadow that dies at block end, computing `[0, 0, …]`).
#[test]
fn induction_write_inside_begin_block_rejected() {
    check_compile_error(
        indoc! {r#"
            cnt: Mut(Int) := 0
            with begin():
                cnt := cnt + 1
            cnt
        "#},
        "`cnt` is written inside a `with begin():` block whose transaction commits no root cell",
    );
}

/// A *guarded* induction write in a **mixed** block — one whose transaction *does* commit a
/// root cell — is rejected. `check_no_induction_only_transactions`
/// passes (the transaction commits `total`), but the guarded `cnt += 1` is not liftable
/// by `partition_spine` and would be silently dropped from the decision record.
/// A dedicated pre-check (`check_no_guarded_induction_write_in_txn`) catches it.
#[test]
fn guarded_induction_write_in_mixed_block_rejected() {
    check_compile_error(
        indoc! {r#"
            total: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    total := total + x
                    if x >= 2:
                        cnt := cnt + 1
            cnt
        "#},
        "guarded induction write inside a transaction is not supported",
    );
}

/// An induction write inside a mixed block whose value reads a binding made
/// before a write the lift crosses is rejected. `partition_spine` lifts
/// `cnt2 := cnt2 + y` onto the enclosing loop carrying `y`'s definiens, which
/// would put `y`'s read of `cnt` after `cnt := cnt + 1` and report 10, 20, 30
/// instead of 0, 10, 20. A dedicated pre-check
/// (`check_no_induction_write_reading_past_a_write`) catches it.
#[test]
fn induction_write_reading_past_a_lifted_write_rejected() {
    check_compile_error(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            cnt2: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                    y = cnt * 10
                    cnt := cnt + 1
                    cnt2 := cnt2 + y
            cnt2
        "#},
        "reads a value bound before `cnt` was written in the same block",
    );
}

/// The same rejection through a **key**: a lifted keyed write's key rides the
/// discharge the value does, so `k`, bound before `cnt := cnt + 10`, would key
/// the write at 15 and 25 rather than 5 and 15.
#[test]
fn induction_keyed_write_reading_past_a_lifted_write_rejected() {
    check_compile_error(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 5
            m: Mut(Map(Int, Int)) := box(map([(0, 0)]))
            for x in [1, 2]:
                with begin():
                    store := store + x
                    k = cnt
                    cnt := cnt + 10
                    m[k] := x
            m
        "#},
        "reads a value bound before `cnt` was written in the same block",
    );
}

/// C3: a write to a root cell *outside* any `with begin():` block
/// is rejected, as a read is: it requires `Transaction`, which nothing there supplies.
#[test]
fn txn_write_outside_a_transaction_rejected() {
    check_compile_error(
        indoc! {r#"
            store: Cell(Int) := 100
            store := 50
            0
        "#},
        "this requires `Transaction` outside a `with begin():` block",
    );
}

/// A loan of a cell requires the transaction that supplies its content.
#[test]
fn borrowed_txn_write_without_block_rejected() {
    check_compile_error(
        indoc! {r#"
            store: Cell(Int) := 0
            def w(p: Mut(Int)):
                p := 50
            w(&store)
            0
        "#},
        "this requires `Transaction` outside a `with begin():` block",
    );
}

/// C4: a function that opens a transaction *called inside* a `with begin():`
/// block is a nested transaction: the call commits, and a block's body may not.
/// Inference refuses it at the call (the textual nested-`with` check cannot see a
/// transaction reached via a call).
#[test]
fn txn_writer_called_inside_a_transaction_rejected() {
    check_compile_error(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            def do_it():
                with begin():
                    pool := pool - 10
            with begin():
                pool := pool - 5
                y = do_it()
            with begin():
                out << pool
            out
        "#},
        "transactions do not nest",
    );
}

/// A function that commits through a reference it is passed nests a transaction when a block
/// calls it, as one that commits to a captured cell does.
#[test]
fn txn_writer_through_a_reference_called_inside_a_transaction_rejected() {
    check_compile_error(
        indoc! {r#"
            out: Feed(_)
            pool: Cell(Int) := 100
            def do_it(p: Ref(Int)):
                with begin():
                    *p := *p - 10
            with begin():
                pool := pool - 5
                y = do_it(ref(pool))
            with begin():
                out << pool
            out
        "#},
        "transactions do not nest",
    );
}

/// A cell belongs to the run, so one declared in a `def` body is refused.
#[test]
fn txn_mut_var_in_def_body_is_refused() {
    check_compile_error(
        indoc! {r#"
            def f(x):
                v: Cell(Int) := 0
                x
            v = 5
            v
        "#},
        "a Cell belongs to the run and must be declared at a module's top level",
    );
}

/// The `with t = begin():` transaction handle is rejected at lowering (not yet
/// implemented): binding it and referencing the commit time inside the block
/// would otherwise silently resolve to an outer `t` or fail opaquely.
#[test]
fn transaction_handle_binding_rejected() {
    check_compile_error(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10]:
                with t = begin():
                    pool := pool - r
        "#},
        "transaction handle is not supported yet",
    );
}

/// A function that reads or writes a root cell outside a block of its
/// own requires `Transaction`, and the block it is called in supplies it: its writes join
/// that block's transaction, and its reads see the transaction's writes before it
/// (`docs/chl-spec.md`, "8.7 Transactions as contextual parameters"). The call may stand as a
/// statement, as a binding's definition, as an operand, in the order it is written, as a
/// guard's condition, or under `and`, which calls it only where its left operand holds; it may
/// be passed to another function that calls it; the variable may be one the function
/// captures or a reference parameter; and the requirement may be written as a clause.
#[rstest]
#[case::a_call_statement(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        n
    for q in [1, 2, 3]:
        with begin():
            take(q)
    await_final(stock)
"#}, 94)]
#[case::a_bound_call_then_a_guard(indoc! {r#"
    stock: Cell(Int) := 100
    log: Cell(Int) := 0
    def take(n: Int) => Int:
        stock := stock - n
        log := log + 1
        stock
    for q in [1, 2, 3]:
        with begin():
            left = take(q)
            if left < 96:
                stock := stock + 100
    await_final(stock) * 10 + await_final(log)
"#}, 1943)]
#[case::calls_in_written_order(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        stock
    with begin():
        before = stock
        first = take(1)
        stock := before + first * 100 + take(2)
    await_final(stock)
"#}, 100 + 99 * 100 + 97)]
#[case::a_read_after_a_call_writing_it(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        stock
    with begin():
        taken = take(1)
        stock := taken + stock
    await_final(stock)
"#}, 99 + 99)]
#[case::a_read_after_a_call_writing_it_in_a_loop(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        stock
    for q in [1, 2]:
        with begin():
            taken = take(q)
            stock := taken + stock
    await_final(stock)
"#}, 2 * (198 - 2))]
#[case::through_a_function_that_calls_it(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        n
    def twice(f, x):
        first = f(x)
        first + f(x)
    for q in [1, 2]:
        with begin():
            twice(take, q)
    await_final(stock)
"#}, 100 - 2 * (1 + 2))]
#[case::a_guards_condition(indoc! {r#"
    stock: Cell(Int) := 100
    log: Cell(Int) := 0
    def take(n: Int) => Int:
        stock := stock - n
        stock
    for q in [1, 2]:
        with begin():
            if take(q) > 98:
                log := log + 1
    await_final(stock) * 10 + await_final(log)
"#}, 97 * 10 + 1)]
#[case::under_and(indoc! {r#"
    stock: Cell(Int) := 100
    log: Cell(Int) := 0
    def take(n: Int) => Int:
        stock := stock - n
        stock
    for q in [1, 2]:
        with begin():
            ok = q > 1 and take(q) > 0
            if ok:
                log := log + 1
    await_final(stock) * 10 + await_final(log)
"#}, 98 * 10 + 1)]
#[case::left_of_and(indoc! {r#"
    stock: Cell(Int) := 100
    log: Cell(Int) := 0
    def take(n: Int) => Int:
        stock := stock - n
        stock
    for q in [1, 2]:
        with begin():
            ok = take(q) > 0 and q > 1
            if ok:
                log := log + 1
    await_final(stock) * 10 + await_final(log)
"#}, 97 * 10 + 1)]
#[case::a_read(indoc! {r#"
    stock: Cell(Int) := 100
    def less(n: Int) => Int:
        stock - n
    with begin():
        stock := less(1)
    await_final(stock)
"#}, 99)]
#[case::a_parameter(indoc! {r#"
    store: Cell(Int) := 0
    def add(p: Mut(Int)) => Int:
        p := p + 50
        1
    for q in [1, 2]:
        with begin():
            add(&store)
    await_final(store)
"#}, 100)]
#[case::a_written_clause(indoc! {r#"
    stock: Cell(Int) := 100
    def double(n: Int) => Int requires Transaction:
        n * 2
    with begin():
        stock := stock - double(5)
    await_final(stock)
"#}, 90)]
#[case::ending_in_a_write(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int):
        stock -= n
    with begin():
        take(5)
    await_final(stock)
"#}, 95)]
#[case::a_top_clause(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int causes only WriteCell(*):
        stock := stock - n
        n
    with begin():
        take(5)
    await_final(stock)
"#}, 95)]
#[timeout(Duration::from_secs(10))]
fn a_function_requiring_a_transaction_runs_in_its_callers_transaction(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// A run's public function requiring `Transaction` runs in the transaction of the module calling
/// it, writing the run's variable in that transaction's commit (`docs/chl-spec.md`, "9.7 Importing
/// asserts a shareable module", whose `inventory` declares `reserve` so).
#[test]
fn a_runs_function_requiring_a_transaction_runs_in_its_callers_transaction() {
    let inventory = indoc! {r#"
        stock: Cell(Int) := 100
        pub def reserve(qty: Int) => Int requires Transaction:
            stock := stock - qty
            qty
        pub def left(n: Int) => Int:
            stock + n
    "#};
    let root = indoc! {r#"
        run inventory as inv
        total: Cell(Int) := 0
        for q in [3, 4]:
            with begin():
                reserved = inv::reserve(q)
                total := total + reserved + inv::left(0) * 1000
        await_final(total)
    "#};
    check_program_scalar(
        &super::modules::program(root, &[("inventory", inventory)]),
        Value::int(3 + 97 * 1000 + 4 + 93 * 1000),
    );
}

/// A function requiring `Transaction` called where no block supplies one is refused at the
/// call, whether it reads, writes, or states the requirement.
#[rstest]
#[case::a_write(indoc! {r#"
    stock: Cell(Int) := 100
    def take(n: Int) => Int:
        stock := stock - n
        n
    take(5)
"#})]
#[case::a_written_clause(indoc! {r#"
    def double(n: Int) => Int requires Transaction:
        n * 2
    double(1)
"#})]
#[timeout(Duration::from_secs(10))]
fn a_function_requiring_a_transaction_outside_a_block_is_refused(#[case] code: &str) {
    let errors = super::modules::compile_errors(&LoadedProgram::test(code));
    assert!(
        errors.contains("this requires `Transaction` outside a `with begin():` block"),
        "{errors}"
    );
}

/// A store clash names the record cell the author wrote, not the internal key of its component.
#[test]
fn a_store_clash_names_the_record_cell() {
    let code = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=100, b=0)
        b: Cell(Int) := 0
        for r in [10]:
            with begin():
                stock.a := stock.a - r
                b := b + r
        fa = await_final(stock)
        for r in [1]:
            with begin():
                b := b + fa.a
        await_final(b)
    "#};
    let errors = super::modules::compile_errors(&LoadedProgram::test(code));
    assert!(
        errors.contains("depends on `await_final(stock)`"),
        "{errors}"
    );
    assert!(!errors.contains("__cell"), "{errors}");
}

/// A root cell's content is lent to a regular mutable parameter in a transaction,
/// never its history. The same function can borrow local mutable storage.
#[rstest]
#[case::direct(indoc! {r#"
    counter: Cell(Int) := 0
    for n in [1, 2, 3]:
        with begin():
            counter += n
    await_final(counter)
"#}, 6)]
#[case::mut_parameter(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    counter: Cell(Int) := 0
    for n in [1, 2, 3]:
        with begin():
            add(&counter, n)
    await_final(counter)
"#}, 6)]
#[case::projected_parameter(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    counter: Cell({left: Int, right: Int}) := (left=0, right=10)
    for n in [1, 2, 3]:
        with begin():
            add(&counter.left, n)
    final = await_final(counter)
    final.left + final.right
"#}, 16)]
#[case::forwarded_parameter(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    def forward(p: Mut(Int), n: Int):
        add(&p, n)
    counter: Cell(Int) := 0
    with begin():
        forward(&counter, 3)
        counter += 2
    await_final(counter)
"#}, 5)]
#[case::local_and_cell(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    counter: Cell(Int) := 0
    local: Mut(Int) := 0
    for n in [1, 2, 3]:
        add(&local, n)
        with begin():
            add(&counter, n)
    local + await_final(counter)
"#}, 12)]
#[case::one_helper_for_a_local_and_a_cell(indoc! {r#"
    c: Cell(Int) := 0
    def add(p: Mut(Int), n: Int):
        p += n
    def run_both(n: Int) => Int:
        local := 0
        add(&local, n)
        with begin():
            add(&c, 1)
        local
    run_both(5) + await_final(c)
"#}, 6)]
#[case::one_function_value_for_a_local_and_a_cell(indoc! {r#"
    c: Cell(Int) := 0
    def add(p: Mut(Int), n: Int):
        p += n
    def run_both(f, n: Int) => Int:
        local := 0
        f(&local, n)
        with begin():
            f(&c, 1)
        local
    run_both(add, 5) + await_final(c)
"#}, 6)]
#[case::a_loop_accumulator_lent_then_read_in_a_block(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    c: Cell(Int) := 0
    total := 0
    for n in [1, 2, 3]:
        add(&total, n)
        with begin():
            c += total
    await_final(c) * 100 + total
"#}, 1006)]
#[case::a_loop_accumulator_lent_then_lent_in_a_block(indoc! {r#"
    def add(p: Mut(Int), n: Int):
        p += n
    c: Cell(Int) := 0
    total := 0
    for n in [1, 2, 3]:
        add(&total, n)
        with begin():
            add(&c, total)
    await_final(c) * 100 + total
"#}, 1006)]
#[case::method(indoc! {r#"
    type Counter = Int
    def Counter::inc(self: Mut(Counter)):
        self := Counter::new(self.extract() + 1)
    counter: Cell(Counter) := Counter::new(2)
    with begin():
        &counter.inc()
    await_final(counter).extract()
"#}, 3)]
#[case::disjoint_fields(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 3
    counter: Cell({a: Int, b: Int}) := (a=0, b=10)
    with begin():
        f(&counter.a, &counter.b)
    result = await_final(counter)
    result.a * 10 + result.b
"#}, 23)]
#[timeout(Duration::from_secs(10))]
fn root_cells_lend_content(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[test]
fn a_cell_loan_is_not_the_cells_history() {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };

    let code = indoc! {"
        import std::txn
        type Billing = {}
        instance txn::Realm(Billing)
        a: Cell(Int, Billing) := 0
        b: Cell({n: Int}) := (n=0)
        def bump(p: Mut(Int)):
            p += 1
        with begin(Billing):
            bump(&a)
        with begin():
            bump(&b.n)
        await_final(a) + await_final(b).n
    "};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer).unwrap();
    fn check_loans(expr: &Expr, count: &mut usize) {
        if let TypedExprNode::Borrow(place) = &expr.node {
            let (domain, value, _) = expr.ty.history_parts().expect("typed loan");
            assert!(!domain.is_txn(), "a loan is not the cell's history");
            assert_eq!(value, &Type::Base(BaseType::Int));
            assert_eq!(cambra::ccl::chl_print::chl_type(&expr.ty), "Mut(Int)");
            let root = place
                .root_ty
                .as_deref()
                .expect("loan retains its storage root");
            assert!(root.history_parts().unwrap().0.is_txn());
            *count += 1;
        }
        expr.walk_children(|child| check_loans(child, count));
    }
    let mut count = 0;
    check_loans(&inferred, &mut count);
    assert_eq!(count, 2);
    check_scalar(code, Value::int(2));
}

#[rstest]
#[case::outside_transaction(indoc! {r#"
    store: Cell(Int) := 0
    def w(p: Mut(Int)) => Int:
        p := 50
        1
    w(&store)
"#}, "requires `Transaction` outside")]
#[case::even_an_unused_loan(indoc! {r#"
    store: Cell(Int) := 0
    def w(p: Mut(Int)) => Int:
        1
    w(&store)
"#}, "requires `Transaction` outside")]
#[case::local_cell(indoc! {r#"
    def f(n: Int):
        store: Cell(Int) := 0
        n
    f(1)
"#}, "belongs to the run")]
#[case::transaction_local_cell(indoc! {r#"
    with begin():
        store: Cell(Int) := 0
    0
"#}, "belongs to the run")]
#[case::parameter_cell(indoc! {r#"
    def f(p: Cell(Int)):
        1
    f(1)
"#}, "run-owned declaration")]
#[case::await_borrowed_content(indoc! {r#"
    def f(p: Mut(Int)):
        await_final(p)
    store: Cell(Int) := 0
    f(&store)
"#}, "declared as a root cell")]
#[case::overlapping_loans(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 2
    store: Cell(Int) := 0
    with begin():
        f(&store, &store)
    await_final(store)
"#}, "reached twice")]
#[case::no_initializer(indoc! {r#"
    store: Cell(Int)
    0
"#}, "needs its initial value")]
#[case::immutable_binding(indoc! {r#"
    store: Cell(Int) = 0
    0
"#}, "run-owned declaration")]
#[case::composite_cell(indoc! {r#"
    thing: {nested: Cell(Int)} = (nested=0)
    0
"#}, "run-owned declaration")]
#[case::captured_mut_loan(indoc! {r#"
    def f(p: Mut(Int)):
        def increment(n: Int):
            p += n
        increment(1)
    store: Cell(Int) := 0
    with begin():
        f(&store)
    await_final(store)
"#}, "it captures")]
#[case::loop_local_cell(indoc! {r#"
    out: Feed(Int)
    for n in [1, 2]:
        local: Cell(Int) := 0
        out << n
    sum(out)
"#}, "belongs to the run")]
#[case::bounds(indoc! {r#"
    store <: Cell(Int) := 0
    0
"#}, "exact type")]
#[case::unmarked_realm(indoc! {r#"
    type Other = Int
    store: Cell(Int, Other) := 0
    0
"#}, "No Realm instance for a cell in realm `")]
#[case::unmarked_block_realm(indoc! {r#"
    type Other = {}
    with begin(Other):
        0
"#}, "No Realm instance for a `begin(")]
#[case::realm_with_values(indoc! {r#"
    import std::txn
    type Other = Int
    instance txn::Realm(Other)
    0
"#}, "declared as the unit type")]
#[case::realm_of_constructors(indoc! {r#"
    import std::txn
    type Other:
        first
        second
    instance txn::Realm(Other)
    0
"#}, "declared as the unit type")]
#[case::realm_of_a_unit_constructor(indoc! {r#"
    import std::txn
    type Other:
        one({})
    instance txn::Realm(Other)
    0
"#}, "declared as the unit type")]
fn root_cell_diagnostics(#[case] code: &str, #[case] expected: &str) {
    check_compile_error(code, expected);
}

#[test]
fn named_realm_cells_compile_and_run() {
    check_scalar(
        indoc! {"
            import std::txn
            type Billing = {}
            type Audit = {}
            instance txn::Realm(Billing)
            instance txn::Realm(Audit)
            stock: Cell({n: Int, held: Int}, Billing) := (n=0, held=10)
            log: Cell(Int, Audit) := 0
            def bump(p: Mut(Int), by: Int):
                p += by
            def charge(by: Int) requires Transaction(Billing):
                bump(&stock.n, by)
            for n in [1, 2]:
                with begin(Billing):
                    charge(n)
                with begin(Audit):
                    log += n
            final = await_final(stock)
            final.held + final.n * 10 + await_final(log)
        "},
        Value::int(43),
    );
}

#[rstest]
#[case::generic(indoc! {"
    import std::txn
    type Billing = {}
    type Audit = {}
    instance txn::Realm(Billing)
    instance txn::Realm(Audit)
    def count(R, realm: R, n: Int) => Int requires txn::Realm(R), Transaction(R):
        n + 1
    a = with begin(Billing):
        count(Billing::new(()), 2)
    b = with begin(Audit):
        count(Audit::new(()), 3)
    a * 10 + b
"}, 34)]
fn generic_transaction_realms(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[rstest]
#[case::generic_wrong_realm(indoc! {"
    import std::txn
    type Billing = {}
    type Audit = {}
    instance txn::Realm(Billing)
    instance txn::Realm(Audit)
    def count(R, realm: R, n: Int) => Int requires txn::Realm(R), Transaction(R):
        n + 1
    with begin(Audit):
        count(Billing::new(()), 2)
"}, "requires `Transaction(Billing)`")]
#[case::generic_realm_without_instance(indoc! {"
    def count(R, realm: R, n: Int) => Int requires Transaction(R):
        n + 1
    0
"}, "No requirement states that `R` is Realm, which a `Transaction(R)` clause needs")]
// `docs/chl-spec.md`, "Inferred realms": not built yet.
#[case::inferred_realm_not_built(indoc! {"
    stock: Cell(Int) := 1
    def bump(n: Int) requires Transaction(_):
        stock += n
    0
"}, "inferring a written realm, `Transaction(_)`, is not built yet")]
fn generic_transaction_realm_diagnostics(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

#[rstest]
#[case::write("with begin(Audit):\n    stock := 1\n0")]
#[case::loan("with begin(Audit):\n    bump(&stock)\n0")]
#[case::valued("with begin(Audit):\n    stock")]
#[case::declared("with begin(Audit):\n    charge()\n0")]
#[case::default_block("with begin():\n    stock := 1\n0")]
#[case::outside_block("charge()\n0")]
fn named_realm_requires_matching_transaction(#[case] use_cell: &str) {
    let prefix = indoc! {"
        import std::txn
        type Billing = {}
        type Audit = {}
        instance txn::Realm(Billing)
        instance txn::Realm(Audit)
        stock: Cell(Int, Billing) := 0
        def bump(p: Mut(Int)):
            p += 1
        def charge() requires Transaction(Billing):
            stock := 1
    "};
    check_compile_error(
        &format!("{prefix}{use_cell}\n"),
        "requires `Transaction(Billing)`",
    );
}

/// The default realm is `std::txn::Default`: naming it is the same realm as naming none, so a
/// cell declared in it commits through both a `begin(txn::Default)` block and a bare `begin()`.
#[test]
fn the_default_realm_is_the_one_std_txn_declares() {
    check_scalar(
        indoc! {"
            import std::txn
            stock: Cell(Int, txn::Default) := 0
            def add(n: Int) requires Transaction:
                stock += n
            with begin(txn::Default):
                add(2)
            with begin():
                stock += 3
            await_final(stock)
        "},
        Value::int(5),
    );
}

#[test]
fn named_realm_valued_block_reads_the_committed_domain() {
    check_scalar(
        indoc! {"
            import std::txn
            type Inventory = {}
            instance txn::Realm(Inventory)
            stock: Cell(Int, Inventory) := 0
            current = with begin(Inventory):
                stock += 2
                stock
            current + await_final(stock)
        "},
        Value::int(4),
    );
}

/// A declared `WriteCell(*)` names every cell, but a block reaches only its own realm's: each
/// access requires its cell's `Transaction(R)`, which only that realm's block discharges. So a
/// top naming another realm's cell neither refuses the block nor joins that cell to its store.
#[rstest]
#[case::named_block(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
    stock: Cell(Int, Inventory) := 0
    other: Cell(Int) := 0
    def add(n: Int) causes WriteCell(*):
        stock += n
    with begin(Inventory):
        add(1)
    await_final(stock) + await_final(other)
"}, 1)]
#[case::default_block(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
    stock: Cell(Int, Inventory) := 0
    other: Cell(Int) := 0
    def add(n: Int) causes WriteCell(*):
        other += n
    with begin():
        add(1)
    await_final(other) * 10 + await_final(stock)
"}, 10)]
#[case::both_realms(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
    stock: Cell(Int, Inventory) := 0
    other: Cell(Int) := 0
    def add_stock(n: Int) causes WriteCell(*):
        stock += n
    def add_other(n: Int) causes WriteCell(*):
        other += n
    for n in [1, 2]:
        with begin(Inventory):
            add_stock(n)
        with begin():
            add_other(n * 10)
    await_final(stock) + await_final(other)
"}, 33)]
fn a_declared_top_reaches_only_its_blocks_realm(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A transaction's disjoint captured write and explicit loan share one root
/// but reach distinct fields. Whole-cell storage still commits both writes.
#[rstest]
#[case::direct(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int)):
        stock.a := 7
        other := 9
    with begin():
        update(&stock.b)
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::forwarded(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def set_a(n: Int):
        stock.a := n
    def update(other: Mut(Int)):
        set_a(7)
        other := 9
    with begin():
        update(&stock.b)
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::callback(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def set_a(n: Int):
        stock.a := n
    def update(other: Mut(Int), callback):
        callback(7)
        other := 9
    with begin():
        update(&stock.b, set_a)
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::declared_root_bound(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(n: Int) causes only WriteCell(stock):
        stock.a := n
    with begin():
        update(7)
        stock.b := 9
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::nested_lent_region(indoc! {r#"
    stock: Cell({a: Int, pair: {b: Int, c: Int}}) := (a=1, pair=(b=2, c=3))
    def update(other: Mut({b: Int, c: Int})):
        stock.a := 7
        other.b := 9
    with begin():
        update(&stock.pair)
    final = await_final(stock)
    final.a * 10 + final.pair.b
"#})]
#[case::declared_field_bound(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int), n: Int) requires Transaction, ReadCell(stock.a) causes only WriteCell(stock.a):
        stock.a += n
        other := 9
    with begin():
        update(&stock.b, 6)
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::declared_field_exclusion(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def set_a(n: Int) causes only (WriteCell(*) except WriteCell(stock.b)):
        stock.a := n
    with begin():
        set_a(7)
        stock.b := 9
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
#[case::declared_list(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(n: Int) requires Transaction, ReadCell(stock.a, stock.b) causes only WriteCell(stock.a, stock.b):
        stock.a += n
        stock.b += n + 1
    with begin():
        update(6)
    final = await_final(stock)
    final.a * 10 + final.b
"#})]
fn footprint_disjoint_capture(#[case] code: &str) {
    check_scalar(code, Value::int(79));
}

#[test]
fn footprint_overlapping_capture_is_rejected() {
    check_compile_error(
        indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        def update(other: Mut(Int)):
            stock.a := 7
            other := 9
        with begin():
            update(&stock.a)
        await_final(stock)
    "#},
        "reached twice",
    );
}

/// A function whose result is its argument, at its argument's type, ahead of each program below.
/// A key bound to `key(𝑒)` is named by its binder, where a key bound to an atom reads as the atom
/// itself (`access_key` in `src/ccl/infer/context.rs`): these tests read keys the footprint names
/// by their binder.
const KEY: &str = indoc! {"
    def key(n):
        n

"};

/// A captured access and an explicit loan may use distinct symbolic keys.
#[rstest]
#[case::write(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(other: Mut(Int)):
        stock[a] := 7
        other := 9
    with begin():
        update(&stock[b])
    await_final(stock)
"#})]
#[case::callback(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def set_a(n: Int):
        stock[a] := n
    def update(other: Mut(Int), callback):
        callback(7)
        other := 9
    with begin():
        update(&stock[b], set_a)
    await_final(stock)
"#})]
#[case::compound_varying_source(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(other: Mut(Int), n: Int):
        stock[a]! += n
        other := 9
    for n in [2, 4]:
        with begin():
            update(&stock[b], n)
    await_final(stock)
"#})]
#[case::compound_unused_source_item(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(other: Mut(Int)):
        stock[a]! += 2
        other := 9
    for n in [1, 2, 3]:
        with begin():
            update(&stock[b])
    await_final(stock)
"#})]
#[case::compound_write_beside_a_captured_write(indoc! {r#"
    stock: Cell(Array(2, Int)) := [6, 2]
    a = key(0)
    b = key(1)
    def set_b() => Int:
        stock[b] := 9
        1
    with begin():
        stock[a]! += set_b()
    await_final(stock)
"#})]
#[case::formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(k, other: Mut(Int)):
        stock[k] := 7
        other := 9
    with begin():
        update(a, &stock[b])
    await_final(stock)
"#})]
#[case::forwarded_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def set_at(k):
        stock[k] := 7
    def update(k, other: Mut(Int)):
        set_at(k)
        other := 9
    with begin():
        update(a, &stock[b])
    await_final(stock)
"#})]
#[case::second_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(other: Mut(Int), k):
        stock[k]! += 6
        other := 9
    with begin():
        update(&stock[b], a)
    await_final(stock)
"#})]
#[case::formal_key_through_callback(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def set_at(k):
        stock[k] := 7
    def invoke(f, k):
        f(k)
    def update(k, other: Mut(Int)):
        invoke(set_at, k)
        other := 9
    with begin():
        update(a, &stock[b])
    await_final(stock)
"#})]
#[case::factory_parameter(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def factory(k):
        def update(other: Mut(Int)):
            stock[k] := 7
            other := 9
        update
    update = factory(a)
    with begin():
        update(&stock[b])
    await_final(stock)
"#})]
#[case::factory_parameter_list(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def factory(n: Int, k):
        def update(other: Mut(Int)):
            stock[k]! += n
            other := 9
        update
    update = factory(6, a)
    with begin():
        update(&stock[b])
    await_final(stock)
"#})]
#[case::compound_write_beside_a_write_at_a_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [6, 2]
    a = key(0)
    b = key(1)
    def set_at(k) => Int:
        stock[k] := 9
        1
    with begin():
        stock[a]! += set_at(b)
    await_final(stock)
"#})]
#[case::declared_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(k, other: Mut(Int)) causes only WriteCell(stock[k]):
        stock[k] := 7
        other := 9
    with begin():
        update(a, &stock[b])
    await_final(stock)
"#})]
#[case::declared_captured_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    alias = a
    b = key(1)
    def update(other: Mut(Int)) causes only WriteCell(stock[alias]):
        stock[a] := 7
        other := 9
    with begin():
        update(&stock[b])
    await_final(stock)
"#})]
#[case::declared_shadowing_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    k: Cell(Int) := 0
    a = key(0)
    b = key(1)
    def update(k, other: Mut(Int)) causes only WriteCell(stock[k]):
        stock[k] := 7
        other := 9
    with begin():
        update(a, &stock[b])
    await_final(stock)
"#})]
fn footprint_symbolic_disjoint_capture(#[case] code: &str) {
    assert_eq!(
        index_int_entries(final_mut_var_value(&format!("{KEY}{code}"))),
        [(0, 7), (1, 9)]
    );
}

/// An `Array(_, Int)` value's entries, in key order.
fn index_int_entries(value: Value) -> Vec<(u64, i64)> {
    let Value::Function(bindings) = value else {
        panic!("expected a collection, got {value:?}")
    };
    let mut entries: Vec<_> = bindings
        .into_iter()
        .map(|b| match (b.input, b.output) {
            (Value::Int(k), Value::Int(v)) => (k.to_u64().unwrap(), v.to_i64().unwrap()),
            pair => panic!("expected a list index and an Int, got {pair:?}"),
        })
        .collect();
    entries.sort();
    entries
}

/// A function parameter has one type for all its calls, so the callbacks passed at both calls
/// reach each call's footprint: each call is refused for the entry the other call's callback
/// writes, though its own does not. The refusal over-approximates; no access is missed. An
/// unannotated parameter's binder is not named, so its keys are not restated at its formals,
/// and CHL has no written function type with a loan parameter to name one.
#[test]
fn footprint_callbacks_through_one_parameter_share_its_effects() {
    let code = indoc! {r#"
        stock: Cell(Array(2, Int)) := [1, 2]
        a = key(0)
        b = key(1)
        def set_a():
            stock[a] := 7
        def set_b():
            stock[b] := 8
        def apply(k, cb, other: Mut(Int)):
            cb()
            other := 9
        def twice(f):
            f(a, set_a, &stock[b])
            f(b, set_b, &stock[a])
        with begin():
            twice(apply)
        await_final(stock)
    "#};
    check_compile_error(&format!("{KEY}{code}"), "reached twice");
}

/// Indexed writes in a block that involve no capture or loan.
#[rstest]
#[case::compound_in_a_loop(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    for n in [1, 2]:
        with begin():
            stock[a]! += n
    sum(await_final(stock))
"#}, 6)]
#[case::entry_from_an_entry(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 5]
    a = key(0)
    b = key(1)
    with begin():
        stock[b] := stock[a]! + 1
    sum(await_final(stock))
"#}, 3)]
#[case::guarded_read_and_two_cells(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    other: Cell(Int) := 0
    a = key(0)
    for n in [1, 2]:
        with begin():
            if stock[a]! < 10:
                stock[a] := stock[a]! + n
            other := n
    sum(await_final(stock)) * 10 + await_final(other)
"#}, 62)]
fn indexed_block_writes_without_a_capture(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{KEY}{code}"), Value::int(expected));
}

const SYMBOLIC_COMPOUND_CAPTURE: &str = indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    def update(other: Mut(Int)):
        stock[a]! += 6
        other := 9
    with begin():
        update(&stock[b])
    await_final(stock)
"#};

#[test]
fn footprint_symbolic_compound_capture_typechecks() {
    use cambra::ccl::context::{Phase, compile_to};
    let inferred = compile_to(
        &LoadedProgram::test(format!("{KEY}{SYMBOLIC_COMPOUND_CAPTURE}")),
        Phase::Infer,
    )
    .expect("the immutable alias of the compound-write key remains in scope");
    fn block(e: &cambra::ccl::Expr) -> Option<String> {
        if matches!(e.node, cambra::ccl::TypedExprNode::Begin { .. }) {
            return Some(e.capabilities.to_string());
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = block(c);
            }
        });
        found
    }
    let clauses = block(&inferred).expect("a transaction block");
    assert!(clauses.contains("ReadCell(stock[a])"), "{clauses}");
    assert!(clauses.contains("WriteCell(stock[a])"), "{clauses}");
}

/// Indexed writes in a block that involve no capture or loan.
#[rstest]
#[case::compound_in_a_loop(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    for n in [1, 2]:
        with begin():
            stock[a]! += n
    sum(await_final(stock))
"#}, 6)]
#[case::write_from_a_read(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    b = key(1)
    with begin():
        stock[b] := stock[a]! + 1
    sum(await_final(stock))
"#}, 3)]
#[case::read_in_an_if_then_two_cells(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    log: Cell(Int) := 0
    a = key(0)
    for n in [1, 2]:
        with begin():
            if stock[a]! >= 1:
                log += 1
            stock[a] := n
            log += 10
    sum(await_final(stock)) * 100 + await_final(log)
"#}, 422)]
#[timeout(Duration::from_secs(10))]
fn indexed_writes_in_a_block(#[case] code: &str, #[case] expected: i64) {
    check_scalar(&format!("{KEY}{code}"), Value::int(expected));
}

#[test]
fn footprint_symbolic_compound_capture_commits() {
    footprint_symbolic_disjoint_capture(SYMBOLIC_COMPOUND_CAPTURE);
}

/// A parameter key discharges at the actual argument of its call.
#[test]
fn footprint_formal_key_reaches_the_transaction_at_its_actual() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = format!(
        "{KEY}{}",
        indoc! {r#"
        stock: Cell(Array(2, Int)) := [1, 2]
        a = key(0)
        def set_at(k):
            stock[k]! += 6
        def forward(i):
            set_at(i)
        with begin():
            forward(a)
        await_final(stock)
    "#}
    );
    assert_eq!(
        index_int_entries(final_mut_var_value(&code)),
        [(0, 7), (1, 2)]
    );
    let inferred = compile_to(&LoadedProgram::test(&code), Phase::Infer)
        .expect("the parameter key discharges at the call");
    fn check(e: &cambra::ccl::Expr) -> bool {
        if matches!(e.node, cambra::ccl::TypedExprNode::Begin { .. }) {
            let clauses = e.capabilities.to_string();
            assert!(clauses.contains("ReadCell(stock[a])"), "{clauses}");
            assert!(clauses.contains("WriteCell(stock[a])"), "{clauses}");
            return true;
        }
        e.any_child(check)
    }
    assert!(check(&inferred), "a transaction block");
}

/// A guard proves a formal's actual key distinct from a lent one. The planner does not yet order
/// a write reached through a call under the guard, so this checks inference only.
#[test]
fn footprint_symbolic_guarded_formal_key() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = format!(
        "{KEY}{}",
        indoc! {r#"
        stock: Cell(Array(2, Int)) := [1, 2]
        def update(k, other: Mut(Int)):
            stock[k] := 7
            other := 9
        def edit(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
            a = key(i)
            b = key(j)
            if a != b:
                update(a, &stock[b])
            0
        with begin():
            edit(0, 1)
        await_final(stock)
    "#}
    );
    compile_to(&LoadedProgram::test(&code), Phase::Infer)
        .expect("guard proves the actual keys disjoint");
}

/// A guard proves two keys distinct where their values are unknown. The keys must be local to
/// `edit`, so `update` captures them as a closure; the planner does not yet order a write
/// reached through a function value, so this checks inference only.
#[test]
fn footprint_symbolic_guarded_capture() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = format!(
        "{KEY}{}",
        indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    def edit(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        a = key(i)
        b = key(j)
        def update(other: Mut(Int)):
            stock[a] := 7
            other := 9
        if a != b:
            update(&stock[b])
        0
    with begin():
        edit(0, 1)
    await_final(stock)
"#}
    );
    compile_to(&LoadedProgram::test(&code), Phase::Infer)
        .expect("the guard proves the keys disjoint");
}

#[rstest]
#[case::same_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    def update(other: Mut(Int)):
        stock[a] := 7
        other := 9
    with begin():
        update(&stock[a])
    await_final(stock)
"#})]
#[case::unknown_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    def edit(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        a = key(i)
        b = key(j)
        def update(other: Mut(Int)):
            stock[a] := 7
            other := 9
        update(&stock[b])
    with begin():
        edit(0, 1)
    await_final(stock)
"#})]
#[case::callee_local_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    def update(k: {Int where 0 <= _ and _ < 2}, other: Mut(Int)):
        a = key(k)
        stock[a] := 7
        other := 9
    b = key(1)
    with begin():
        update(0, &stock[b])
    await_final(stock)
"#})]
#[case::same_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    def update(k, other: Mut(Int)):
        stock[k] := 7
        other := 9
    with begin():
        update(a, &stock[a])
    await_final(stock)
"#})]
#[case::unknown_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    def update(k, other: Mut(Int)):
        stock[k] := 7
        other := 9
    def edit(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        a = key(i)
        b = key(j)
        update(a, &stock[b])
    with begin():
        edit(0, 1)
    await_final(stock)
"#})]
#[case::same_factory_parameter(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    a = key(0)
    def factory(k):
        def update(other: Mut(Int)):
            stock[k] := 7
            other := 9
        update
    update = factory(a)
    with begin():
        update(&stock[a])
    await_final(stock)
"#})]
#[case::factory_local_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    b = key(1)
    def factory(k: {Int where 0 <= _ and _ < 2}):
        a = key(k)
        def update(other: Mut(Int)):
            stock[a] := 7
            other := 9
        update
    update = factory(0)
    with begin():
        update(&stock[b])
    await_final(stock)
"#})]
fn footprint_symbolic_overlap_is_refused(#[case] code: &str) {
    check_compile_error(&format!("{KEY}{code}"), "reached twice");
}

/// A captured read-modify-write reads as well as writes its field. It does
/// not reach a disjoint lent field.
#[rstest]
#[case::compound(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int)):
        stock.a += 6
        other += 7
    with begin():
        update(&stock.b)
    final = await_final(stock)
    final.a * 10 + final.b
"#}, 79)]
#[case::read_only_capture(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=7, b=2)
    def update(other: Mut(Int)):
        other := stock.a + 2
    with begin():
        update(&stock.b)
    final = await_final(stock)
    final.a * 10 + final.b
"#}, 79)]
#[case::before_and_after_a_write(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def advance(p: Mut(Int)) => Int:
        p := 7
        0
    out: Feed(Int)
    with begin():
        before = stock.a
        moved = advance(&stock.a)
        out << before * 100 + moved + stock.a
    sum(out)
"#}, 107)]
/// A copy of a read selects from it as the read would: `update` reads only `stock.a`.
#[case::copy_selecting_another_field(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int)):
        snapshot = stock
        other := snapshot.a + 1
    with begin():
        update(&stock.b)
    final = await_final(stock)
    final.a * 10 + final.b
"#}, 12)]
fn footprint_projected_read_and_write(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[rstest]
#[case::same_field(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int)):
        other := stock.a + 1
    with begin():
        update(&stock.a)
    await_final(stock)
"#})]
#[case::copy_used_whole(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def total(p: {a: Int, b: Int}) => Int:
        p.a + p.b
    def update(other: Mut(Int)):
        snapshot = stock
        other := total(snapshot)
    with begin():
        update(&stock.b)
    await_final(stock)
"#})]
#[case::place_declared_from_a_read(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(other: Mut(Int)):
        local: Mut({a: Int, b: Int}) := stock
        other := local.a + 1
    with begin():
        update(&stock.b)
    await_final(stock)
"#})]
fn footprint_projected_read_overlap_is_rejected(#[case] code: &str) {
    check_compile_error(code, "reached twice");
}

/// Each run owns a separate cell. A function crossing a module boundary can lend
/// its private cell's content to an ordinary Mut helper in the caller's transaction.
#[test]
fn root_cells_belong_to_each_run() {
    let inventory = indoc! {r#"
        stock: Cell(Int) := 100
        def adjust(p: Mut(Int), qty: Int) => Int:
            p -= qty
            p
        pub def reserve(qty: Int) => Int requires Transaction:
            adjust(&stock, qty)
    "#};
    let root = indoc! {r#"
        run inventory as a
        run inventory as b
        total: Cell(Int) := 0
        with begin():
            total := a::reserve(3) * 1000 + b::reserve(4)
        await_final(total)
    "#};
    check_program_scalar(
        &super::modules::program(root, &[("inventory", inventory)]),
        Value::int(97096),
    );
}

#[test]
fn cell_ref_identity_survives_value_flow() {
    check_scalar(
        indoc! {"
            balance: Cell(Int) := 0
            reserve: Cell(Int) := 0
            def same(r: Ref(Int)) => Bool:
                r == ref(balance)
            saved = (picked=ref(balance), other=ref(reserve))
            same(saved.picked) and not same(saved.other)
        "},
        Value::Bool(true),
    );
}

/// A filter that compares with `ref(x)` holds the reference in the filtered collection's type,
/// which outlives the cells' scope when the collection is the program's result. Inference
/// leaves each reference as its cell's address, so the type names no cell's binder.
#[rstest]
#[case::selected_reference(
    "rs = [ref(a), ref(b)]\n[1 if r == ref(a) else 2 for r in rs if r != ref(b)]",
    &[1]
)]
#[case::distinct_references("[x for x in [1, 2, 3] if ref(a) != ref(b)]", &[1, 2, 3])]
#[case::equal_references("[x for x in [1, 2, 3] if ref(a) == ref(b)]", &[])]
fn a_filter_comparing_references_is_a_programs_result(
    #[case] result: &str,
    #[case] expected: &[i64],
) {
    let code = format!("a: Cell(Int) := 0\nb: Cell(Int) := 0\n{result}\n");
    check_collection_tile(&code, make_int_list(expected));
}

/// A filtered collection of references is the program's result, its type holding `ref(b)`.
#[test]
fn a_filtered_collection_of_references_is_a_programs_result() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        rs = [ref(a), ref(b)]
        [r for r in rs if r != ref(b)]
    "};
    compile_to(&LoadedProgram::test(code), Phase::Convert)
        .expect("the result's type names each cell by its site");
}

#[test]
fn cell_ref_site_types_join_through_function_calls() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 0
            reserve: Cell(Int) := 1
            def select(flag: Bool) => Ref(Int):
                ref(stock) if flag else ref(reserve)
            def identity(r: Ref(Int)) => Ref(Int):
                r
            a = identity(select(True))
            b = identity(select(False))
            a == ref(stock) and b == ref(reserve) and a != b
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_inference_preserves_all_possible_sites() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {"
        stock: Cell(Int) := 0
        reserve: Cell(Int) := 0
        def select(flag: Bool) => Ref(Int):
            ref(stock) if flag else ref(reserve)
        def identity(r: Ref(Int)) => Ref(Int):
            r
        selected = identity(select(True))
        selected == ref(stock)
    "};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer)
        .expect("reference annotations infer the address type");
    let sites = cambra::ccl::place::root_cell_sites(&inferred);
    let selected = inferred
        .chain_binders()
        .into_iter()
        .find(|b| b.name.base() == "selected")
        .expect("selected binder");
    let Type::Nominal(decl, args) = &selected.ty else {
        panic!("Ref is nominal: {}", selected.ty);
    };
    assert!(decl.is_reference());
    let Type::Variant(arms, _) = &args[2] else {
        panic!("Ref carries a variant address: {}", args[2]);
    };
    assert_eq!(arms.len(), 2);
    for (_, label) in sites {
        assert!(arms.iter().any(|(key, payload)| {
            key == &cambra::ccl::FieldKey::Name(label.clone())
                && *payload == Type::Base(BaseType::Unit)
        }));
    }
}

#[test]
fn cell_refs_from_distinct_runs_are_distinct() {
    let inventory = indoc! {"
        stock: Cell(Int) := 0
        pub def reference() => Ref(Int):
            ref(stock)
    "};
    let root = indoc! {"
        run inventory as a
        run inventory as b
        a::reference() == a::reference() and a::reference() != b::reference()
    "};
    check_program_scalar(
        &super::modules::program(root, &[("inventory", inventory)]),
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_annotation_names_its_realm() {
    check_scalar(
        indoc! {"
            import std::txn
            type Inventory = {}
            instance txn::Realm(Inventory)
            stock: Cell(Int, Inventory) := 0
            r: Ref(Int, Inventory) = ref(stock)
            r == ref(stock)
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_inside_a_nominal_type_declaration() {
    check_scalar(
        indoc! {"
            import std::txn
            type Inventory = {}
            instance txn::Realm(Inventory)
            type Holder = Ref(Int, Inventory)
            stock: Cell(Int, Inventory) := 0
            held: Holder = Holder::new(ref(stock))
            Holder::extract(held) == ref(stock)
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_follow_forward_declarations_and_aliases() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {"
        Alias = Inner
        type Outer = Alias
        type Inner = Ref(Int)
        stock: Cell(Int) := 1
        reserve: Cell(Int) := 2
        def unpack(h: Outer) => Ref(Int):
            Inner::extract(Outer::extract(h))
        a: Outer = Outer::new(Inner::new(ref(stock)))
        b: Outer = Outer::new(Inner::new(ref(reserve)))
        def choose(flag: Bool) => Outer:
            a if flag else b
        joined: Outer = choose(True)
        unpack(a) == ref(stock) and unpack(b) == ref(reserve) and unpack(joined) == ref(stock)
    "};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer)
        .expect("nested declarations abstract over the omitted reference arguments");
    let binders = inferred.chain_binders();
    let site_args = |name: &str| {
        let binding = binders.iter().find(|b| b.name.base() == name).unwrap();
        let Type::Nominal(decl, args) = &binding.ty else {
            panic!("nominal Outer: {}", binding.ty);
        };
        assert_eq!(decl.name, "Outer");
        assert!(decl.written_params().is_empty());
        assert_eq!(decl.params().len(), 1);
        let Type::Variant(arms, _) = &args[0] else {
            panic!("reference address type: {}", args[0]);
        };
        arms.iter()
            .map(|(tag, _)| tag.clone())
            .collect::<std::collections::BTreeSet<_>>()
    };
    let (a, b, joined) = (site_args("a"), site_args("b"), site_args("joined"));
    assert_eq!(a.len(), 1);
    assert_eq!(b.len(), 1);
    assert!(a.is_disjoint(&b));
    assert_eq!(joined, a.union(&b).cloned().collect());
    check_scalar(code, Value::Bool(true));
}

#[test]
fn cell_ref_constructor_fields_have_independent_anonymous_parameters() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {r#"
        type Pair(T) = {label: T, left: Ref(Int), right: Ref(Int)}
        stock: Cell(Int) := 1
        reserve: Cell(Int) := 2
        pair: Pair(String) = Pair::new((label="pair", left=ref(stock), right=ref(reserve)))
        p = Pair::extract(pair)
        p.left == ref(stock) and p.right == ref(reserve)
    "#};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer)
        .expect("each omitted argument introduces its own parameter");
    let pair = inferred
        .chain_binders()
        .into_iter()
        .find(|b| b.name.base() == "pair")
        .expect("pair binder");
    let Type::Nominal(decl, args) = &pair.ty else {
        panic!("nominal Pair: {}", pair.ty);
    };
    assert_eq!(decl.written_params().len(), 1);
    assert_eq!(args.len(), 3);
    assert_ne!(args[1], args[2]);
    assert!(matches!(&args[1], Type::Variant(arms, _) if arms.len() == 1));
    assert!(matches!(&args[2], Type::Variant(arms, _) if arms.len() == 1));
    check_scalar(code, Value::Bool(true));
}

/// Each use of an alias that omits nominal arguments introduces its own anonymous parameters.
#[test]
fn cell_ref_alias_uses_have_independent_anonymous_parameters() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {"
        Held = Ref(Int)
        type Pair = {left: Held, right: Held}
        stock: Cell(Int) := 1
        reserve: Cell(Int) := 2
        pair: Pair = Pair::new((left=ref(stock), right=ref(reserve)))
        p = Pair::extract(pair)
        p.left == ref(stock) and p.right == ref(reserve)
    "};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer)
        .expect("each use of the alias introduces its own parameters");
    let pair = inferred
        .chain_binders()
        .into_iter()
        .find(|b| b.name.base() == "pair")
        .expect("pair binder");
    let Type::Nominal(decl, args) = &pair.ty else {
        panic!("nominal Pair: {}", pair.ty);
    };
    assert!(decl.written_params().is_empty());
    assert_eq!(args.len(), 2);
    assert_ne!(args[0], args[1]);
    assert!(matches!(&args[0], Type::Variant(arms, _) if arms.len() == 1));
    assert!(matches!(&args[1], Type::Variant(arms, _) if arms.len() == 1));
    check_scalar(code, Value::Bool(true));
}

#[test]
fn cell_ref_anonymous_parameters_work_in_methods() {
    check_scalar(
        indoc! {"
            type Holder = Ref(Int)
            def Holder::reference(self) => Ref(Int):
                Holder::extract(self)
            stock: Cell(Int) := 0
            reserve: Cell(Int) := 0
            a: Holder = Holder::new(ref(stock))
            b: Holder = Holder::new(ref(reserve))
            a.reference() == ref(stock) and b.reference() == ref(reserve)
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_cross_module_boundaries() {
    let inventory = indoc! {"
        pub Alias = Ref(Int)
        pub type Holder = Alias
        stock: Cell(Int) := 0
        pub def holder() => Holder:
            Holder::new(ref(stock))
    "};
    let root = indoc! {"
        run inventory as a
        run inventory as b
        type Wrapped = a::Holder
        type Other = a::Alias
        x = Wrapped::new(a::holder())
        y = Wrapped::new(b::holder())
        left = a::Holder::extract(Wrapped::extract(x))
        right = a::Holder::extract(Wrapped::extract(y))
        z = Other::new(left)
        Other::extract(z) == left and left != right
    "};
    check_program_scalar(
        &super::modules::program(root, &[("inventory", inventory)]),
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_in_comparison_instances() {
    check_scalar(
        indoc! {"
            type Holder = Ref(Int)
            instance Equatable(Holder, Holder)
            stock: Cell(Int) := 0
            reserve: Cell(Int) := 0
            a = Holder::new(ref(stock))
            b = Holder::new(ref(reserve))
            a == Holder::new(ref(stock)) and a != b
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_in_declared_trait_instances() {
    check_scalar(
        indoc! {"
            type Holder = Ref(Int)
            trait Marked(T)
            instance Marked(Holder)
            def accept(T, x: T) => Int requires Marked(T):
                1
            stock: Cell(Int) := 0
            reserve: Cell(Int) := 0
            accept(Holder::new(ref(stock))) + accept(Holder::new(ref(reserve)))
        "},
        Value::int(2),
    );
}

#[test]
fn cell_ref_anonymous_parameters_join_at_a_cell() {
    check_scalar(
        indoc! {"
            type Holder = Ref(Int)
            stock: Cell(Int) := 0
            reserve: Cell(Int) := 0
            saved: Cell(Holder) := Holder::new(ref(stock))
            with begin():
                saved := Holder::new(ref(reserve))
            Holder::extract(await_final(saved)) == ref(reserve)
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_in_multiple_constructors() {
    check_scalar(
        indoc! {"
            type Held:
                some(Ref(Int))
                none
            stock: Cell(Int) := 0
            def choose(flag: Bool) => Held:
                Held::some(ref(stock)) if flag else Held::none
            def check(h: Held) => Bool:
                match h:
                    case Held::some(r):
                        r == ref(stock)
                    case Held::none:
                        False
            check(choose(True)) and not check(choose(False))
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_survive_written_requirements() {
    check_scalar(
        indoc! {"
            type Holder(T) requires Equatable(T, T) = {value: T, r: Ref(Int)}
            def contains(T, h: Holder(T), value: T) => Bool:
                Holder::extract(h).value == value
            stock: Cell(Int) := 0
            held: Holder(Int) = Holder::new((value=1, r=ref(stock)))
            contains(held, 1) and Holder::extract(held).r == ref(stock)
        "},
        Value::Bool(true),
    );
}

#[test]
fn cell_ref_anonymous_parameters_in_family_index_require_a_named_type() {
    check_compile_error(
        indoc! {"
            type Holder = Ref(Int)
            type Indexed(V: Holder => Type) = (h: Holder) |=> V(h)
            1
        "},
        "the index type of `Indexed`'s family parameter `V` leaves out nominal arguments",
    );
}

#[test]
fn cell_ref_anonymous_parameters_in_run_type_arguments() {
    let passthrough = indoc! {"
        param T
        param value: T
        pub def get() => T:
            value
    "};
    let root = indoc! {"
        type Holder = Ref(Int)
        stock: Cell(Int) := 0
        run passthrough(T=Holder, value=Holder::new(ref(stock))) as p
        Holder::extract(p::get()) == ref(stock)
    "};
    check_program_scalar(
        &super::modules::program(root, &[("passthrough", passthrough)]),
        Value::Bool(true),
    );
}

/// `Ref(V)` names the default realm, so a holder of it takes no reference in another realm, and
/// a holder generic in its realm does not join references in two.
#[rstest]
#[case::default_realm(
    "type Holder = Ref(Int)",
    "Holder::new(ref(a)) if flag else Holder::new(ref(b))",
    "expected std::txn::Default, found Retail"
)]
#[case::written_realm(
    "type Holder(R) = Ref(Int, R)",
    "Holder::new(ref(a)) if flag else Holder::new(ref(b))",
    "different arguments of an invariant parameter"
)]
fn cell_ref_holders_do_not_join_distinct_realms(
    #[case] holder: &str,
    #[case] choice: &str,
    #[case] expected: &str,
) {
    let code = formatdoc! {"
        import std::txn
        type Retail = {{}}
        type Wholesale = {{}}
        instance txn::Realm(Retail)
        instance txn::Realm(Wholesale)
        {holder}
        a: Cell(Int, Retail) := 0
        b: Cell(Int, Wholesale) := 0
        def choose(flag: Bool):
            {choice}
        choose(True)
    "};
    check_compile_error(&code, expected);
}

#[rstest]
#[case::bare_hole("type Bad = _")]
#[case::explicit_hole_in_ref("type Bad = Ref(_)")]
#[case::hole_in_explicit_generic("type Bad = Option(_)")]
fn cell_ref_anonymous_parameters_do_not_generalize_explicit_holes(#[case] decl: &str) {
    let code = format!("{decl}\n1");
    check_compile_error(&code, "a constructor's parameter type is written in full");
}

#[test]
fn cell_ref_can_be_passed_beside_a_borrow_of_its_cell() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 0
            def update(p: Mut(Int), r: Ref(Int)):
                p += 1 if r == ref(stock) else 2
            with begin():
                update(&stock, ref(stock))
            await_final(stock)
        "},
        Value::int(1),
    );
}

/// A whole write of a record cell in a `match` arm becomes its fields' writes inside the arm,
/// which the block orders as it does an `if` arm's.
#[test]
fn a_record_cell_write_in_a_match_arm_commits() {
    check_scalar(
        indoc! {"
            type Held:
                some(Int)
                none
            stock: Cell({a: Int, b: Int}) := (a=0, b=0)
            held = Held::some(1)
            with begin():
                match held:
                    case Held::some(x):
                        stock := (a=x, b=5)
                    case Held::none:
                        pass
            final = await_final(stock)
            final.a * 10 + final.b
        "},
        Value::int(15),
    );
}

/// A reference formed in place is written and lent through as one held in a variable is.
#[test]
fn a_reference_formed_in_place_writes_and_lends_its_cell() {
    check_scalar(
        indoc! {"
            stock: Cell({available: Int, reserved: Int}) := (available=0, reserved=0)
            def add(p: Mut(Int)):
                p += 2
            with begin():
                *ref(stock) := (available=1, reserved=5)
                ref(stock)->available += 1
                add(&ref(stock)->reserved)
                snapshot = *ref(stock)
                ref(stock)->available := snapshot.available * 10 + snapshot.reserved
            await_final(stock).available
        "},
        Value::int(27),
    );
}

/// `*ref(stock)` is a read through a reference, as `*saved` is: both read the cell, whole or
/// projected.
#[test]
fn a_dereference_of_a_direct_or_stored_reference_reads_its_cell() {
    check_scalar(
        indoc! {"
            stock: Cell({available: Int, reserved: Int}) := (available=1, reserved=5)
            saved = ref(stock)
            current = with begin():
                (*ref(stock)).available * 100 + ref(stock)->reserved * 10 + saved->available
            current
        "},
        Value::int(151),
    );
}

#[rstest]
#[case::stored_ref(indoc! {"
    stock: Cell(Int) := 0
    saved = ref(stock)
    with begin():
        *saved += 1
    await_final(stock)
"}, 1)]
#[case::whole(indoc! {"
    a: Cell(Int) := 10
    b: Cell(Int) := 20
    flag: Cell(Bool) := False
    with begin():
        r = ref(a) if flag else ref(b)
        *r := 30
        *r += 2
    await_final(a) * 100 + await_final(b)
"}, 1032)]
#[case::whole_record(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=0, b=0)
    saved = ref(stock)
    with begin():
        *saved := (a=1, b=5)
    final = await_final(stock)
    final.a * 10 + final.b
"}, 15)]
#[case::projected(indoc! {"
    a: Cell({n: Int, held: Int}) := (n=10, held=1)
    b: Cell({n: Int, held: Int}) := (n=20, held=2)
    flag: Cell(Bool) := False
    with begin():
        r = ref(a) if flag else ref(b)
        r->n += 3
        r->held := r->n
    final_a = await_final(a)
    final_b = await_final(b)
    final_a.n * 1000 + final_b.n * 10 + final_b.held
"}, 10253)]
#[case::lent(indoc! {"
    a: Cell(Int) := 10
    b: Cell(Int) := 20
    flag: Cell(Bool) := False
    def bump(p: Mut(Int)):
        p += 2
    def forward(p: Mut(Int)):
        bump(&p)
        p += 1
    with begin():
        r = ref(a) if flag else ref(b)
        forward(&*r)
    await_final(a) * 100 + await_final(b)
"}, 1023)]
#[case::lent_fields(indoc! {"
    a: Cell({n: Int, held: Int}) := (n=10, held=1)
    b: Cell({n: Int, held: Int}) := (n=20, held=2)
    flag: Cell(Bool) := True
    def swap_add(p: Mut(Int), q: Mut(Int)):
        p += q
        q += 3
    with begin():
        r = ref(a) if flag else ref(b)
        swap_add(&r->n, &r->held)
    final_a = await_final(a)
    final_a.n * 100 + final_a.held * 10 + await_final(b).held
"}, 1142)]
#[case::parameter_in_named_realm(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    a: Cell(Int, Billing) := 1
    b: Cell(Int, Billing) := 2
    def replace_value(r: Ref(Int, Billing), n: Int):
        *r := n
    def bump_ref(r: Ref(Int, Billing)):
        def bump(p: Mut(Int)):
            p += 1
        bump(&*r)
    r = ref(b)
    with begin(Billing):
        replace_value(r, 5)
        bump_ref(r)
    await_final(a) * 10 + await_final(b)
"}, 16)]
#[case::ordered_loop(indoc! {"
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    for n in [1, 2, 3]:
        with begin():
            r = ref(a) if n < 3 else ref(b)
            *r += n
    await_final(a) * 10 + await_final(b)
"}, 33)]
#[case::read_segments(indoc! {"
    a: Cell(Int) := 1
    r = ref(a)
    observed = with begin():
        before = a
        *r := 5
        after = a
        before * 10 + after
    observed
"}, 15)]
#[case::computed_operand_once(indoc! {"
    a: Cell({n: Int}) := (n=0)
    calls: Cell(Int) := 0
    def pick():
        calls += 1
        ref(a)
    with begin():
        pick()->n += 5
    await_final(calls) * 10 + await_final(a).n
"}, 15)]
#[case::keyed_write(indoc! {"
    a: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    b: Cell(Map(Int, Int)) := box(map([(1, 3)]))
    r = ref(b)
    with begin():
        (*r)[1] := 7
    sum(await_final(a)) * 10 + sum(await_final(b))
"}, 27)]
#[case::disjoint_refs(indoc! {"
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    r = ref(a)
    s = ref(b)
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        add(&*r, &*s)
    await_final(a) * 10 + await_final(b)
"}, 12)]
#[case::distinct_refs_under_guard(indoc! {"
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    flag: Cell(Bool) := True
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        r = ref(a) if flag else ref(b)
        s = ref(b) if flag else ref(a)
        if r != s:
            add(&*r, &*s)
    await_final(a) * 10 + await_final(b)
"}, 12)]
#[case::distinct_ref_parameters_under_guard(indoc! {"
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    done: Cell(Int) := 0
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    def both(r: Ref(Int), s: Ref(Int)) => Int:
        if r != s:
            add(&*r, &*s)
        1
    with begin():
        done := both(ref(a), ref(b))
        done += both(ref(a), ref(a))
    await_final(a) * 10 + await_final(b)
"}, 12)]
#[case::nested_reference(indoc! {"
    a: Cell({n: Int}) := (n=0)
    outer: Cell({target: Ref({n: Int})}) := (target=ref(a))
    r = ref(outer)
    with begin():
        r->target->n += 3
    await_final(a).n
"}, 3)]
#[case::direct_ref_lends_content(indoc! {"
    stock: Cell(Int) := 0
    def bump(p: Mut(Int)):
        p += 1
    with begin():
        bump(&*ref(stock))
    await_final(stock)
"}, 1)]
fn indirect_cell_ref_write_and_loan(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[test]
fn a_named_cell_clause_covers_a_reference_to_its_cell() {
    check_scalar(
        indoc! {r#"
        stock: Cell(Int) := 1
        r = ref(stock)
        def bump() requires Transaction, ReadCell(stock) causes WriteCell(stock):
            *r += 2
        with begin():
            bump()
        await_final(stock)
    "#},
        Value::int(3),
    );
}

#[rstest]
#[case::outside_transaction(indoc! {"
    a: Cell(Int) := 0
    r = ref(a)
    *r := 1
    await_final(a)
"}, "requires `Transaction` outside")]
#[case::wrong_realm(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    a: Cell(Int, Billing) := 0
    r = ref(a)
    with begin():
        *r := 1
    await_final(a)
"}, "requires `Transaction(Billing)`")]
#[case::overlapping_ref_loans(indoc! {"
    a: Cell(Int) := 0
    r = ref(a)
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        add(&*r, &a)
    await_final(a)
"}, "reached twice")]
#[case::overlapping_indirect_loans(indoc! {"
    a: Cell(Int) := 0
    r = ref(a)
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        add(&*r, &*r)
    await_final(a)
"}, "`*r` is reached twice in one call")]
#[case::computed_reference_loans(indoc! {"
    a: Cell({n: Int}) := {n: 0}
    def pick() => Ref({n: Int}):
        ref(a)
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        add(&pick()->n, &pick()->n)
    await_final(a)
"}, "a place is reached twice in one call")]
#[case::named_reference_write_mismatch(indoc! {"
    a: Cell(Int) := 0
    r = ref(a)
    with begin():
        *r := \"s\"
    await_final(a)
"}, "Type mismatch for write to the cell `*r`: expected Int, found String")]
#[case::computed_reference_write_mismatch(indoc! {"
    a: Cell({n: Int}) := {n: 0}
    def pick() => Ref({n: Int}):
        ref(a)
    with begin():
        pick()->n := \"s\"
    await_final(a)
"}, "Type mismatch for write to the cell a reference names: expected Int, found String")]
#[case::potentially_overlapping_ref_loans(indoc! {"
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    flag: Cell(Bool) := True
    def add(p: Mut(Int), q: Mut(Int)):
        p += 1
        q += 2
    with begin():
        r = ref(a) if flag else ref(b)
        s = ref(b) if flag else ref(a)
        add(&*r, &*s)
    await_final(a)
"}, "reached twice")]
#[case::captured_reference_write(indoc! {"
    a: Cell(Int) := 0
    r = ref(a)
    def update(p: Mut(Int), s: Ref(Int)):
        p += 1
        *s += 2
    with begin():
        update(&*r, r)
    await_final(a)
"}, "reached twice")]
#[case::nonreference(indoc! {"
    with begin():
        *3 := 1
    0
"}, "dereference of a reference")]
fn indirect_cell_ref_write_and_loan_diagnostics(#[case] code: &str, #[case] error: &str) {
    check_compile_error(code, error);
}

#[rstest]
#[case::projected(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def increment(r: Ref({a: Int, b: Int})) requires Transaction, ReadCell(r->a) causes only WriteCell(r->a):
        r->a += 5
    with begin():
        increment(ref(stock))
    final_stock = await_final(stock)
    final_stock.a * 10 + final_stock.b
"}, 62)]
#[case::whole(indoc! {"
    stock: Cell(Int) := 1
    def increment(r: Ref(Int)) requires Transaction, ReadCell(*r) causes only WriteCell(*r):
        *r += 5
    with begin():
        increment(ref(stock))
    await_final(stock)
"}, 6)]
#[case::named_realm(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    stock: Cell({a: Int, b: Int}, Billing) := (a=1, b=2)
    def increment(r: Ref({a: Int, b: Int}, Billing)) requires only Transaction(Billing), ReadCell(r->a) causes only WriteCell(r->a):
        r->a += 5
    with begin(Billing):
        increment(ref(stock))
    final_stock = await_final(stock)
    final_stock.a * 10 + final_stock.b
"}, 62)]
#[case::keyed(indoc! {"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2), (2, 3)]))
    def replace_value(r: Ref(Map(Int, Int)), k: Int) causes only WriteCell((*r)[k]):
        (*r)[k] := 7
    with begin():
        replace_value(ref(stock), 1)
    sum(await_final(stock))
"}, 10)]
#[case::nested(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def increment(r: Ref({target: Ref({a: Int, b: Int})})) causes only WriteCell(r->target->a):
        r->target->a += 5
    with begin():
        increment(ref(holder))
    final_stock = await_final(stock)
    final_stock.a * 10 + final_stock.b
"}, 62)]
#[case::nested_call(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def increment(r: Ref({a: Int, b: Int})) causes only WriteCell(r->a):
        r->a += 5
    def through_holder(r: Ref({target: Ref({a: Int, b: Int})})) causes only WriteCell(r->target->a):
        increment(r->target)
    with begin():
        through_holder(ref(holder))
    await_final(stock).a
"}, 6)]
#[case::nested_keyed(indoc! {"
    stock: Cell({items: Map(Int, Int)}) := (items=box(map([(1, 2), (2, 3)])))
    holder: Cell({cart: Ref({items: Map(Int, Int)})}) := (cart=ref(stock))
    def replace_value(s: Ref({cart: Ref({items: Map(Int, Int)})}), sku: Int) causes only WriteCell(s->cart->items[sku]):
        s->cart->items[sku] := 7
    with begin():
        replace_value(ref(holder), 1)
    sum(await_final(stock).items)
"}, 10)]
#[case::captured(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    r = ref(stock)
    def increment() causes only WriteCell(r->a):
        r->a += 5
    with begin():
        increment()
    await_final(stock).a
"}, 6)]
#[case::stored(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    holder: Cell(Ref({a: Int, b: Int})) := ref(stock)
    def increment() causes only WriteCell(holder->a):
        holder->a += 5
    with begin():
        increment()
    await_final(stock).a
"}, 6)]
#[case::callback(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    stock: Cell(Int, Billing) := 1
    def replace_value(r: Ref(Int, Billing)) => Int requires Transaction(Billing) causes only WriteCell(*r):
        *r := 7
        7
    def invoke(f: ((s: Ref(Int, Billing)) => Int requires Transaction(Billing) causes WriteCell(*s)), r: Ref(Int, Billing)):
        f(r)
    with begin(Billing):
        invoke(replace_value, ref(stock))
    await_final(stock)
"}, 7)]
#[case::nested_read(indoc! {"
    import std::txn
    type B = {}
    instance txn::Realm(B)
    stock: Cell({a: Int, b: Int}, B) := (a=1, b=2)
    holder: Cell({target: Ref({a: Int, b: Int}, B)}, B) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int}, B)}, B)) => Int requires only Transaction(B), ReadCell(r->target->a), ReadCell(r->target):
        r->target->a
    with begin(B):
        stock.b := f(ref(holder))
    await_final(stock).b
"}, 1)]
#[case::nested_read_through_a_copy(indoc! {"
    import std::txn
    type B = {}
    instance txn::Realm(B)
    stock: Cell({a: Int, b: Int}, B) := (a=1, b=2)
    holder: Cell({target: Ref({a: Int, b: Int}, B)}, B) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int}, B)}, B)) => Int requires only Transaction(B), ReadCell(r->target->a), ReadCell(r->target):
        t = r->target
        t->a
    with begin(B):
        stock.b := f(ref(holder))
    await_final(stock).b
"}, 1)]
#[case::nested_read_in_a_callee(indoc! {"
    import std::txn
    type B = {}
    instance txn::Realm(B)
    stock: Cell({a: Int, b: Int}, B) := (a=1, b=2)
    holder: Cell({target: Ref({a: Int, b: Int}, B)}, B) := (target=ref(stock))
    def g(r: Ref({target: Ref({a: Int, b: Int}, B)}, B)) => Int:
        r->target->a
    def f(r: Ref({target: Ref({a: Int, b: Int}, B)}, B)) => Int requires only Transaction(B), ReadCell(r->target->a), ReadCell(r->target):
        g(r)
    with begin(B):
        stock.b := f(ref(holder))
    await_final(stock).b
"}, 1)]
#[case::returned_function(indoc! {"
    import std::txn
    type B = {}
    instance txn::Realm(B)
    x: Cell(Int, B) := 1
    def mk() => ((s: Ref(Int, B)) => Int requires Transaction(B) causes WriteCell(*s)):
        def w(s: Ref(Int, B)) => Int requires Transaction(B) causes only WriteCell(*s):
            *s := 4
            4
        w
    with begin(B):
        mk()(ref(x))
    await_final(x)
"}, 4)]
#[case::returned_function_without_a_clause(indoc! {"
    import std::txn
    type B = {}
    instance txn::Realm(B)
    x: Cell(Int, B) := 1
    def mk() => ((s: Ref(Int, B)) => Int requires Transaction(B) causes WriteCell(*s)):
        def w(s: Ref(Int, B)) => Int:
            *s := 4
            4
        w
    with begin(B):
        mk()(ref(x))
    await_final(x)
"}, 4)]
#[case::double_dereference(indoc! {"
    stock: Cell(Int) := 1
    holder: Cell(Ref(Int)) := ref(stock)
    def replace_value(r: Ref(Ref(Int))) causes only WriteCell(**r):
        **r := 9
    with begin():
        replace_value(ref(holder))
    await_final(stock)
"}, 9)]
#[case::write_after_retarget(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(o->a), WriteCell(r->target):
        r->target := o
        r->target->a += 5
    with begin():
        f(ref(holder), ref(other))
    await_final(other).a
"}, 8)]
#[case::write_before_retarget(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(r->target->a), WriteCell(r->target):
        r->target->a += 5
        r->target := o
    with begin():
        f(ref(holder), ref(other))
    await_final(stock).a
"}, 6)]
#[case::write_through_a_copy_made_at_the_start(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(r->target->a), WriteCell(r->target):
        t = r->target
        r->target := o
        t->a += 5
    with begin():
        f(ref(holder), ref(other))
    await_final(stock).a
"}, 6)]
#[case::retarget_in_another_arm(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int}), c: Bool) causes only WriteCell(r->target->a), WriteCell(r->target):
        if c:
            r->target := o
        else:
            r->target->a += 5
    with begin():
        f(ref(holder), ref(other), False)
    await_final(stock).a
"}, 6)]
#[case::callee_reads_at_its_start(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def bump(r: Ref({target: Ref({a: Int, b: Int})})):
        r->target->a += 1
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(r->target->a), WriteCell(r->target):
        bump(r)
        r->target := o
    with begin():
        f(ref(holder), ref(other))
    await_final(stock).a
"}, 2)]
#[case::callee_after_retarget(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def bump(r: Ref({target: Ref({a: Int, b: Int})})):
        r->target->a += 1
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(o->a), WriteCell(r->target):
        r->target := o
        bump(r)
    with begin():
        f(ref(holder), ref(other))
    await_final(other).a
"}, 4)]
#[case::read_when_its_transaction_starts(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only RunTransaction, WriteCell(r->target->a), WriteCell(r->target):
        with begin():
            r->target := o
        with begin():
            r->target->a += 1
    f(ref(holder), ref(other))
    await_final(other).a
"}, 4)]
fn written_ref_capability(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

#[rstest]
#[case::wrong_field(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def increment(r: Ref({a: Int, b: Int})) causes only WriteCell(r->a):
        r->b += 5
    with begin():
        increment(ref(stock))
    await_final(stock)
"}, "WriteCell")]
#[case::non_ref(indoc! {"
    def increment(r: Int) causes WriteCell(*r):
        r + 1
    increment(1)
"}, "a reference capability requires a Ref value, and `r` is `Int`")]
#[case::unannotated(indoc! {"
    stock: Cell(Int) := 1
    def replace_value(r) causes only WriteCell(*r):
        *r := 5
    with begin():
        replace_value(ref(stock))
    await_final(stock)
"}, "`r` needs a `Ref` annotation")]
#[case::missing_field(indoc! {"
    stock: Cell({a: Int}) := (a=1)
    def increment(r: Ref({a: Int})) causes WriteCell(r->b):
        r->a += 5
    with begin():
        increment(ref(stock))
    await_final(stock)
"}, "No field .b")]
#[case::wrong_nested_path(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    def increment(r: Ref({first: Ref({a: Int, b: Int}), second: Ref({a: Int, b: Int})})) causes only WriteCell(r->first->a):
        r->second->a += 5
    holder: Cell({first: Ref({a: Int, b: Int}), second: Ref({a: Int, b: Int})}) := (first=ref(stock), second=ref(other))
    with begin():
        increment(ref(holder))
    await_final(stock)
"}, "WriteCell")]
#[case::excluded_ref_field(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def increment(r: Ref({a: Int, b: Int})) causes only (WriteCell(*) except WriteCell(r->a)):
        r->a += 5
    with begin():
        increment(ref(stock))
    await_final(stock)
"}, "WriteCell")]
#[case::wrong_key_type(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def increment(r: Ref(Map(Int, Int)), k: String) causes WriteCell((*r)[k]):
        (*r)[1] := 7
    with begin():
        increment(ref(stock), "one")
    sum(await_final(stock))
"#}, "written capability key of `r`: expected Int, found String")]
#[case::read_sibling(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    stock: Cell({a: Int, b: Int}, Billing) := (a=1, b=2)
    def read(r: Ref({a: Int, b: Int}, Billing)) requires only Transaction(Billing), ReadCell(r->a):
        r->b
    with begin(Billing):
        stock.a := read(ref(stock))
    await_final(stock)
"}, "ReadCell")]
#[case::write_after_retarget_by_its_old_path(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(r->target->a), WriteCell(r->target):
        r->target := o
        r->target->a += 5
    with begin():
        f(ref(holder), ref(other))
    await_final(other).a
"}, "this has `WriteCell(o->a)`")]
#[case::write_after_a_retargeting_call(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def retarget(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})):
        r->target := o
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) causes only WriteCell(r->target->a), WriteCell(r->target):
        retarget(r, o)
        r->target->a += 5
    with begin():
        f(ref(holder), ref(other))
    await_final(other).a
"}, "this has `WriteCell(r->target->a)` after a write that can change `r->target`")]
#[case::write_after_a_comprehension_retargeting(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def re(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int}), u: Int) => Int:
        r->target := o
        u
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int}), xs: List(Int)) causes only WriteCell(r->target->a), WriteCell(r->target):
        ys = [re(r, o, x) for x in xs]
        r->target->a += sum(ys)
    with begin():
        f(ref(holder), ref(other), box([5]))
    await_final(other).a * 100 + await_final(stock).a
"}, "this has `WriteCell(r->target->a)` after a write that can change `r->target`")]
#[case::write_after_retarget_in_one_arm(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int}), c: Bool) causes only WriteCell(r->target->a), WriteCell(r->target):
        if c:
            r->target := o
        r->target->a += 5
    with begin():
        f(ref(holder), ref(other), True)
    await_final(other).a
"}, "this has `WriteCell(r->target->a)` after a write that can change `r->target`")]
#[case::read_after_retarget_in_a_loop(indoc! {"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    other: Cell({a: Int, b: Int}) := (a=3, b=4)
    holder: Cell({target: Ref({a: Int, b: Int})}) := (target=ref(stock))
    def retarget(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int})) => Int:
        r->target := o
        1
    def read(r: Ref({target: Ref({a: Int, b: Int})})) => Int:
        r->target->a
    def f(r: Ref({target: Ref({a: Int, b: Int})}), o: Ref({a: Int, b: Int}), xs: List(Int)) => Int requires only Transaction, ReadCell(r->target->a), ReadCell(r->target):
        n := 0
        for x in xs:
            n := n + read(r)
            n := n + retarget(r, o)
        n
    with begin():
        stock.b := f(ref(holder), ref(other), [1, 2])
    await_final(stock).b
"}, "this has `ReadCell(r->target->a)` after a write that can change `r->target`")]
fn written_ref_capability_diagnostics(#[case] code: &str, #[case] error: &str) {
    check_compile_error(code, error);
}

#[test]
fn indirect_cell_ref_read_reaches_a_stored_reference() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 17
            saved = ref(stock)
            current = with begin():
                *saved
            current
        "},
        Value::int(17),
    );
}

#[test]
fn indirect_cell_ref_read_dispatches_at_runtime() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 17
            reserve: Cell(Int) := 42
            choose_stock: Cell(Bool) := False
            selected = with begin():
                r = ref(stock) if choose_stock else ref(reserve)
                *r
            selected
        "},
        Value::int(42),
    );
}

#[test]
fn indirect_cell_ref_read_uses_the_callers_site_and_realm() {
    check_scalar(
        indoc! {"
            import std::txn
            type Inventory = {}
            instance txn::Realm(Inventory)
            stock: Cell(Int) := 17
            reserve: Cell(Int, Inventory) := 42
            def read(r: Ref(Int, _)) => Int:
                *r
            a = with begin():
                read(ref(stock))
            b = with begin(Inventory):
                read(ref(reserve))
            a * 100 + b
        "},
        Value::int(1742),
    );
}

#[test]
fn indirect_cell_ref_read_projects_and_traverses_nominal_values() {
    check_scalar(
        indoc! {"
            type Holder = Ref({n: Int, held: Int})
            stock: Cell({n: Int, held: Int}) := (n=17, held=42)
            saved = Holder::new(ref(stock))
            current = with begin():
                Holder::extract(saved)->n
            current
        "},
        Value::int(17),
    );
}

#[test]
fn indirect_cell_ref_read_sees_pending_writes_to_its_cell() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 17
            r = ref(stock)
            current = with begin():
                stock += 3
                *r
            current
        "},
        Value::int(20),
    );
}

#[test]
fn indirect_cell_ref_read_chains_across_cells() {
    check_scalar(
        indoc! {"
            stock: Cell({n: Int}) := (n=17)
            session: Cell({stock: Ref({n: Int})}) := (stock=ref(stock))
            r = ref(session)
            current = with begin():
                r->stock->n
            current
        "},
        Value::int(17),
    );
}

#[test]
fn indirect_cell_ref_read_specializes_across_module_boundaries() {
    let access = indoc! {"
        pub def read(r: Ref(Int)) => Int:
            *r
    "};
    let root = indoc! {"
        import access
        stock: Cell(Int) := 17
        reserve: Cell(Int) := 42
        current = with begin():
            access::read(ref(stock)) * 100 + access::read(ref(reserve))
        current
    "};
    check_program_scalar(
        &super::modules::program(root, &[("access", access)]),
        Value::int(1742),
    );
}

#[test]
fn indirect_cell_ref_read_footprints_preserve_sites_and_projections() {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
        place::{FootprintRoot, FootprintStep},
    };
    let code = indoc! {"
        stock: Cell({n: Int, held: Int}) := (n=17, held=42)
        reserve: Cell({n: Int, held: Int}) := (n=19, held=43)
        choose_stock: Cell(Bool) := False
        def read(flag: Bool) => Int:
            r = ref(stock) if flag else ref(reserve)
            r->n
        current = with begin():
            read(choose_stock)
        current
    "};
    let inferred = compile_to(&LoadedProgram::test(code), Phase::Infer).unwrap();
    fn check_begin(expr: &Expr) -> bool {
        if let TypedExprNode::Begin { body, .. } = &expr.node {
            let set = body.capabilities.set();
            return set.requires.iter().any(|r| {
                r.footprint().is_some_and(|p| {
                    matches!(&p.root, FootprintRoot::Cell {binding: None, addresses, key: None} if matches!(addresses.as_ref(), Type::Variant(arms, _) if arms.len() == 2))
                        && p.path == [FootprintStep::Field(cambra::ccl::ProjKey::Field("n".into()))]
                })
            });
        }
        expr.any_child(check_begin)
    }
    assert!(
        check_begin(&inferred),
        "the local key leaves scope but its address type and field survive"
    );
}

#[test]
fn indirect_cell_ref_read_is_disjoint_from_a_loan_to_another_site() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 17
            reserve: Cell(Int) := 42
            def add(p: Mut(Int), r: Ref(Int)):
                p += *r
            with begin():
                add(&stock, ref(reserve))
            await_final(stock)
        "},
        Value::int(59),
    );
}

#[test]
fn indirect_cell_ref_read_conflicts_with_a_loan_to_its_site() {
    check_compile_error(
        indoc! {"
            stock: Cell(Int) := 17
            def add(p: Mut(Int), r: Ref(Int)):
                p += *r
            with begin():
                add(&stock, ref(stock))
            await_final(stock)
        "},
        "reached twice",
    );
}

#[rstest]
#[case::outside(indoc! {"
    stock: Cell(Int) := 17
    r = ref(stock)
    *r
"}, "requires `Transaction` outside")]
#[case::wrong_realm(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
    stock: Cell(Int, Inventory) := 17
    def read(r: Ref(Int, _)) => Int:
        *r
    with begin():
        read(ref(stock))
"}, "requires `Transaction(Inventory)`")]
#[case::default_realm(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
    stock: Cell(Int, Inventory) := 17
    def read(r: Ref(Int)) => Int:
        *r
    with begin(Inventory):
        read(ref(stock))
"}, "expected std::txn::Default, found Inventory")]
#[case::non_reference(indoc! {"
    with begin():
        *17
"}, "dereference of a reference")]
fn indirect_cell_ref_read_requires_a_ref_in_its_transaction(
    #[case] code: &str,
    #[case] error: &str,
) {
    check_compile_error(code, error);
}

/// A read through a reference requires the cell the reference names, `ReadCell(*r)`, which a
/// clause that bounds the read must list.
#[rstest]
#[case::bounded_clause(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int)) => Int requires only Transaction, ReadCell(stock):
        *r
    with begin():
        total := read(ref(stock))
"}, "this has `ReadCell(*r)`, which the definition's clause, bounded by `only` or `nothing`, \
     does not list")]
#[case::function_type(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int)):
        *r
    def apply(f: (Ref(Int) => Int requires Transaction)) => Int requires Transaction, ReadCell(*):
        f(ref(stock))
    with begin():
        total := apply(read)
"}, "this has `ReadCell(*r)`, which the function type it must have does not state")]
#[case::open_realm(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int, _)) => Int requires only ReadCell(stock):
        *r
    with begin():
        total := read(ref(stock))
"}, "this has `Transaction(‹the realm of r›)`, which the definition's clause")]
fn a_read_through_a_reference_requires_the_cell_it_names(#[case] code: &str, #[case] error: &str) {
    check_compile_error(code, error);
}

/// A clause states a read through a reference by the region it reads or by a top over it.
#[rstest]
#[case::top(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int)):
        *r
    def apply(f: (Ref(Int) => Int requires Transaction, ReadCell(*))) => Int requires Transaction, ReadCell(*):
        f(ref(stock))
    with begin():
        total := apply(read)
    await_final(total)
"})]
#[case::written_region(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int)) => Int requires Transaction, ReadCell(*r):
        *r
    with begin():
        total := read(ref(stock))
    await_final(total)
"})]
#[case::bounded_region(indoc! {"
    stock: Cell(Int) := 17
    total: Cell(Int) := 0
    def read(r: Ref(Int)) => Int requires only Transaction, ReadCell(*r):
        *r
    with begin():
        total := read(ref(stock))
    await_final(total)
"})]
fn a_read_through_a_reference_is_stated_by_its_clause(#[case] code: &str) {
    check_scalar(code, Value::int(17));
}

#[rstest]
#[case::outside_transaction(indoc! {"
    stock: Cell(Int) := 0
    *ref(stock)
"}, "requires `Transaction` outside")]
#[case::overlap(indoc! {"
    stock: Cell(Int) := 0
    def add(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 2
    with begin():
        add(&stock, &*ref(stock))
    await_final(stock)
"}, "reached twice")]
#[case::local(indoc! {"
    stock: Mut(Int) := 0
    *ref(stock)
"}, "must name a root cell")]
fn direct_cell_ref_dereference_checks_the_place(#[case] code: &str, #[case] error: &str) {
    check_compile_error(code, error);
}

#[rstest]
#[case::local(indoc! {"
    stock: Mut(Int) := 0
    ref(stock)
"}, "must name a root cell")]
#[case::projected(indoc! {"
    stock: Cell({qty: Int}) := (qty=0)
    ref(stock.qty)
"}, "takes a root cell by name")]
#[case::shadowed(indoc! {"
    stock: Cell(Int) := 0
    def reference(stock: Int):
        ref(stock)
    reference(1)
"}, "must name a root cell")]
#[case::forged(indoc! {r#"
    Ref::address("stock")
"#}, "`Ref::address` names nothing: `Ref` is the compiler's type")]
#[case::ordered(indoc! {"
    stock: Cell(Int) := 0
    ref(stock) < ref(stock)
"}, "Orderable")]
fn cell_ref_refuses_invalid_construction_and_order(#[case] code: &str, #[case] error: &str) {
    check_compile_error(code, error);
}

/// A write a call brings into a block where the block cannot order it among its own, a later
/// `elif`'s condition, is refused.
#[test]
fn a_write_in_a_later_conditions_call_is_refused() {
    let errors = super::modules::compile_errors(&LoadedProgram::test(indoc! {r#"
        stock: Cell(Int) := 100
        log: Cell(Int) := 0
        def take(n: Int) => Int:
            stock := stock - n
            stock
        for q in [1, 2]:
            with begin():
                if q > 1:
                    log := log + 1
                elif take(q) > 0:
                    log := log + 10
        await_final(log)
    "#}));
    assert!(
        errors.contains("stands where the block cannot order it among its own"),
        "{errors}"
    );
    // The write is in `take`; the label points at the statement of the block that calls it.
    assert!(
        errors.contains("the block reaches it through this"),
        "{errors}"
    );
    assert!(errors.contains("elif take(q) > 0"), "{errors}");
}

/// A block whose only call does nothing does nothing, which the block reports, once.
#[test]
fn a_block_calling_only_what_does_nothing_is_refused() {
    let errors = super::modules::compile_errors(&LoadedProgram::test(indoc! {r#"
        stock: Cell(Int) := 100
        def peek(n: Int) => Int:
            stock + n
        with begin():
            peek(1)
        await_final(stock)
    "#}));
    assert!(
        errors.contains("this `with begin():` block does nothing"),
        "{errors}"
    );
    assert_eq!(errors.matches("Error:").count(), 1, "{errors}");
}

/// C5: a bare mutable variable passed as an argument to an *ordinary* function is read
/// there (only a `Mut`-parameter callee takes the variable itself). `f(store)` reads the
/// mutable variable outside a block, so it is rejected.
#[test]
fn bare_mut_var_arg_to_ordinary_fn_is_gated() {
    check_compile_error(
        indoc! {r#"
            store: Cell(Int) := 0
            def f(x):
                x + 1
            f(store)
        "#},
        "this requires `Transaction` outside a `with begin():` block",
    );
}

// ---------------------------------------------------------------------------
// A variable's identity is the storage declaration on the α-unique binding, not the
// surface base name — so a local variable merely *spelled* like a mutable variable is
// not confused for it (A1: a compiler panic; A2: a spurious rejection).
// ---------------------------------------------------------------------------

/// A1 regression (no panic): a comprehension whose loop variable is *spelled*
/// like the mutable variable (`[store for store in [1, 2, 3]]`) must not be swept into
/// the transaction footprint — the comprehension var is a distinct α-unique
/// binder. Before the fix, base-name footprint collection matched it, then
/// panicked looking for its (non-existent) mutable variable `let`. The mutable variable write is
/// `store = store - sum([1, 2, 3])` = 100 − 6 = 94, read back by the trailing
/// transaction that only reads (its reply at item 0).
#[test]
fn like_named_comprehension_var_does_not_panic() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 100
            for r in [10]:
                with begin():
                    store := store - sum([store for store in [1, 2, 3]])
            await_final(store)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![94])),
    );
}

/// A2 regression (no false rejection): a loop target *spelled* like a mutable variable
/// (`for store in [1, 2, 3]`) is a genuine local, not a read of the store outside a
/// transaction. Before the fix, the base-name read gate rejected `store` inside the
/// loop even though no transaction is present. The loop feeds `store + 1` per
/// iteration → `[2, 3, 4]` at loop positions `[0, 1, 2]`; the mutable variable itself is
/// never written, so `transact_phase` is a no-op on it.
#[test]
fn like_named_loop_var_is_not_a_store_read() {
    check_tile(
        indoc! {r#"
            out: Feed(_)
            store: Cell(Int) := 0
            for store in [1, 2, 3]:
                out << store + 1
            out
        "#},
        make_int_list(&[2, 3, 4]),
    );
}

/// Stage-1 interop: one loop carries BOTH a per-iteration transaction (the
/// mutable variable `store`, written in the block) AND a sibling induction accumulator
/// (`cnt`, written outside the block), with a reply reading the accumulator. The
/// two run on independent domains — `cnt` sequences on the request loop, `store`
/// on the commit order — so the reply `resps << cnt` yields the induction
/// running total `[1, 2, 3]`, request-indexed, regardless of the commit clock.
#[test]
fn mixed_txn_and_induction_reply_reads_accumulator() {
    check_tile(
        indoc! {r#"
            resps: Feed(_)
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                cnt := cnt + 1
                resps << cnt
            resps
        "#},
        make_int_list(&[1, 2, 3]),
    );
}

/// Stage-1 interop, mutable variable side: the mutable variable accumulates transactionally across
/// the same mixed loop (0 + 10 + 20 + 30 = 60), read back by a trailing
/// read-only transaction, while the sibling induction `cnt` advances
/// independently and does not join the atomic commit.
#[test]
fn mixed_txn_and_induction_store_accumulates() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                cnt := cnt + 1
            await_final(store)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![60])),
    );
}

/// Stage-2 interop: the induction write sits *physically inside* the `with
/// begin():` block (`store := store + r; cnt := cnt + 1`), the literal
/// worked-example form. `transact_phase` partitions the transaction by mutable variable domain —
/// the mutable variable write forms the commit decision; the induction `cnt` write is
/// lifted onto the enclosing loop as its own recurrence — so the result matches
/// the sibling form: `resps << cnt` yields the request-indexed running total.
#[test]
fn mixed_txn_and_induction_write_inside_block() {
    check_tile(
        indoc! {r#"
            resps: Feed(_)
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                    cnt := cnt + 1
                resps << cnt
            resps
        "#},
        make_int_list(&[1, 2, 3]),
    );
}

/// Stage-2 interop, mutable variable side: with the induction write inside the block, the
/// mutable variable still accumulates transactionally (0 + 10 + 20 + 30 = 60) and the
/// lifted induction `cnt` stays out of the atomic commit.
#[test]
fn mixed_txn_and_induction_write_inside_block_store_accumulates() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                    cnt := cnt + 1
            await_final(store)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![60])),
    );
}

/// Lifting `cnt := cnt + 1` out of a transaction leaves the transaction no read of `cnt`.
/// A-normalization binds the read (`let __anf ^= cnt in cnt := __anf + 1`) and the lift carries
/// that value out with the write, so leaving the binding behind would make the transactional
/// remainder claim a read it no longer makes, and `fold_cross_domain_loops` would fold every loop
/// writing `cnt` into a cross-domain letrec for an accumulator no commit decision reads.
/// `partition_spine` drops the binding instead. `cnt` counts 2 increments written inside the
/// `with begin():` block and 2 from the sibling loop.
#[test]
fn induction_write_in_block_leaves_no_read_of_its_accumulator() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [1, 2]:
                with begin():
                    store := store + r
                    cnt := cnt + 1
            for y in [3, 4]:
                cnt := cnt + 1
            cnt
        "#},
        Tile::Scalar(ColumnValue::ints(vec![4])),
    );
}

/// The same drop with the sibling loop's own `with begin():` block: each loop
/// lifts a write to the shared `cnt`, and neither transaction reads it. Both folds
/// name the one accumulator, so a stale read-binding leaves `cnt` free at the
/// top and `splice_stores`' escape check reports it. `store` accumulates
/// 1 + 2 + 3 + 4 = 10.
#[test]
fn two_txn_loops_lifting_writes_to_one_accumulator() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [1, 2]:
                with begin():
                    store := store + r
                    cnt := cnt + 1
            for y in [3, 4]:
                with begin():
                    store := store + y
                    cnt := cnt + 1
            await_final(store)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![10])),
    );
}

/// The lift preserves the relative order of the writes it moves, so a value bound
/// after the write it reads travels unchanged. `y` is bound after `cnt := cnt + 1`,
/// so it reads the post-increment `cnt` at the lift destination just as it did in
/// the block, and `cnt2` accumulates 10 + 20 + 30 = 60.
/// `induction_write_reading_past_a_lifted_write_rejected` is the same program with
/// that binding before the write.
#[test]
fn induction_write_reads_a_binding_made_after_the_write() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            cnt2: Mut(Int) := 0
            for r in [10, 20, 30]:
                with begin():
                    store := store + r
                    cnt := cnt + 1
                    y = cnt * 10
                    cnt2 := cnt2 + y
            cnt2
        "#},
        Tile::Scalar(ColumnValue::ints(vec![60])),
    );
}

/// Stage-3 cross-domain read: a commit decision reads an induction accumulator at
/// its request position (`store := store + cnt` inside the block). The accumulator
/// is threaded through the writer source (a `zip` of the loop iter and `cnt`'s
/// per-position view) and the commit engine co-iterates it — so `cnt` = 1,2,3 and
/// the mutable variable accumulates 0 + 1 + 2 + 3 = 6. `cnt` sequences on the request loop
/// (its own domain), independent of the commit clock.
#[test]
fn commit_decision_reads_induction_accumulator() {
    check_tile(
        indoc! {r#"
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                cnt := cnt + 1
                with begin():
                    store := store + cnt
            await_final(store)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![6])),
    );
}

/// Cross-domain read, **broadcast** side: the commit decision reads an induction
/// accumulator written by a *different, completed* loop (`cnt` accumulates over
/// `[1,2,3]` → 3; the txn loop over `[10,20]` reads it). Unlike the co-indexed
/// case above (same loop → request-indexed `zip`), a different loop's accumulator
/// has no per-request correspondence, so its final value is broadcast into every
/// transaction. Observed via a reply **inside the transaction** (commit-ordered) — not a trailing
/// block's read, which reads at whatever place the engine gives it — so the committed
/// values are deterministic: `pool` draws down `100 → 97 → 94` over items 0, 1.
/// Exercises the writer's deferred-wakeup convergence: the broadcast `cnt`'s
/// `ExtractFinal` is empty until its loop's own cycle drains, so the writer
/// re-arms itself on the wakeup queue each not-ready pull rather than deadlocking
/// on a commit frontier that does not advance; the reply inside the transaction demands each
/// commit and drives that convergence.
#[test]
fn commit_decision_reads_cross_loop_accumulator_broadcast() {
    check_tile(
        indoc! {r#"
            cnt := 0
            for i in [1, 2, 3]:
                cnt := cnt + 1
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10, 20]:
                with begin():
                    pool := pool - cnt
                    out << pool
            out
        "#},
        reply_stream(&[0, 1], &[97, 94]),
    );
}

/// A broadcast reader racing a second writer. Writer A reads a completed sibling
/// loop's `cnt` (broadcast — converges over several pulls); writer B draws eagerly
/// and commits *while A is still waiting*, advancing the store frontier mid-wait.
/// This exercises the frontier-change-during-not-ready path: A's pending
/// body-input row was pushed at the pre-commit frontier, so on the advanced
/// frontier the writer re-pushes at the new snapshot and the stale row is orphaned
/// (compacted on commit) — the value read is the *current* snapshot, not the stale
/// one. Observed via replies inside the transactions (which serialization commits first is
/// arbitrary), so asserted as a valid drawdown: both draws — `cnt`(3) and 5 —
/// commit exactly once, conserving the pool (final 92).
#[test]
fn broadcast_read_races_a_second_writer() {
    let tile = run_pipeline(indoc! {r#"
            cnt := 0
            for i in [1, 2, 3]:
                cnt := cnt + 1
            out: Feed(_)
            pool: Cell(Int) := 100
            for r in [10]:
                with begin():
                    pool := pool - cnt
                    out << pool
            for r in [5]:
                with begin():
                    pool := pool - r
                    out << pool
            out
        "#});
    assert_drawdown_replies(&tile, 100, &[3, 5]);
}

/// Broadcast off a finite **async** (data-source) sibling loop. `cnt` counts a
/// `TestDataSource`'s three elements — a loop that converges only as
/// the source's data arrives (via scheduler notifications), not synchronously.
/// The txn decision reads `cnt`'s value (broadcast, 3), observed via a reply inside the
/// transaction — one commit, `pool = 100 − 3 = 97` at item 0. This is the case
/// the old in-`get` pump could not handle (it spun without yielding to the
/// scheduler); the deferred-wakeup path drives it — each not-ready pull re-arms
/// the writer, and the dispatcher polls both the source's data and
/// the writer's wakeups until the sibling loop (and the commit) resolve. Driven
/// exactly as `src/main.rs` does — notification-gated, re-pull to terminal.
#[test]
fn broadcast_off_async_source_sibling_loop() {
    let code = indoc! {r#"
        cnt := 0
        for x in src():
            cnt := cnt + 1
        out: Feed(_)
        pool: Cell(Int) := 100
        for r in [10]:
            with begin():
                pool := pool - cnt
                out << pool
        out
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "src",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
            (Value::UInt(2), Value::int(3)),
        ]);
    // A *complete* finite source: all keys available, no more coming — so the
    // sibling loop terminates and `cnt`'s final (3) is decided.
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    ctx.register_source(src.clone());

    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // Notification-gated re-pull to terminal, bounded so a lost-wakeup regression
    // fails loudly instead of hanging.
    let mut result = producer.run();
    let mut iters = 0usize;
    while !result.is_terminal() {
        iters += 1;
        assert!(iters < 1024, "async-source broadcast did not converge");

        result = producer.run();
    }
    result.compact();
    assert_eq!(result, reply_stream(&[0], &[97]));
}

/// Stage-3 cross-domain read, reply side: the same loop reads `cnt` in the commit
/// decision *and* replies with it outside the transaction. The reply rides the induction
/// domain (request-indexed → `[1,2,3]`) while the mutable variable accumulates to 6.
#[test]
fn commit_decision_reads_induction_accumulator_with_reply() {
    check_tile(
        indoc! {r#"
            resps: Feed(_)
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                cnt := cnt + 1
                with begin():
                    store := store + cnt
                resps << cnt
            resps
        "#},
        make_int_list(&[1, 2, 3]),
    );
}

/// Stage-3 commit-ordered/gated reply (a feed inside the transaction): a reply *inside* the
/// transaction rides the commit record as a tap (keyed by item, like `progress_feed_inside_tx`),
/// so it is sequenced after the commit and — the gating half — a *denied*
/// transaction replies nothing. Here `pool` starts at 100 and `r = 70, 50, 20`
/// draws down; `r = 50` fails `pool >= r` (pool is 30) so its transaction denies.
/// The reply reads the induction counter `cnt` (a Stage-3 cross-domain read inside
/// the tap): `cnt` advances 1,2,3 on the request loop regardless of commit, but
/// only the two *committed* iterations reply — values `[1, 3]` at items 0, 2.
#[test]
fn commit_gated_reply_reading_induction_counter() {
    check_tile(
        indoc! {r#"
            resps: Feed(_)
            pool: Cell(Int) := 100
            cnt: Mut(Int) := 0
            for r in [70, 50, 20]:
                cnt := cnt + 1
                with begin():
                    if pool >= r:
                        pool := pool - r
                        resps << cnt
            resps
        "#},
        reply_stream(&[0, 2], &[1, 3]),
    );
}

/// Stage-3 commit-ordered reply that commits every iteration: the reply inside the transaction
/// reads the induction counter `cnt` (cross-domain, via the writer co-iteration)
/// and — since no transaction denies — every request replies, values `[1, 2, 3]`
/// at items 0, 1, 2. The mutable variable accumulates alongside; this is the worked
/// example's `incr` endpoint in finite-batch form (reply riding the commit,
/// reading the counter).
#[test]
fn commit_ordered_reply_reading_induction_counter() {
    check_tile(
        indoc! {r#"
            resps: Feed(_)
            store: Cell(Int) := 0
            cnt: Mut(Int) := 0
            for r in [10, 20, 30]:
                cnt := cnt + 1
                with begin():
                    store := store + r
                    resps << cnt
            resps
        "#},
        reply_stream(&[0, 1, 2], &[1, 2, 3]),
    );
}

/// A reply inside a transaction with an interspersed deny: the reply tap `resp << q` rides the
/// writer *decision*, so a denied transaction (`r == 0`, guard false) contributes
/// no reply, while each committing position emits its read-your-writes value. This is
/// the exact reply-path contract (a read-your-writes stream, not a read at an engine-chosen
/// place) and must be preserved exactly under the consumer-driven store: r=0 denies,
/// r=1 commits q:=2, r=2 commits q:=3 → `resp` = [2, 3] over items [1, 2].
#[test]
fn reply_inside_a_transaction_with_deny_replies_at_committing_items() {
    check_tile(
        indoc! {r#"
            resp: Feed(_)
            q: Cell(Int) := 0
            for r in [0, 1, 2]:
                with begin():
                    if r != 0:
                        q := r + 1
                        resp << q
            resp
        "#},
        reply_stream(&[1, 2], &[2, 3]),
    );
}

/// Live-store progress past an interior deny. A finite writer accumulates `total`
/// with a middle deny (`[10, 0, 20]`: total 0→10, r=0 denies, →30), and a **live**
/// request stream reads `total + req` in a block that only reads, placed in the commit order
/// at each request's arrival. The consumer-driven store steps past the deny under the writer's own
/// self-re-arm (no reader-side drive-to-fixpoint), so **every request is served** (no
/// freeze — one reply per request), and the request delivered *after* the writer
/// completes observes the **post-deny** commit (`total = 30`) — which the old
/// producer-side `drive_store_to_fixpoint` stopped short of (a deny does not advance the
/// frontier, so the drive returned the pre-deny `total = 10` and a request latching
/// then froze there).
///
/// The two requests arrive at different times because that is the only thing a reading
/// transaction's place follows. The first arrives before the writer has drained, so its
/// observation is asserted only to be **non-decreasing** and a member of the committed
/// set; a specific value there would pin whichever commit the schedule happened to
/// reach. The completed value has a name of its own (`await_final`).
#[test]
fn live_read_progresses_past_deny() {
    use cambra::interpreter::sort_function_by_domain;

    let code = indoc! {r#"
        resps: Feed(_)
        total: Cell(Int) := 0
        for r in [10, 0, 20]:
            with begin():
                if r != 0:
                    total := total + r
        for req in source1():
            with begin():
                resps << total + req
        resps
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    // Request 0 (req = 100) arrives first and latches whatever the store has then.
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(0), Value::int(100))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::from(0u64)));
    // Drive the cyclic store — with its interior deny — to completion, then deliver
    // request 1 (req = 200). Arrival order is what makes its observation assertable:
    // it latches after the writer has drained.
    let _ = producer.run();
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(1), Value::int(200))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut result = producer.run();
    result.compact();

    let result = sort_function_by_domain(result);
    let Tile::DataFunction {
        domain, codomain, ..
    } = &result
    else {
        panic!("expected a Function reply stream, got {result:?}");
    };
    let Tile::Scalar(ColumnValue::Ints(vals)) = codomain.as_ref() else {
        panic!("expected an Ints reply codomain, got {codomain:?}");
    };
    // No freeze: both requests are served.
    assert_eq!(domain.len(), 2, "both requests served (no freeze)");
    assert_eq!(vals.len(), 2);
    // The observed `total` per request (reply − its req value). Requests carried
    // req = 100 at position 0 and req = 200 at position 1.
    let vals = vals.as_small().unwrap();
    let observed_total: Vec<i64> = vec![vals[0] - 100, vals[1] - 200];
    // Every observed total is a committed member of {0, 10, 30}.
    for t in &observed_total {
        assert!(
            [0, 10, 30].contains(t),
            "observed total {t} must be a committed value in {{0, 10, 30}}"
        );
    }
    // A monotone accumulator sampled at arrival is non-decreasing across requests.
    assert!(
        observed_total[0] <= observed_total[1],
        "later request observes a value >= the earlier one, got {observed_total:?}"
    );
    // The request delivered after the writer completed observes the post-deny commit —
    // the store stepped past the interior deny (which the old drive-to-fixpoint stopped
    // on).
    assert_eq!(
        observed_total[1], 30,
        "the request arriving after the writer drained observes total 30 (past the r=0 deny)"
    );
}

/// A transaction can lend two cells to a function.
#[test]
fn cross_function_transfer_conserves_total() {
    check_tile(
        indoc! {r#"
            def transfer(src: Mut(Int), dst: Mut(Int), amt):
                src := src - amt
                dst := dst + amt
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            with begin():
                transfer(&a, &b, 30)
            await_final(a) + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![100])),
    );
}

/// A function can commit writes through two references in one transaction.
#[test]
fn cross_function_transfer_through_references_conserves_total() {
    check_tile(
        indoc! {r#"
            def transfer(src: Ref(Int), dst: Ref(Int), amt):
                with begin():
                    *src := *src - amt
                    *dst := *dst + amt
            a: Cell(Int) := 100
            b: Cell(Int) := 0
            transfer(ref(a), ref(b), 30)
            await_final(a) + await_final(b)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![100])),
    );
}

// A heterogeneous multi-key mutable variable: a `Cell(String)` and a
// `Cell(Int)` committed together in one transaction. Regression for the
// variable-wide value extent (`build_commit_store`), which is the union of the
// distinct per-key extents rather than whichever key was iterated last —
// reading either key returns its own type. `label` is declared first, so a
// last-key-wins extent would be `int`, yet the string read must still yield a
// string.
#[test]
fn heterogeneous_multi_key_store_reads_string_key() {
    check_tile(
        indoc! {r#"
            label: Cell(String) := "init"
            count: Cell(Int) := 0
            for x in [1, 2, 3]:
                with begin():
                    count := count + x
                    label := "seen"
            await_final(label)
        "#},
        Tile::Scalar(ColumnValue::Strings(vec![SmolStr::new("seen")])),
    );
}

// ---------------------------------------------------------------------------
// commit|abort decision variant: off-path partial op + interleaving
// ---------------------------------------------------------------------------

/// **An off-path partial op does not fault.** A guarded `//` in a
/// conditional transaction write: `if d != 0: acc := acc // d`. The divisor `d`
/// starts at 3 and is zeroed on the first commit, so the second request's guard
/// (`d != 0`, read on the snapshot) is false — an `` `abort ``. The write value `acc
/// // d` rides the lazy `⧺ filter_values(d != 0) ≫ (acc // d)` arm the value-`Case`
/// compiles to, so the division is evaluated only where its guard holds — never at
/// the `d == 0` position. Were the partial op evaluated off-path it would panic on
/// divide-by-zero. First commit: `acc := 100 // 3 = 33` (and `d := 0`); the second
/// aborts, so `acc` stays 33.
///
/// Off-path safety depends on the guard reading the value it protects. Because
/// the lazy `filter_values` union never evaluates the off-path arm, a guard that
/// reads the protected mutable variable (`d != 0`) suppresses the fault. An item-only
/// guard (`if r != 0`) that does *not* read the divisor offers no protection and
/// correctly still faults — that is sound semantics (a guard that doesn't guard
/// the dangerous term), not a limitation; item-only guards otherwise commit and
/// deny normally.
#[test]
fn txn_off_path_guarded_division_does_not_fault() {
    check_tile(
        indoc! {r#"
            d: Cell(Int) := 3
            acc: Cell(Int) := 100
            for r in [1, 2]:
                with begin():
                    if d != 0:
                        acc := acc // d
                        d := d - 3
            await_final(acc)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![33])),
    );
}

/// **Interleaved two-writer commit/abort through the store.** Two writer
/// sites on the *same* mutable variable `pool` interleave committing and aborting
/// decisions: `10`/`20` always fit (`` `commit ``), `200`/`300` never do (`` `abort ``).
/// The variant decision flows through the commit-`Store` codomain — each writer's
/// `` {`commit{writes} | `abort} `` stream folds into the shared changelog — and the
/// trailing `get_prev_txn` read reads back the conserved value `100 - 10 - 20 =
/// 70`. The *result* is order-independent by construction — the two commits always
/// fit and the two aborts never do — but note this test exercises only the single
/// interleaving the store's round-robin `drain_start` rotation produces at runtime,
/// not an enumeration of schedules.
#[test]
fn interleaved_two_writer_commit_abort_through_store() {
    check_tile(
        indoc! {r#"
            pool: Cell(Int) := 100
            for r in [10, 200]:
                with begin():
                    if pool >= r:
                        pool := pool - r
            for r in [20, 300]:
                with begin():
                    if pool >= r:
                        pool := pool - r
            await_final(pool)
        "#},
        Tile::Scalar(ColumnValue::ints(vec![70])),
    );
}

/// A `match` on a variant inside a `with begin():` block.
///
/// The block's operators are released **per commit** — the store bounds itself by releasing
/// each writer's window as it advances — so every operator on the path takes a partial domain
/// release. `VariantProject`'s output domain is the scrutinee's own keys at the rows carrying
/// its tag, so that release passes through to the scrutinee; the sibling arm's projection
/// shares the scrutinee through a `FanOut`, which intersects the branches' guards, so a key
/// reaches the scrutinee only once both arms are done with it.
///
/// Nothing here is keyed: the same release reaches any variant eliminator in a block.
#[test]
fn a_variant_match_inside_a_block_releases_per_commit() {
    let value = final_mut_var_value(indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                n := n + or_zero(Option::some(r))
        await_final(n)
    "#});
    assert_eq!(value, Value::int(3));
}

/// A `Map`-valued root cell, read inside a block and never written.
///
/// The mutable variable's value type is the abstract map `Σ (𝐷 : SubtypesOf(𝐾)). 𝐷 ⤇ 𝑉`, so the
/// whole path from seed to store runs on a sum: the seed's introduction states that type and
/// survives realization, entering the sum compiles to the identity, and the seed drains to one map
/// cell rather than to a scalar.
#[test]
fn a_map_valued_mut_var_reads_inside_a_block() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
        n: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                hit = m["a"]
                n := n + 1
        await_final(n)
    "#});
    assert_eq!(value, Value::int(3));
}

/// A keyed write `m[k] := v` reaching a transactional store.
///
/// The write denotes the whole-value write `m := insert(m, k, v)`
/// ([`cambra::ccl::Builtin::Insert`]), so the mutable variable's history stays an ordinary
/// overwrite one and the store holds the collection it names. Asserting the *value* is what
/// makes this more than a compile check: the seed's two keys survive and the written key
/// joins them, so neither the seed nor the write replaced the other.
#[test]
fn a_keyed_write_reaches_a_transactional_store() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
        for r in [1, 2, 3]:
            with begin():
                m["c"] := 3
        await_final(m)
    "#});
    assert_eq!(
        map_entries(&value),
        vec![
            ("a".to_string(), 1),
            ("b".to_string(), 2),
            ("c".to_string(), 3),
        ]
    );
}

/// Two transactions writing **different** keys of one map, both landing.
///
/// The first transaction inserts key `3`. Inserting key `4` must preserve the first binding,
/// even if both writers started from the same snapshot.
#[test]
fn keyed_writes_at_distinct_keys_compose_across_transactions() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        for x in [3, 4]:
            with begin():
                m[x] := 99
        await_final(m)
    "#});
    assert_eq!(
        map_entries_int(&value),
        vec![(1, 10), (2, 20), (3, 99), (4, 99)]
    );
}

/// A keyed write over an **induction** domain.
///
/// The key is the **loop binder**, which is what makes this more than the transactional
/// case repeated over another domain: a variable key's type is reachable from no other slot,
/// since a write is `Unit`, so a pass that skips the key slot leaves it an unresolved
/// inference variable and nothing downstream notices.
#[test]
fn a_keyed_write_reaches_an_induction_store() {
    let value = final_mut_var_value(indoc! {r#"
        m: Mut(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        for x in [3, 4]:
            m[x] := 99
        m
    "#});
    assert_eq!(
        map_entries_int(&value),
        vec![(1, 10), (2, 20), (3, 99), (4, 99)]
    );
}

/// A mutable `Map` seeded with a **one-entry** literal, at each of its three uses.
///
/// The seed's key type is that key's own singleton, so its present-key domain is
/// `{String | __elem == "a", __elem ▷ (… ▷ collection_contains)}`, and that domain reaches
/// `box`'s shared candidate variable through a bound chain rather than as a position. A
/// data domain is invariant, so the position has to read the same way however the walk
/// arrived — which is what firing the merge inside an invariant position gives it
/// (`src/ccl/design/type-inference.md`, "An invariant position reads both sides however the
/// walk reached it").
///
/// Two entries would state none of this: their key type is the join `String`, carrying no
/// refinement for the two readings to differ over. That is why the sibling below seeds two.
#[test]
fn a_one_entry_seed_reads_as_a_map() {
    check_scalar(
        indoc! {r#"
            m: Mut(Map(String, Int)) := box(map([("a", 1)]))
            sum(m)
        "#},
        Value::int(1),
    );
}

#[test]
fn a_one_entry_seed_reaches_a_keyed_write() {
    let value = final_mut_var_value(indoc! {r#"
        m: Mut(Map(String, Int)) := box(map([("a", 1)]))
        for k in ["b", "c"]:
            m[k] := 9
        m
    "#});
    assert_eq!(
        map_entries(&value),
        vec![
            ("a".to_string(), 1),
            ("b".to_string(), 9),
            ("c".to_string(), 9),
        ]
    );
}

#[test]
fn a_one_entry_seed_reaches_a_transactional_keyed_write() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1)]))
        for r in [1, 2]:
            with begin():
                m["c"] := 3
        await_final(m)
    "#});
    assert_eq!(
        map_entries(&value),
        vec![("a".to_string(), 1), ("c".to_string(), 3)]
    );
}

/// A keyed write through a `Mut` **parameter**: `fw(m, x)` writes one key of the caller's
/// mutable variable, the borrowed-parameter shape `def fw(c: Mut(Int))` already supports for a
/// scalar accumulator.
///
/// The write crosses a function boundary, so the mutable variable's own value type is what the
/// write is typed against — the parameter binder carries `Mut(Σ (σ : SubtypesOf(Int)). (σ
/// ⤇ Int), _)`. The assignment uses that binder's domain.
///
/// The seed holds **two** entries deliberately. A single-entry `map(…)` literal resolves
/// its key type to that key's own singleton, so the present-key domain reads `{Int | __elem
/// == 1, __elem ▷ (… ▷ collection_contains)}` and fails the invariance check on a
/// collection domain downstream; the arity is the workaround, not part of what this pins.
///
/// Two adjacent shapes are absent. A constant whole-collection write through a parameter
/// (`m := box(map(…))`) is not keyed; `a_constant_whole_map_write_through_a_mut_parameter` in
/// `tests/it/differential_interp.rs` covers it. Transactional borrowing is refused at
/// lowering: a `with begin():` block takes writes, bindings, guards and feeds, not a call.
#[test]
fn a_keyed_write_through_a_mut_parameter() {
    let value = final_mut_var_value(indoc! {r#"
        def fw(m: Mut(Map(Int, Int)), k: Int):
            m[k] := 1
        m: Mut(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        for x in [3, 4]:
            fw(&m, x)
        m
    "#});
    assert_eq!(
        map_entries_int(&value),
        vec![(1, 10), (2, 20), (3, 1), (4, 1)]
    );
}

/// A transactional map seeded **empty** and filled by its writers — the shape a request
/// handler takes, where no key is known until a request names one.
///
/// The seed carries no key or value type of its own; `Cell(Map(String, Int))` supplies
/// both ([`cambra::ccl::Builtin::EmptyMap`]). Asserting the entries is what makes this more
/// than a compile check: each write joins a map that started with nothing, so the writes
/// alone account for every entry.
#[test]
fn an_empty_map_seeds_a_transactional_store() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(String, Int)) := empty_map()
        for k in ["a", "b", "c"]:
            with begin():
                m[k] := 1
        await_final(m)
    "#});
    assert_eq!(
        map_entries(&value),
        vec![
            ("a".to_string(), 1),
            ("b".to_string(), 1),
            ("c".to_string(), 1)
        ]
    );
}

/// Repeated writes to one key on an empty-seeded map, so the last write is what the key
/// holds. The seed contributes no entry, so the key exists only because a write made it.
#[test]
fn an_empty_map_takes_repeated_writes_to_one_key() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(String, Int)) := empty_map()
        for n in [1, 2, 3]:
            with begin():
                m["c"] := n
        await_final(m)
    "#});
    assert_eq!(map_entries(&value), vec![("c".to_string(), 3)]);
}

/// A map value's bindings, key-sorted — a `Value::Function`'s order follows construction,
/// which is not what a test about *contents* should depend on.
fn map_entries(v: &Value) -> Vec<(String, i64)> {
    let Value::Function(bindings) = v else {
        panic!("expected a map value, got {v:?}");
    };
    let mut out: Vec<(String, i64)> = bindings
        .iter()
        .map(|b| match (&b.input, &b.output) {
            (Value::String(k), Value::Int(n)) => (k.to_string(), n.to_i64().unwrap()),
            other => panic!("expected String ↦ Int, got {other:?}"),
        })
        .collect();
    out.sort();
    out
}

/// [`map_entries`] for an `Int`-keyed map.
fn map_entries_int(v: &Value) -> Vec<(i64, i64)> {
    let Value::Function(bindings) = v else {
        panic!("expected a map value, got {v:?}");
    };
    let mut out: Vec<(i64, i64)> = bindings
        .iter()
        .map(|b| match (&b.input, &b.output) {
            (Value::Int(k), Value::Int(n)) => (k.to_i64().unwrap(), n.to_i64().unwrap()),
            other => panic!("expected Int ↦ Int, got {other:?}"),
        })
        .collect();
    out.sort();
    out
}

/// A keyed write and a keyed read, round trip: `m[k] := v` commits and `m[k]` reads it
/// back. This is the pair that makes a mutable collection usable rather than write-only.
///
/// The read goes through the **materialized** path in `CheckedLookup`: a mutable variable holds its
/// collection as one map value at one store key, so the lookup searches that value's
/// bindings rather than a domain column. A map value carries its own bindings, so it is
/// complete wherever it is present and absence needs no terminality wait.
#[test]
fn a_keyed_write_reads_back_through_a_checked_lookup() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            for r in [1, 2, 3]:
                with begin():
                    m["c"] := 3
            final: Map(String, Int) = await_final(m)
            match final["c"]:
                case Option::some(v):
                    v
                case Option::none:
                    0
        "#},
        Value::int(3),
    );
}

/// A **product** keys a mutable collection: written at a key the loop computes, and read
/// back at one.
///
/// What the transactional path adds over the immutable cases
/// (`tests/it/compilation_pipeline/joins_aggregates_groupby.rs`'s `a_product_keys_a_collection`)
/// is that the key is a per-row product built from the loop binder rather than a literal.
#[test]
fn a_product_keys_a_mutable_collection() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map({Int, Int}, Int)) := box(map([((1, 1), 1)]))
            for r in [1, 2, 3]:
                with begin():
                    m[(r, r)] := r
            final: Map({Int, Int}, Int) = await_final(m)
            match final[(3, 3)]:
                case Option::some(v):
                    v
                case Option::none:
                    0
        "#},
        Value::int(3),
    );
}

/// A mutable collection whose keys all share a component, seeded with one entry.
///
/// A shared component's type is that component's own singleton rather than the join two
/// distinct values would give, and the seed reaches `box`'s instantiated domain through a
/// bound chain rather than as a position (`src/ccl/design/type-inference.md`, "An invariant
/// position reads both sides however the walk reached it"). Keyed data is usually this
/// shape — every holding for one account, every order for one SKU — so the sibling above
/// varying both components states less than it appears to.
#[test]
fn a_shared_key_component_keys_a_mutable_collection() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map({Int, String}, Int)) := box(map([((1, "BTC"), 5)]))
            for r in [1, 2]:
                with begin():
                    m[(1, "BTC")] := r
            final: Map({Int, String}, Int) = await_final(m)
            match final[(1, "BTC")]:
                case Option::some(v):
                    v
                case Option::none:
                    0
        "#},
        Value::int(2),
    );
}

/// A key the mutable variable never held answers `Option::none` — the seed's keys and the written one
/// are what it has, and nothing else.
#[test]
fn a_checked_lookup_on_a_mut_var_answers_none_for_an_absent_key() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            for r in [1, 2, 3]:
                with begin():
                    m["c"] := 3
            final: Map(String, Int) = await_final(m)
            match final["zzz"]:
                case Option::some(v):
                    v
                case Option::none:
                    0
        "#},
        Value::int(0),
    );
}

/// A keyed read at the **loop item** inside a block — the mutable variable's snapshot is a per-row
/// column, so the lookup's collection varies by position.
///
/// This is the shape only a transaction produces: `transact_phase` applies the writer body to a
/// snapshot tuple, so the mutable variable arrives as a projection of that tuple rather than as a
/// free variable, and no eta-reduction makes it closed again. The collection leg being a projection
/// is what distinguishes it from the same source expression in a comprehension, where the
/// collection is closed in the loop binder and read once.
#[test]
fn a_keyed_read_at_the_loop_item_reads_the_snapshot() {
    let value = final_mut_var_value(indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                n := n + or_zero(m[r])
        await_final(n)
    "#});
    assert_eq!(value, Value::int(30));
}

/// A keyed write whose **key and value are both computed**, on the transactional domain.
///
/// Every other keyed write in these tests has a literal right-hand side, and the
/// transactional ones a literal key besides — which matters because the `Txn` path is where
/// the value type is read off the binder rather than the seed (`transact_phase`,
/// `plan_loops::recognize_txn_group`), so a constant key and a constant value exercise
/// neither half of that. Here the key is the loop binder and the value reads another mutable
/// variable written earlier in the same transaction, so the write's key slot and its value
/// slot both carry a type nothing else in the program states.
///
/// It is also the shape that survives constant folding. A program whose seed, key and value
/// are all literals can be settled at compile time, and when that pass lands
/// (`src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby` now,
/// constant-folding later") the all-literal cases stop reaching the runtime path while
/// staying green. This one cannot be folded.
///
/// The key still ranges over a literal extent. A key off a request stream — the storefront's
/// `inventory[req.body.sku] := stock - qty` — has none, and no test reaches that yet.
#[test]
fn a_keyed_write_commits_a_computed_value_at_a_computed_key() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        n: Cell(Int) := 0
        for x in [3, 4]:
            with begin():
                n := n + 1
                m[x] := n + 1
        await_final(m)
    "#});
    // `n` advances with the loop and the write reads it after its own update in the same
    // transaction, so the two keys take different values.
    assert_eq!(
        map_entries_int(&value),
        vec![(1, 10), (2, 20), (3, 2), (4, 3)]
    );
}

/// A checked lookup of a key the map-valued mutable variable does not hold answers `Option::none`
/// inside a block that only reads it: key `2` is absent, and every position replies.
///
/// `m` has no writer, so every transaction reads its seed and the replies are independent of
/// commit order.
#[test]
fn a_checked_lookup_of_an_absent_key_in_a_read_only_transaction_answers_none() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
            out: Feed(_)
            for r in [1, 2, 1]:
                with begin():
                    out << (match m[r]:
                        case Option::some(v): v
                        case Option::none: 0)
            sum(out)
        "#},
        Value::int(20),
    );
}

/// A checked lookup of an absent key inside a writing transaction answers `Option::none`: the
/// transaction's snapshot of `m` is complete for its row, so the key it lacks is decided absent.
///
/// The transaction writes `n`, not `m`, and a lookup of a present key in a writing transaction
/// commits too (`a_keyed_read_at_the_loop_item_reads_the_snapshot`).
#[test]
fn a_checked_lookup_of_an_absent_key_in_a_writing_transaction() {
    check_scalar(
        indoc! {r#"
            def or_zero(o: Option(Int)) => Int:
                match o:
                    case Option::some(v):
                        v
                    case Option::none:
                        0
            m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
            n: Cell(Int) := 0
            for r in [3]:
                with begin():
                    n := n + or_zero(m[r])
            await_final(n)
        "#},
        Value::int(0),
    );
}

/// A block reads an entry of a map it wrote earlier in the same block, through a `match` on the
/// lookup (`unwrap_or`, or a helper whose body is one). Inside the block a read of the map is
/// its value after the writes before it, the `insert` chain the mutability phases build, and
/// the lookup's `match` types its result by a refinement stating the lookup. Each case writes a
/// value read through a `match`, which a type may not state, so the phases drop that refinement
/// where they put the chain in place of the map (`subst::forget_in_types`); the check after them
/// derives none for it. A read in a
/// branch is bound to a name before it is fed: a row a block feeds keeps no refinement that reads
/// a name, so a fed read alone states nothing of the chain.
#[rstest]
#[case::unwrap_or_after_a_write_at_another_key(
    indoc! {r#"
        m: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        for x in ["a", "b", "a"]:
            with begin():
                m["p"] := 1
                m[x] := m[x].unwrap_or(0) + 1
                out << m[x].unwrap_or(0)
    "#},
    "[1, 1, 2]"
)]
#[case::a_read_bound_before_the_write_and_one_after(
    indoc! {r#"
        def get0(o: Option(Int)) => Int:
            o.unwrap_or(0)
        m: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        for x in ["a", "b", "a"]:
            with begin():
                b = get0(m[x])
                m[x] := b + 1
                a = get0(m[x])
                out << a * 10 + b
    "#},
    "[10, 10, 21]"
)]
#[case::the_value_of_a_value_position_block(
    indoc! {r#"
        def get0(o: Option(Int)) => Int:
            o.unwrap_or(0)
        m: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        for x in ["a", "b", "a"]:
            v = with begin():
                m[x] := get0(m[x]) + 1
                get0(m[x])
            out << v
    "#},
    "[1, 1, 2]"
)]
#[case::a_read_bound_after_a_write_under_an_if(
    indoc! {r#"
        def get0(o: Option(Int)) => Int:
            o.unwrap_or(0)
        m: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        for x in ["a", "b", "a"]:
            with begin():
                if x != "b":
                    m[x] := get0(m[x]) + 1
                    a = get0(m[x])
                    out << a
    "#},
    "[0: 1, 2: 2]"
)]
#[case::reads_bound_after_writes_in_both_branches(
    indoc! {r#"
        def get0(o: Option(Int)) => Int:
            o.unwrap_or(0)
        m: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        for x in ["a", "b", "a"]:
            with begin():
                if x == "a":
                    m["n"] := get0(m["n"]) + 1
                    m[x] := get0(m[x]) + 10
                    a = get0(m[x])
                    out << a
                else:
                    m[x] := get0(m[x]) + 100
                    a = get0(m[x])
                    out << a
    "#},
    "[`out<<(0): 10, `out<<(2): 20, `out<<#1(1): 100]"
)]
fn a_block_reads_an_entry_of_a_map_it_wrote(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A write through a `Ref` to a map reads the entry it replaces. The block's reads of `*r` are a
/// `match` on the reference, which a type may not state, so the refinement `unwrap_or` puts on
/// its result is dropped where the reference is resolved, as for an `insert` chain
/// (`a_block_reads_an_entry_of_a_map_it_wrote`).
#[test]
fn a_write_through_a_ref_reads_the_entry_it_replaces() {
    let value = final_mut_var_value(indoc! {r#"
        def bump(r: Ref(Map(String, Int)), k: String, d: Int):
            (*r)[k] := (*r)[k].unwrap_or(0) + d
        m: Cell(Map(String, Int)) := empty_map()
        for x in ["a", "b", "a"]:
            with begin():
                bump(ref(m), x, 5)
        await_final(m)
    "#});
    assert_eq!(
        map_entries(&value),
        vec![("a".to_string(), 10), ("b".to_string(), 5)]
    );
}

/// `unwrap_or` on an entry of a map of maps, with a default from a function. The default is a
/// binding of the empty map, and the block's reads replace the binding with `empty_map`, which a
/// type may not state.
#[rstest]
#[case::read_only(
    indoc! {r#"
        def empty_ss() => Map(String, String):
            empty_map()
        idx: Cell(Map(String, Map(String, String))) := empty_map()
        out = test_sink()
        for x in ["k", "j"]:
            with begin():
                out << sum([1 for v in values(idx[x].unwrap_or(empty_ss()))])
    "#},
    "[0, 0]"
)]
#[case::written_back(
    indoc! {r#"
        def empty_ss() => Map(String, String):
            empty_map()
        idx: Cell(Map(String, Map(String, String))) := empty_map()
        out = test_sink()
        for x in ["a", "b"]:
            with begin():
                idx[x] := idx["k"].unwrap_or(empty_ss())
                out << sum([1 for v in values(idx[x].unwrap_or(empty_ss()))])
    "#},
    "[0, 0]"
)]
fn unwrap_or_on_an_entry_of_a_map_of_maps(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A checked lookup in a writing transaction at keys a data source delivers, the storefront's
/// `inventory[req.body.sku]` shape: the absent key `2` answers `none` against its own
/// transaction's snapshot rather than waiting for every transaction's, and the replies at the
/// present key `1` around it go out too.
#[test]
fn a_checked_lookup_at_keys_off_a_source_in_a_writing_transaction() {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
        n: Cell(Int) := 0
        out: Feed(_)
        for k in src():
            with begin():
                n := n + 1
                out << or_zero(m[k])
        out
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "src",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
            (Value::UInt(2), Value::int(1)),
        ]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    ctx.register_source(src.clone());

    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);
    let mut result = producer.run();
    result.compact();
    // The live `main` output hands each morsel's answer as it lands, so the rows arrive in
    // morsel order.
    assert_eq!(result.in_key_order(), make_int_stream(&[10, 0, 10]));
}

/// A checked lookup answers against its own transaction's snapshot: the first transaction's
/// `m` lacks key `2` and the second's holds what the first wrote there.
#[test]
fn a_checked_lookup_reads_its_own_transactions_snapshot() {
    check_sink(
        indoc! {r#"
            m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
            out = test_sink()
            for r in [5, 7]:
                with begin():
                    out << (match m[2]:
                        case Option::some(v): v
                        case Option::none: 0)
                    m[2] := r
        "#},
        "[0, 5]",
    );
}

/// A checked lookup in a loop that writes the map back at the looked-up key: the read-modify-write
/// counter `m[r] := or_zero(m[r]) + 1` over an **induction** map, at a key the seed holds.
#[test]
fn a_counter_over_an_induction_map_at_a_present_key() {
    let value = final_mut_var_value(indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m: Mut(Map(Int, Int)) := box(map([(3, 0)]))
        for r in [3, 3]:
            m[r] := or_zero(m[r]) + 1
        m
    "#});
    assert_eq!(map_entries_int(&value), vec![(3, 2)]);
}

/// The same counter starting at a key the seed does not hold: the first position's lookup
/// answers `none` against that position's snapshot of `m`, and the second reads the first's
/// write.
#[test]
fn a_counter_over_an_induction_map_at_an_absent_key() {
    let value = final_mut_var_value(indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v):
                    v
                case Option::none:
                    0
        m: Mut(Map(Int, Int)) := box(map([(1, 10)]))
        for r in [3, 3]:
            m[r] := or_zero(m[r]) + 1
        m
    "#});
    assert_eq!(map_entries_int(&value), vec![(1, 10), (3, 2)]);
}

/// A key read after a write in the same transaction uses the updated value of the key variable.
/// Each transaction writes the key it has just counted to, so every commit order gives the
/// same map.
#[test]
fn a_keyed_write_at_a_mutable_variable_key() {
    let value = final_mut_var_value(indoc! {r#"
        n: Cell(Int) := 0
        log: Cell(Map(Int, Int)) := empty_map()
        for r in [1, 2, 3]:
            with begin():
                n := n + 1
                log[n] := 5
        await_final(log)
    "#});
    assert_eq!(map_entries_int(&value), vec![(1, 5), (2, 5), (3, 5)]);
}

/// A keyed write whose value is a conditional expression commits at every key: the `if`
/// selects the value, and the write is on the block's spine.
#[test]
fn a_keyed_write_of_a_conditional_value_inside_a_block() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
        for r in [1, 2]:
            with begin():
                m[r] := 5 if r > 1 else 6
        await_final(m)
    "#});
    assert_eq!(map_entries_int(&value), vec![(1, 6), (2, 5)]);
}

/// A keyed write under an `if` inside a block, which
/// `src/ccl/design/mutability.md`, "General in-transaction conditionals (and conditional writes)"
/// admits.
#[test]
fn a_keyed_write_under_an_if_inside_a_block() {
    let value = final_mut_var_value(indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
        for r in [1, 2]:
            with begin():
                if r > 1:
                    m[r] := 5
        await_final(m)
    "#});
    assert_eq!(map_entries_int(&value), vec![(1, 10), (2, 5)]);
}

/// ``match m: case `tag(w): <writes>`` inside a `with begin():` block. The arms
/// route their writes per path exactly as an `if` arm's do — lowering shares
/// `match`'s tag rules through `lower_match_over`, and the phase converts the
/// tag-`Case` to guards before the footprint scan and the decision walk see it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn match_dispatch_inside_a_transaction_block() {
    check_scalar(
        indoc! {"
            bal: Cell(Int) := 0
            for m in [`dep(10), `wd(3)]:
                with begin():
                    match m:
                        case `dep(n):
                            bal := bal + n
                        case `wd(k):
                            bal := bal - k
            await_final(bal)"},
        Value::int(7),
    );
}

/// A reply tap fed from one `match` arm inside the block. The tap fires on that
/// arm's commits only, which is what its `` `fired ``/`` `idle `` tag records.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn match_arm_reply_inside_a_transaction_block() {
    check_scalar(
        indoc! {"
            resp: Feed(_)
            bal: Cell(Int) := 0
            for m in [`dep(10), `wd(3)]:
                with begin():
                    match m:
                        case `dep(n):
                            bal := bal + n
                            resp << n
                        case `wd(k):
                            bal := bal - k
            sum(resp)"},
        Value::int(10),
    );
}

/// A guarded *induction* write inside a block is rejected through a `match` arm as
/// through an `if` arm. Without the arm the write escapes the pre-strip check and
/// reaches `transact_phase`'s unrecorded-write-key panic, so the rejection is what
/// keeps a real diagnostic in front of the author.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn guarded_induction_write_in_a_match_arm_is_rejected() {
    check_compile_error(
        indoc! {"
            bal: Cell(Int) := 0
            cnt := 0
            for m in [`dep(10), `wd(3)]:
                with begin():
                    bal := bal + 1
                    match m:
                        case `dep(n):
                            cnt += 1
                        case `wd(k):
                            bal := bal - k
            await_final(bal)"},
        "is written under an `if` or a `match` arm inside",
    );
}

/// A root cell seeded from a loop long enough that the seed takes
/// many pulls to settle.
///
/// A seed is ordinary dataflow on the commit side as on the induction side: the store
/// opens on the pull its whole seed has arrived, and until then it is undecided, so a
/// writer reads no frontier to build an attempt against. Resolving it inside `subscribe`
/// would bound a program by how far its seed's input can advance before the runtime has
/// started; the cases straddle eight positions to catch a read bounded there.
#[rstest]
#[case::seven(7, 28 - 1)]
#[case::eight(8, 36 - 1)]
#[case::twenty(20, 210 - 1)]
fn a_transactional_variable_seeds_from_a_long_loops_result(#[case] n: i64, #[case] expect: i64) {
    let items = (1..=n)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    check_tile(
        &format!(
            indoc! {r#"
                first := 0
                for x in [{items}]:
                    first += x
                total: Cell(Int) := first
                for r in [1]:
                    with begin():
                        total := total - r
                await_final(total)
            "#},
            items = items,
        ),
        Tile::Scalar(ColumnValue::ints(vec![expect])),
    );
}

/// Transaction history and fan-out state stay bounded while a live source delivers 5, 20 or
/// 40 items. The cases cover one writer, two writers and two blocks in one loop. Sampling each
/// drained delivery detects growth before closure can reclaim the history.
#[rstest]
#[timeout(Duration::from_secs(30))]
#[case::five(5)]
#[case::twenty(20)]
#[case::forty(40)]
fn a_transaction_loop_holds_a_bounded_store_state_at_any_length(#[case] n: usize) {
    let shapes = [
        (
            "one loop",
            formatdoc! {"
                total: Cell(Int) := 0
                for x in source1():
                    with begin():
                        total := total + x
                await_final(total)
            "},
        ),
        (
            "two loops over one variable",
            formatdoc! {"
                total: Cell(Int) := 0
                for x in source1():
                    with begin():
                        total := total + x
                for y in source1():
                    with begin():
                        total := total + y
                await_final(total)
            "},
        ),
        (
            "one loop with two blocks",
            formatdoc! {"
                total: Cell(Int) := 0
                for x in source1():
                    with begin():
                        total := total + x
                    with begin():
                        total := total + 1
                await_final(total)
            "},
        ),
    ];
    for (shape, code) in shapes {
        let peak = peak_held_values(&code, n);
        let held = |kind: &str| peak.get(kind).copied().expect("the loop has the operator");
        assert!(
            held("Commit") <= 7,
            "{shape}: the commit operator held {} values",
            held("Commit")
        );
        assert!(
            held("FanOut") <= 21,
            "{shape}: the fans held {} values",
            held("FanOut")
        );
    }
}

fn check_serial_result(code: &str, allowed: &[i64]) {
    let result = cambra::interpreter::tile_operators::scalar_tile_to_column_value(run_program(
        &LoadedProgram::test(code),
    ))
    .as_single()
    .unwrap();
    assert!(
        allowed.iter().any(|&value| result == Value::int(value)),
        "no serial order gives {result:?}, expected one of {allowed:?}"
    );
}

/// Compare the entire keyed result so two replies must come from the same serial order.
fn check_serial_replies(code: &str, allowed: &[&str]) {
    let result = crate::it::differential::run_compiled(code);
    let crate::it::differential::Compiled::Value(v) = result else {
        panic!("the program produced no value: {result}");
    };
    assert!(
        allowed.contains(&v.to_string().as_str()),
        "no serial order gives {v}, expected one of {allowed:?}"
    );
}

/// A `with begin():` block on an assignment's right-hand side is the value of its last
/// statement, read in the transaction's snapshot after its own writes (`docs/chl-spec.md`, "A
/// block is also the value it computes"). Outside a loop the transaction commits once, and the
/// code after it reads that commit's value.
#[rstest]
#[case::after_its_write(indoc! {"
    pool: Cell(Int) := 100
    x = with begin():
        pool := pool - 10
        pool * 2
    x
"}, &[180])]
// The doubling block sees 100 plus whichever increments committed first. Its branch returns 2.
// Both increments contribute once, and each earlier increment contributes a second time.
#[case::a_branch_value_after_a_loop(indoc! {"
    pool: Cell(Int) := 100
    for r in [1, 2]:
        with begin():
            pool := pool + r
    x = with begin():
        if pool > 200:
            pool := 0
            1
        else:
            pool := pool * 2
            2
    x * 1000 + await_final(pool)
"}, &[2203, 2204, 2205, 2206])]
fn a_block_value_outside_a_loop(#[case] code: &str, #[case] expected: &[i64]) {
    check_serial_result(code, expected);
}

/// A list may read a binding whose value commits a transaction: the elements read the value,
/// and the transaction commits once.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_list_reads_a_binding_that_commits() {
    check_scalar(
        indoc! {"
            stock: Cell(Int) := 10
            def take(n: Int):
                with begin():
                    stock := stock - n
                n
            x = take(1)
            sum([x, x + 1]) * 100 + await_final(stock)
        "},
        Value::int(309),
    );
}

/// A list literal's elements are constants once the program is compiled, and a block's value is
/// known only when its transaction commits, so a list of one is refused.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_block_value_in_a_list_is_refused() {
    check_compile_error(
        indoc! {"
            stock: Cell(Int) := 10
            x = with begin():
                stock := stock - 1
                stock
            [x, x]
        "},
        "a list element has to be a value here",
    );
}

/// Inside a loop each iteration binds its own block's value, and a reply after the block is
/// indexed by the iteration. Every path commits, so a path that writes nothing still has a value:
/// where the bare `if` fails there is no deny.
#[rstest]
#[case::the_written_value(indoc! {"
    pool: Cell(Int) := 100
    out = test_sink()
    for r in [10, 20, 30]:
        left = with begin():
            pool := pool - r
            pool
        out << left
"}, "[90, 70, 40]")]
#[case::a_binding_in_the_loop(indoc! {"
    pool: Cell(Int) := 100
    out = test_sink()
    for r in [10, 20, 30]:
        y = r * 2
        left = with begin():
            pool := pool - y
            pool
        out << left
"}, "[80, 40, -20]")]
#[case::each_branch_ends_in_its_value(indoc! {r#"
    pool: Cell(Int) := 100
    out = test_sink()
    for r in [30, 50, 40, 20]:
        msg = with begin():
            if pool >= r:
                pool := pool - r
                "ok"
            else:
                "insufficient"
        out << msg
"#}, r#"["ok", "ok", "insufficient", "ok"]"#)]
#[case::a_path_that_writes_nothing(indoc! {"
    pool: Cell(Int) := 100
    seen: Cell(Int) := 0
    out = test_sink()
    for r in [30, 50, 40, 20]:
        left = with begin():
            seen := seen + 1
            if pool >= r:
                pool := pool - r
            pool * 10 + seen
        out << left
"}, "[701, 202, 203, 4]")]
#[case::each_arm_ends_in_its_value(indoc! {"
    pool: Cell(Int) := 100
    out = test_sink()
    for r in [`take(30), `give(5), `take(200)]:
        msg = with begin():
            match r:
                case `take(n):
                    if pool >= n:
                        pool := pool - n
                        pool
                    else:
                        -1
                case `give(n):
                    pool := pool + n
                    pool
        out << msg
"}, "[70, 75, -1]")]
// Over a concatenation, whose positions have no order: the blocks' transactions order no
// loop, and each position keeps its own value.
#[case::over_a_concatenation(indoc! {"
    seen: Cell(Int) := 0
    out = test_sink()
    for x in [1, 2] ++ [3]:
        doubled = with begin():
            seen := seen + 1
            x * 2
        out << doubled
"}, "[`0(0): 2, `0(1): 4, `1(0): 6]")]
// A transaction that writes nothing commits nothing: its value is one snapshot of the variables it
// reads.
#[case::a_snapshot(indoc! {"
    a: Cell(Int) := 1
    b: Cell(Int) := 2
    out = test_sink()
    x = with begin():
        (a, b)
    out << x.0 * 10 + x.1
"}, "[(): 12]")]
fn a_block_value_in_a_loop(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A feed whose positions depend on a block's value: fed in a loop iterating a block's values,
/// under a condition reading the value, or under any condition in such a loop. A condition
/// reading a value the block's store computes, or a loop over the block's values, has no
/// spelling where the channel is declared, so the channel gates its values instead of refining
/// its domain. A read-only block's value outside a loop is read once before the condition.
#[rstest]
#[case::a_feed_of_the_value_in_a_loop(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool := pool - r
            pool
        out << x
"}, "[99, 97, 94]")]
#[case::a_condition_on_the_value_in_a_loop(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool := pool - r
            pool
        if x > 95:
            out << x
"}, "[99, 97]")]
#[case::any_condition_in_a_loop_reading_a_value(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool := pool - r
            pool
        if r > 1:
            out << r
"}, "[1: 2, 2: 3]")]
#[case::a_match_on_the_value(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool := pool - r
            `a(r) if r > 1 else `b(r)
        match x:
            case `a(v):
                out << v
            case `b(w):
                pass
"}, "[1: 2, 2: 3]")]
#[case::a_read_only_value_in_a_loop(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool
        if x > r * 40:
            out << r
"}, "[1, 2]")]
#[case::a_condition_on_the_value_outside_a_loop(indoc! {"
    x = with begin():
        pool := pool - 1
        pool
    if x > 50:
        out << x
    out << 0
"}, "[`out<<(()): 99, `out<<#1(()): 0]")]
#[case::an_elif_chain_on_the_value_in_a_loop(indoc! {"
    for r in [1, 2, 3]:
        x = with begin():
            pool := pool - r
            pool
        if x > 98:
            out << 1
        elif x > 96:
            out << 2
        else:
            out << 3
"}, "[`out<<(0): 1, `out<<#1(1): 2, `out<<#2(2): 3]")]
#[case::an_elif_chain_on_the_value_outside_a_loop(indoc! {"
    x = with begin():
        pool := pool - 2
        pool
    if x > 98:
        out << 1
    elif x > 96:
        out << 2
    else:
        out << 3
"}, "[`out<<#1(()): 2]")]
#[case::a_default_arm_on_the_value_outside_a_loop(indoc! {"
    x = with begin():
        pool := pool - 1
        `a(pool) if pool > 200 else `b(pool)
    match x:
        case `a(v):
            out << v
        case _:
            out << 0
"}, "[`out<<#1(()): 0]")]
#[case::a_condition_on_a_read_only_value_outside_a_loop(indoc! {"
    x = with begin():
        pool
    if x > 50:
        out << x
    out << 0
"}, "[`out<<(()): 100, `out<<#1(()): 0]")]
fn a_feed_depending_on_a_block_value(#[case] code: &str, #[case] expected: &str) {
    check_sink(
        &format!("pool: Cell(Int) := 100\nout = test_sink()\n{code}"),
        expected,
    );
}

/// The transactions of a writing block in a branch commit only at the positions where the
/// branch runs: its site's source is restricted to them. Outside a loop the source is the
/// singleton, which the `if` empties or keeps.
#[rstest]
#[case::an_if_that_fails(indoc! {"
    x = 1
    if x > 2:
        with begin():
            pool := pool - 1
"}, 100)]
#[case::an_if_that_holds(indoc! {"
    x = 3
    if x > 2:
        with begin():
            pool := pool - 1
"}, 99)]
#[case::an_if_in_a_loop(indoc! {"
    for r in [10, 20, 30]:
        if r > 15:
            with begin():
                pool := pool - r
"}, 50)]
#[case::an_else_in_a_loop(indoc! {"
    for r in [10, 20, 30]:
        if r > 15:
            with begin():
                pool := pool - r
        else:
            with begin():
                pool := pool + 1
"}, 51)]
#[case::a_condition_on_a_binding_in_the_loop(indoc! {"
    for r in [10, 20, 30]:
        y = r * 2
        if y > 30:
            with begin():
                pool := pool - y
"}, 0)]
#[case::nested_ifs(indoc! {"
    for r in [10, 20, 30]:
        if r > 15:
            y = r + 1
            if y < 25:
                with begin():
                    pool := pool - y
"}, 79)]
#[case::a_match_arm(indoc! {"
    for r in [10, 20, 30]:
        match (`a(r) if r > 15 else `b(r)):
            case `a(v):
                with begin():
                    pool := pool - v
            case `b(w):
                pass
"}, 50)]
#[case::a_block_reading_a_binding_in_the_loop(indoc! {"
    for r in [10, 20, 30]:
        y = r * 2
        with begin():
            pool := pool - y
"}, -20)]
// A loop under a branch runs at all of its positions or at none.
#[case::a_loop_under_an_if_that_holds(indoc! {"
    c = 1
    if c > 0:
        for r in [1, 2]:
            with begin():
                pool := pool - r
"}, 97)]
#[case::a_loop_under_an_if_that_fails(indoc! {"
    c = 0
    if c > 0:
        for r in [1, 2]:
            with begin():
                pool := pool - r
"}, 100)]
#[case::a_loop_under_an_else_over_a_binding_of_the_branch(indoc! {"
    c = 0
    if c > 0:
        with begin():
            pool := pool + 10
    else:
        ys = [1, 2, 3]
        for r in ys:
            with begin():
                pool := pool - r
"}, 94)]
#[case::a_branch_in_a_loop_under_a_branch(indoc! {"
    c = 1
    if c > 0:
        for r in [1, 2, 3]:
            if r > 1:
                with begin():
                    pool := pool - r
"}, 95)]
// A condition on the loop's accumulator reads its value at each position.
#[case::a_condition_on_an_accumulator(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + r
        if n > 2:
            with begin():
                pool := pool - r
"}, 95)]
#[case::a_condition_on_an_accumulator_written_after_the_block(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        if n > 0:
            with begin():
                pool := pool - r
        n := n + r
"}, 95)]
#[case::a_condition_on_a_binding_reading_an_accumulator(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + r
        m = n * 2
        if m > 4:
            with begin():
                pool := pool - r
"}, 95)]
#[case::a_block_reading_the_accumulator_its_condition_reads(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + r
        if n > 2:
            with begin():
                pool := pool - n
"}, 91)]
fn a_writing_block_in_a_branch(#[case] code: &str, #[case] expected: i64) {
    check_scalar(
        &format!("pool: Cell(Int) := 100\n{code}\nawait_final(pool)\n"),
        Value::int(expected),
    );
}

/// A block reads its loop's accumulator as the accumulator stands where the block does, before
/// the writes later in the iteration, between two of them, or after them all. A read in a block
/// that writes the accumulator itself stands between the block's writes.
#[rstest]
#[case::before_its_write(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        with begin():
            pool := pool - n
        n := n + r
"}, 96)]
#[case::between_two_writes(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + 1
        with begin():
            pool := pool - n
        n := n + 10
"}, 64)]
#[case::through_a_binding_before_its_write(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        m = n * 2
        with begin():
            pool := pool - m
        n := n + r
"}, 92)]
#[case::after_its_write(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + r
        with begin():
            pool := pool - n
"}, 90)]
#[case::before_its_write_in_the_block(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        with begin():
            pool := pool - n
            n := n + r
"}, 96)]
#[case::before_and_after_its_write_in_the_block(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        with begin():
            pool := pool - n
            n := n + r
            pool := pool - n * 2
"}, 76)]
#[case::between_its_write_in_the_block_and_a_later_write(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        with begin():
            n := n + r
            pool := pool - n
        n := n + 10
"}, 60)]
fn a_block_reads_its_loops_accumulator_where_it_stands(#[case] code: &str, #[case] expected: i64) {
    check_scalar(
        &format!("pool: Cell(Int) := 100\n{code}\nawait_final(pool)\n"),
        Value::int(expected),
    );
}

/// A block reads its loop's accumulator where it stands when a function call the loop makes
/// writes the accumulator, before the call, after it, or between it and a later write.
#[rstest]
#[case::after_the_call(indoc! {"
    c := 0
    for r in [1, 2, 3]:
        y = bump(&c)
        with begin():
            pool := pool - c
"}, 94)]
#[case::before_the_call(indoc! {"
    c := 0
    for r in [1, 2, 3]:
        with begin():
            pool := pool - c
        y = bump(&c)
"}, 97)]
#[case::between_the_call_and_a_later_write(indoc! {"
    c := 0
    for r in [1, 2, 3]:
        y = bump(&c)
        with begin():
            pool := pool - c
        c := c + 100
"}, -206)]
fn a_block_reads_an_accumulator_a_call_writes_where_it_stands(
    #[case] code: &str,
    #[case] expected: i64,
) {
    let bump = indoc! {"
        def bump(p: Mut(Int)):
            p := p + 1
            p * 10
    "};
    check_scalar(
        &format!("{bump}\npool: Cell(Int) := 100\n{code}\nawait_final(pool)\n"),
        Value::int(expected),
    );
}

/// A block reads an accumulator where it stands when a block writes the accumulator later in the
/// iteration: a later block, or the block itself between two reads.
#[rstest]
#[case::written_by_a_later_block(indoc! {"
    cnt := 0
    a: Cell(Int) := 0
    b: Cell(Int) := 0
    for x in [3, 1, 2]:
        with begin():
            a := a + cnt
        with begin():
            b := b + cnt
            cnt := cnt + 1
    await_final(a) * 100 + await_final(b)
"}, 303)]
#[case::written_between_two_reads_in_the_block(indoc! {"
    cnt := 0
    a: Cell(Int) := 0
    for x in [3, 1, 2]:
        with begin():
            a := a + cnt
            cnt := cnt + 1
            a := a + cnt * 100
    await_final(a)
"}, 603)]
fn a_block_reads_an_accumulator_a_block_writes_where_it_stands(
    #[case] code: &str,
    #[case] expected: i64,
) {
    check_scalar(code, Value::int(expected));
}

/// A reply fed inside a block reads a loop-body binding and an accumulator where the block
/// stands.
#[rstest]
#[case::a_loop_body_binding(indoc! {"
    out = test_sink()
    n: Cell(Int) := 0
    for x in [3, 1, 2]:
        y = x * 10
        with begin():
            n := n + y
            out << n + y
"}, "[60, 50, 80]")]
#[case::an_accumulator_written_after_the_block(indoc! {"
    out = test_sink()
    cnt := 0
    a: Cell(Int) := 0
    for x in [3, 1, 2]:
        with begin():
            a := a + cnt
            out << cnt
        cnt := cnt + 1
"}, "[0, 1, 2]")]
#[case::an_accumulator_the_block_writes_after_the_reply(indoc! {"
    out = test_sink()
    cnt := 0
    a: Cell(Int) := 0
    for x in [3, 1, 2]:
        with begin():
            a := a + cnt
            out << cnt
            cnt := cnt + 1
"}, "[0, 1, 2]")]
fn a_reply_in_a_block_reads_where_the_block_stands(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

/// A block in value position in a branch: its value is read where the block stands, at the
/// positions the branch runs at, which are the positions its site commits at, whether it writes or
/// only reads. The code around the branch runs at every position.
#[rstest]
#[case::fed_in_the_branch(indoc! {"
    for r in [1, 2, 3]:
        if r > 1:
            x = with begin():
                pool := pool - r
                pool
            out << x
"}, &["[1: 98, 2: 95]", "[1: 95, 2: 97]"])]
#[case::beside_an_else_that_feeds(indoc! {"
    for r in [1, 2, 3]:
        if r > 1:
            x = with begin():
                pool := pool - r
                pool
            out << x
        else:
            out << 0 - r
"}, &["[`out<<(1): 98, `out<<(2): 95, `out<<#1(0): -1]", "[`out<<(1): 95, `out<<(2): 97, `out<<#1(0): -1]"])]
// The condition reads a binding the block's store never names: the site gates its source on it.
#[case::outside_a_loop_on_a_binding(indoc! {"
    c = 3
    if c > 1:
        x = with begin():
            pool := pool - c
            pool
        out << x
    out << 0
"}, &["[`out<<(()): 97, `out<<#1(()): 0]"])]
#[case::a_block_that_only_reads(indoc! {"
    for r in [1, 2, 3]:
        if r > 1:
            x = with begin():
                pool
            out << x + r
"}, &["[1: 102, 2: 103]"])]
// A read-only block in a loop under a branch, and under a condition on its loop's accumulator.
#[case::a_read_only_block_in_a_loop_under_an_if(indoc! {"
    c = 1
    if c > 0:
        for r in [1, 2]:
            with begin():
                out << pool + r
    out << 0
"}, &["[`out<<(0): 101, `out<<(1): 102, `out<<#1(()): 0]"])]
#[case::a_read_only_block_under_a_condition_on_an_accumulator(indoc! {"
    n := 0
    for r in [1, 2, 3]:
        n := n + r
        if n > 2:
            with begin():
                out << pool + r
"}, &["[1: 102, 2: 103]"])]
fn a_block_value_in_a_branch(#[case] code: &str, #[case] expected: &[&str]) {
    check_serial_replies(
        &format!("pool: Cell(Int) := 100\nout = test_sink()\n{code}"),
        expected,
    );
}

/// A feed inside a block in a branch whose condition reads a binding around it: the reply is
/// keyed by the singleton's item, and the store's types never name the binding, since the site
/// gates its source on the condition.
#[test]
fn a_feed_in_a_block_under_a_condition_on_a_binding() {
    check_sink(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            c = 3
            if c > 1:
                with begin():
                    pool := pool - c
                    out << pool
            out << 0
        "},
        "[`out<<(0): 97, `out<<#1(()): 0]",
    );
}

/// A block's value in a branch feeding an accumulator: the loop's writer reads the value at the
/// position its item carries, and the `else` arm adds where the block did not run.
#[test]
fn a_block_value_in_a_branch_feeds_an_accumulator() {
    check_scalar(
        indoc! {"
            pool: Cell(Int) := 100
            total := 0
            for r in [1, 2, 3]:
                if r > 1:
                    x = with begin():
                        pool := pool - r
                        pool
                    total := total + x
                else:
                    total := total + 1000
            total
        "},
        Value::int(1193),
    );
}

/// A block reading the value of an earlier block, in itself or in the condition it runs under,
/// runs at a position once the earlier block's transaction has committed its value there: its
/// site's source carries the earlier block's values. The earlier block writes the variable the
/// later one writes, or another one.
#[rstest]
#[case::another_variable(indoc! {"
    for r in [10, 20, 30]:
        v = with begin():
            pool := pool - r
            r * 2
        with begin():
            log := log + v
    await_final(log)
"}, 120)]
#[case::a_condition_on_it(indoc! {"
    for r in [10, 20, 30]:
        v = with begin():
            pool := pool - r
            r * 2
        if v > 30:
            with begin():
                log := log + v
    await_final(log)
"}, 100)]
#[case::outside_a_loop(indoc! {"
    v = with begin():
        pool := pool - 10
        7
    if v > 5:
        with begin():
            log := log + v
    await_final(log)
"}, 7)]
#[case::the_same_variable(indoc! {"
    for r in [10, 20, 30]:
        v = with begin():
            pool := pool - r
            r * 2
        with begin():
            pool := pool + v
    await_final(pool)
"}, 160)]
// Both blocks write the same variable, so they share a store, which computes the value the
// second block's condition reads: the second site's source is gated on it.
#[case::a_condition_on_it_writing_the_same_variable(indoc! {"
    for r in [10, 20, 30]:
        v = with begin():
            pool := pool - r
            r * 2
        if v > 30:
            with begin():
                pool := pool + 1
    await_final(pool)
"}, 42)]
// A block that only reads is a site too, and its value is carried as a writing block's is.
#[case::a_condition_on_a_read_only_value(indoc! {"
    for r in [10, 20, 30]:
        v = with begin():
            pool
        if v > r * 4:
            with begin():
                log := log + 1
    await_final(log)
"}, 2)]
fn a_block_reading_another_blocks_value(#[case] code: &str, #[case] expected: i64) {
    check_scalar(
        &format!("pool: Cell(Int) := 100\nlog: Cell(Int) := 0\n{code}\n"),
        Value::int(expected),
    );
}

/// A block reading another block's value over a concatenation is not compiled yet: the later
/// site's source carries the earlier block's values per part of the concatenation, which no
/// tagged form of a fed source builds. It is refused as an internal error.
#[test]
fn a_block_reading_another_blocks_value_over_a_concatenation_is_refused() {
    check_compile_error(
        indoc! {"
            p: Cell(Int) := 0
            q: Cell(Int) := 0
            for x in [1, 2] ++ [3]:
                v = with begin():
                    p := p + x
                    p
                with begin():
                    q := q + v
            await_final(q)
        "},
        "no tagged fed form is built yet",
    );
}

/// A block in value position ends in a value on every path.
#[rstest]
#[case::a_write(indoc! {"
    pool: Cell(Int) := 100
    x = with begin():
        pool := pool - 1
    x
"}, "ends in an expression, or in an `if`, `match` or `try` whose blocks each end in one")]
#[case::an_if_with_no_else(indoc! {"
    pool: Cell(Int) := 100
    x = with begin():
        if pool > 1:
            pool := pool - 1
            pool
    x
"}, "ends in an `if` with an `else`")]
fn a_block_value_without_a_value_is_refused(#[case] code: &str, #[case] needle: &str) {
    check_compile_error(code, needle);
}

/// A block's value is final at its item's commit: each request is answered while the source is
/// still open, and a reply is complete as far as its request is.
#[test]
fn a_block_value_replies_while_its_source_is_open() {
    use cambra::ccl::{BaseType, Type};
    use cambra::interpreter::{Extent, TestDataSource, Value, sort_function_by_domain};

    let code = indoc! {r#"
        resps: Feed(_)
        pool: Cell(Int) := 100
        for req in source1():
            left = with begin():
                if pool >= req:
                    pool := pool - req
                pool
            resps << left
        resps
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut producer = crate::it::serving::ProgramRunner::new(compiled);

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[
            (Value::UInt(0), Value::int(30)),
            (Value::UInt(1), Value::int(50)),
        ]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
    let mut open = producer.run();
    open.compact();
    let Tile::DataFunction {
        domain_predicate, ..
    } = &open
    else {
        panic!("the replies are a collection, got {open:?}")
    };
    let delivered = Predicate::at_or_below(Value::UInt(1));
    assert!(
        domain_predicate.subsumes(&delivered) && delivered.subsumes(domain_predicate),
        "only the first two requests are complete while the source stays open, got {domain_predicate:?}"
    );
    let Tile::DataFunction {
        domain, codomain, ..
    } = sort_function_by_domain(open)
    else {
        unreachable!("checked above")
    };
    assert_eq!(
        (*domain, *codomain),
        (
            Tile::from_uints(vec![0, 1]),
            Tile::Scalar(ColumnValue::ints(vec![70, 20]))
        ),
        "each request is answered while the source is open"
    );

    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .add_data(&[(Value::UInt(2), Value::int(40))]);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    let mut result = producer.run();
    result.compact();
    assert_eq!(
        sort_function_by_domain(result),
        sort_function_by_domain(make_int_stream(&[70, 20, 20])),
    );
}

/// A block in value position inside a loop that lowers to a function over its items runs once per
/// application of that function, which `transact_phase` cannot key, so it is refused before the
/// phase.
#[rstest]
#[case::through_a_call_in_a_feed(indoc! {"
    pool: Cell(Int) := 100
    def take(n):
        left = with begin():
            pool := pool - n
            pool
        left * 2
    out: Feed(_)
    for r in [10, 20]:
        out << take(r)
    out
"})]
#[case::inside_a_nested_loop(indoc! {"
    pool: Cell(Int) := 100
    out: Feed(_)
    for i in [1, 2]:
        for r in [10, 20]:
            left = with begin():
                pool := pool - r
                pool
            out << left
    out
"})]
fn a_block_value_under_a_lambda_is_refused(#[case] code: &str) {
    check_compile_error(
        code,
        "a `with begin():` block in value position, or one an exception escapes, is not \
         compiled yet",
    );
}

/// A block in value position in a loop that reads an accumulator the loop writes, or a binding
/// computed from one, is refused at the block: its store would read the loop while the loop reads
/// the store.
#[rstest]
#[case::an_accumulator_of_the_loop(
    indoc! {"
        pool: Cell(Int) := 100
        out: Feed(_)
        acc := 0
        for r in [10, 20, 30]:
            acc += r
            got = with begin():
                pool := pool - acc
                pool
            out << got
        out
    "},
    "reads a variable its loop accumulates into"
)]
#[case::a_binding_computed_from_an_accumulator(
    indoc! {"
        pool: Cell(Int) := 100
        out: Feed(_)
        acc := 0
        for r in [10, 20, 30]:
            acc += r
            d = acc * 2
            got = with begin():
                pool := pool - d
                pool
            out << got
        out
    "},
    "reads a variable its loop accumulates into, or a binding computed from one"
)]
fn a_block_value_reading_its_loop_is_refused_at_the_block(
    #[case] code: &str,
    #[case] needle: &str,
) {
    let message = compile_panic(code);
    assert!(
        message.contains(needle)
            && message.contains("with begin():")
            && !message.contains("internal compiler error"),
        "{message}"
    );
}

/// A function body ending in a block whose last statement has a value is refused at that
/// statement, which lowering would otherwise discard as one that does nothing. A block ending in a
/// feed has no value to keep.
#[rstest]
#[case::a_variable(indoc! {"
    pool: Cell(Int) := 100
    out: Feed(_)
    def take(n):
        with begin():
            pool := pool - n
            pool
    out << take(10)
    out
"})]
#[case::a_call(indoc! {"
    pool: Cell(Int) := 100
    out: Feed(_)
    def twice(x):
        x * 2
    def take(n):
        with begin():
            pool := pool - n
            twice(pool)
    out << take(10)
    out
"})]
#[case::an_if(indoc! {"
    pool: Cell(Int) := 100
    out: Feed(_)
    def take(n):
        with begin():
            pool := pool - n
            if pool > 50:
                1
            else:
                2
    out << take(10)
    out
"})]
fn a_function_ending_in_a_valued_block_is_refused(#[case] code: &str) {
    let message = compile_panic(code);
    assert!(
        message.contains("a function body that ends in a `with begin():` block whose last")
            && !message.contains("causes nothing"),
        "{message}"
    );
}

/// The function's value bound from its block, and a block ending in a feed, compile.
#[test]
fn a_function_ending_in_a_bound_block_value_or_a_feed() {
    crate::it::differential::check_dispatched_outcomes(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            def take(n):
                left = with begin():
                    pool := pool - n
                    pool
                left
            def spend(n):
                with begin():
                    pool := pool - n
                    out << pool
            out << take(10)
            spend(20)
        "},
        &[
            "[`out<<(()): 90, `spend()/spend.out<<(0): 70]",
            "[`out<<(()): 70, `spend()/spend.out<<(0): 80]",
        ],
    );
}

/// A block in a loop reads the value an earlier block in the loop committed at the same position.
#[test]
fn a_block_value_reads_an_earlier_block_in_its_loop() {
    check_serial_replies(
        indoc! {"
            pool: Cell(Int) := 100
            seen: Cell(Int) := 0
            out = test_sink()
            for r in [10, 20]:
                a = with begin():
                    pool := pool - r
                    pool
                b = with begin():
                    seen := seen + 1
                    seen + a
                out << b
        "},
        // The two draws yield (90, 70) or (70, 80) by item. The counter adds
        // (1, 2) or (2, 1) according to the order in which the second site commits.
        &["[91, 72]", "[92, 71]", "[71, 82]", "[72, 81]"],
    );
}

/// A binding computed from an earlier block's value, and a block in statement position reading
/// that value, read what the earlier block's transaction committed at the same position.
#[rstest]
#[case::a_binding_computed_from_it(
    indoc! {"
        pool: Cell(Int) := 100
        seen: Cell(Int) := 0
        out = test_sink()
        for r in [10, 20]:
            a = with begin():
                pool := pool - r
                pool
            c = a + 1
            b = with begin():
                seen := seen + c
                seen
            out << b
    "},
    // Add each balance plus one to the running total in either order.
    &["[91, 162]", "[162, 71]", "[71, 152]", "[152, 81]"]
)]
#[case::a_block_in_statement_position(
    indoc! {"
        pool: Cell(Int) := 100
        seen: Cell(Int) := 0
        out = test_sink()
        for r in [10, 20]:
            a = with begin():
                pool := pool - r
                pool
            with begin():
                seen := seen + a
                out << seen
    "},
    // The same four orders with the balances themselves.
    &["[90, 160]", "[160, 70]", "[70, 150]", "[150, 80]"]
)]
fn a_block_reads_an_earlier_blocks_value_through_a_binding_or_in_statement_position(
    #[case] code: &str,
    #[case] expected: &[&str],
) {
    check_serial_replies(code, expected);
}

/// A block in statement position reads a binding computed from its loop's accumulator at its own
/// position.
#[test]
fn a_block_in_statement_position_reads_a_binding_computed_from_an_accumulator() {
    check_sink(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            acc := 0
            for r in [10, 20, 30]:
                acc += r
                d = acc * 2
                with begin():
                    pool := pool - d
                    out << pool
        "},
        "[80, 20, -100]",
    );
}

/// A loop's induction accumulator reads its block's value after the block, once per iteration.
#[test]
fn a_block_value_feeds_an_accumulator() {
    check_scalar(
        indoc! {"
            pool: Cell(Int) := 100
            total := 0
            for r in [10, 20]:
                left = with begin():
                    pool := pool - r
                    pool
                total := total + left
            total
        "},
        Value::int(160),
    );
}

/// A statement after that loop reading the accumulator reads its final value. The loop reads its
/// block's values in the block's store, so it is placed there, and the statement goes with it.
#[test]
fn a_feed_after_the_loop_reads_the_accumulator_its_block_value_feeds() {
    check_sink(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            total := 0
            for r in [1, 2, 3]:
                x = with begin():
                    pool := pool - r
                    pool
                total := total + x
            out << total
        "},
        "[(): 290]",
    );
}

/// A feed under a condition reading a block's value in the block's loop: the value is the block's
/// store's, so the channel gates its values rather than refining its domain
/// (`src/ccl/design/mutability.md`, "A condition the channel's type cannot state").
#[test]
fn a_feed_under_a_condition_on_a_block_value() {
    check_sink(
        indoc! {"
            pool: Cell(Int) := 100
            out = test_sink()
            for r in [10, 20]:
                left = with begin():
                    pool := pool - r
                    pool
                if left > 85:
                    out << left
        "},
        "[90]",
    );
}

/// A block reading a channel its loop declares is refused: a copy of the declaring binding into
/// the block's site would be a second channel (`has_effect` in `refuse_conditional_sites`). The
/// declaration causes nothing, so the refusal rests on the binding's value holding a `Defer`.
#[test]
fn a_block_reading_a_channel_its_loop_declares_is_refused() {
    check_compile_error(
        indoc! {"
            t: Cell(Int) := 0
            for r in [1, 2]:
                o: Feed(_)
                with begin():
                    t := t + sum(o) + r
            await_final(t)
        "},
        "reading or under a condition reading a binding in its loop or branch",
    );
}

/// A top reaches a local `Mut` only through the families an induction variable has, so a top
/// that holds only cell writes leaves a loop's accumulator alone.
#[rstest]
#[case::except_induction_writes(indoc! {r#"
    def h(g: (Int => Int causes Effect except (Write(*), Raise(*)))) => Int:
        acc: Mut(Int) := 0
        for i in [1, 2, 3]:
            acc += g(i)
        acc
    h(\k -> k * 10)
"#}, 60)]
#[case::cell_writes_only(indoc! {r#"
    def h(g: (Int => Int causes WriteCell(*))) => Int:
        acc: Mut(Int) := 0
        for i in [1, 2, 3]:
            acc += g(i)
        acc
    h(\k -> k * 10)
"#}, 60)]
fn a_cell_top_does_not_reach_a_local(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A function is written only whole, so an entry of one is no place.
#[rstest]
#[case::local(indoc! {r#"
    f: Mut(Int => Int) := \k -> k
    f[2] := 5
    f(2)
"#})]
#[case::cell(indoc! {r#"
    stock: Cell(Int => Int) := \k -> k
    with begin():
        stock[2] := 5
        stock(3)
    0
"#})]
fn an_entry_of_a_function_is_no_place(#[case] code: &str) {
    check_compile_error(code, "a function is written only whole");
}

/// A clause may name a write its body never makes; the statement is then a discarded value.
#[test]
fn a_clause_naming_a_write_the_body_never_makes() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
        def update(n: Int):
            stock[0] := n
            n
        def bad(n: Int) causes only WriteCell(stock):
            n
        with begin():
            update(7)
            bad(1)
        sum(await_final(stock))
    "#};
    check_scalar(code, Value::int(7));
}

const RECORD_CELL_SIBLING_WRITES: &str = indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    with begin():
        stock.a += 6
    with begin():
        stock.b += 7
    final = await_final(stock)
    final.a * 10 + final.b
"#};

#[test]
fn record_cell_sibling_writes_use_disjoint_commit_keys() {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };

    fn check_writers(expr: &Expr) -> bool {
        if let TypedExprNode::Transact { keys, writers, .. } = &expr.node {
            assert_eq!(keys.len(), 2);
            let [a, b] = writers.as_slice() else {
                panic!("expected two writers")
            };
            for writer in [a, b] {
                assert_eq!(writer.read_keys.len(), 1, "{:?}", writer.read_keys);
                assert_eq!(writer.write_keys.len(), 1, "{:?}", writer.write_keys);
                assert_eq!(
                    writer.read_keys[0].field_key(),
                    writer.write_keys[0].field_key()
                );
            }
            assert_ne!(a.write_keys[0].field_key(), b.write_keys[0].field_key());
            true
        } else {
            expr.any_child(check_writers)
        }
    }

    let planned = compile_to(
        &LoadedProgram::test(RECORD_CELL_SIBLING_WRITES),
        Phase::Planning,
    )
    .expect("plan the sibling writes");
    assert!(check_writers(&planned));
    check_scalar(RECORD_CELL_SIBLING_WRITES, Value::int(79));
}

#[test]
fn record_cell_whole_writes_and_reads_use_one_snapshot() {
    let code = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=3, b=7)
        with begin():
            stock := (a=4, b=6)
        observed = with begin():
            stock
        final = await_final(stock)
        (observed.a + observed.b) * 100 + final.a * 10 + final.b
    "#};
    assert_eq!(
        writer_footprints(code),
        [
            "[]⇒[__cell.stock.a,__cell.stock.b]",
            "[__cell.stock.a,__cell.stock.b]⇒[]"
        ]
    );
    check_scalar(code, Value::int(1046));
}

/// A copy of a product cell's read reads the components its uses select, as the read itself
/// would, and a copy used whole reads every component.
#[test]
fn record_cell_copies_read_the_components_their_uses_select() {
    let code = indoc! {r#"
        def total(p: {a: Int, b: Int}) => Int:
            p.a + p.b
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        with begin():
            copy = stock
            again = copy
            stock.b := again.a + 10
        with begin():
            copy = stock
            stock.a := total(copy)
        final = await_final(stock)
        final.a * 100 + final.b
    "#};
    assert_eq!(
        writer_footprints(code),
        [
            "[__cell.stock.a]⇒[__cell.stock.b]",
            "[__cell.stock.a,__cell.stock.b]⇒[__cell.stock.a]"
        ]
    );
    // Updating b first leaves (12, 11). Updating a first leaves (3, 13).
    check_serial_result(code, &[1211, 313]);
}

#[test]
fn record_cell_overlapping_writes_keep_their_snapshot_dependency() {
    let code = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        with begin():
            stock.a += 3
        with begin():
            stock.a += 5
        final = await_final(stock)
        final.a * 10 + final.b
    "#};
    assert_eq!(
        writer_footprints(code),
        ["[__cell.stock.a]⇒[__cell.stock.a]"; 2]
    );
    check_scalar(code, Value::int(92));
}

#[test]
fn record_cell_await_waits_for_a_writer_of_another_field() {
    let code = indoc! {r#"
        out = test_sink()
        stock: Cell({a: Int, b: Int}) := (a=0, b=0)
        with begin():
            stock.a := 3
        for item in source1():
            with begin():
                stock.b := item
        out << await_final(stock).a
    "#};
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let loaded = LoadedProgram::test(code);
    let mut program = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    {
        let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
        source.add_data(&[(Value::UInt(0), Value::int(100))]);
        source.set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));
    }
    crate::it::serving::dispatch_until_idle(&mut program);
    assert!(out.value().is_err(), "the cell still has a live writer");
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    crate::it::serving::dispatch_until_idle(&mut program);
    let Value::Function(rows) = out.value().expect("all cell writers are complete") else {
        panic!("the sink holds rows");
    };
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].output, Value::int(3));
}

/// A tuple cell splits like a record cell: each position is a key of the cell's store.
#[test]
fn tuple_cell_sibling_writes_use_disjoint_commit_keys() {
    let code = indoc! {r#"
        stock: Cell({Int, Int}) := (1, 2)
        with begin():
            stock.0 += 6
        with begin():
            stock.1 += 7
        final = await_final(stock)
        final.0 * 10 + final.1
    "#};
    assert_eq!(
        writer_footprints(code),
        [
            "[__cell.stock._0]⇒[__cell.stock._0]",
            "[__cell.stock._1]⇒[__cell.stock._1]"
        ]
    );
    check_scalar(code, Value::int(79));
}

#[test]
fn tuple_cell_whole_writes_and_reads_use_one_snapshot() {
    let code = indoc! {r#"
        stock: Cell({Int, Int}) := (3, 7)
        with begin():
            stock := (4, 6)
        observed = with begin():
            stock
        final = await_final(stock)
        (observed.0 + observed.1) * 100 + final.0 * 10 + final.1
    "#};
    assert_eq!(
        writer_footprints(code),
        [
            "[]⇒[__cell.stock._0,__cell.stock._1]",
            "[__cell.stock._0,__cell.stock._1]⇒[]"
        ]
    );
    check_scalar(code, Value::int(1046));
}

pub(super) fn planned_entry_accesses(code: &str) -> Vec<Option<Type>> {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };
    fn collect(expr: &Expr, plans: &mut Vec<Option<Type>>) {
        if let TypedExprNode::Transact { writers, .. } = &expr.node {
            plans.extend(writers.iter().map(|writer| {
                let ty = writer.body.ty.codomain()?;
                let Type::Record(fields) = ty.peel_refinements() else {
                    return None;
                };
                fields
                    .iter()
                    .find(|(label, _)| label == cambra::ccl::F_ENTRY_ACCESSES)
                    .map(|(_, ty)| ty.clone())
            }));
        }
        expr.walk_children(|child| collect(child, plans));
    }
    let planned =
        compile_to(&LoadedProgram::test(code), Phase::Planning).expect("plan transactions");
    let mut plans = Vec::new();
    collect(&planned, &mut plans);
    plans
}

/// The roots each writer of `code` delivers as shared roots read at points (`point_reads`), as
/// runtime keys, in writer order.
pub(super) fn planned_point_reads(code: &str) -> Vec<Vec<String>> {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };
    fn collect(expr: &Expr, reads: &mut Vec<Vec<String>>) {
        if let TypedExprNode::Transact { writers, .. } = &expr.node {
            reads.extend(writers.iter().map(|writer| {
                writer
                    .point_reads
                    .iter()
                    .map(|label| label.runtime_key().to_string())
                    .collect()
            }));
        }
        expr.walk_children(|child| collect(child, reads));
    }
    let planned =
        compile_to(&LoadedProgram::test(code), Phase::Planning).expect("plan transactions");
    let mut reads = Vec::new();
    collect(&planned, &mut reads);
    reads
}

/// The observations of `map` on the `access` side of a plan: the number the decision evaluates
/// and the number fed where the block evaluates their keys, each a `fired`/`idle` tap.
pub(super) fn planned_observations(
    plan: Option<&Type>,
    access: &str,
    map: &str,
) -> Option<(usize, usize)> {
    let Type::Record(fields) = plan? else {
        panic!("entry accesses form a record")
    };
    let (_, ty) = fields
        .iter()
        .find(|(label, _)| label.runtime_key() == access)?;
    let Type::Record(maps) = ty else {
        panic!("maps form a record")
    };
    let (_, ty) = maps.iter().find(|(label, _)| label.runtime_key() == map)?;
    match ty {
        Type::Base(BaseType::Unit) => Some((0, 0)),
        Type::Tuple(keys) => {
            let fed = keys
                .iter()
                .filter(|key| matches!(key, Type::Variant(..)))
                .count();
            Some((keys.len() - fed, fed))
        }
        _ => panic!("entry keys form a tuple"),
    }
}

pub(super) fn planned_map_entries(plan: Option<&Type>, access: &str, map: &str) -> Option<usize> {
    let Type::Record(fields) = plan? else {
        panic!("entry accesses form a record")
    };
    let (_, ty) = fields
        .iter()
        .find(|(label, _)| label.runtime_key() == access)?;
    let Type::Record(maps) = ty else {
        panic!("maps form a record")
    };
    let (_, ty) = maps.iter().find(|(label, _)| label.runtime_key() == map)?;
    match ty {
        Type::Base(BaseType::Unit) => Some(0),
        Type::Tuple(keys) => Some(keys.len()),
        _ => panic!("entry keys form a tuple"),
    }
}

#[test]
fn literal_entry_commit_regions_reach_the_planned_writers() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 10)]))
        with begin():
            stock[1] := 11
        with begin():
            stock[2] := 22
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert_eq!(planned_map_entries(plan, "reads", "stock"), Some(0));
        assert_eq!(planned_map_entries(plan, "writes", "stock"), Some(1));
    }
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 10), (1, 11), (2, 22)]
    );
}

/// Entry planning follows a copy of a map's read as inference does.
#[test]
fn a_copied_map_read_plans_its_entry_reads() {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(3, 20)]))
        count: Cell(Int) := 0
        for key in [3]:
            with begin():
                copy = stock
                count := count + or_zero(copy[key])
        await_final(count)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "stock"),
        Some(1)
    );
    check_scalar(code, Value::int(20));
}

#[rstest]
#[case::literal("or_zero(stock[3])", true)]
#[case::symbolic("or_zero(stock[key])", true)]
#[case::whole("sum(stock)", false)]
fn map_entry_commit_reads(#[case] read: &str, #[case] is_entry: bool) {
    let code = formatdoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := empty_map()
        count: Cell(Int) := 0
        for key in [3]:
            with begin():
                count := count + {read}
        await_final(count)
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "stock"),
        is_entry.then_some(1)
    );
    check_scalar(&code, Value::int(0));
}

#[rstest]
#[timeout(Duration::from_secs(20))]
#[case::arithmetic("request.sku + 2", [(1, 21), (2, 1), (3, 20)])]
#[case::projection("request.sku", [(1, 1), (2, 1), (3, 20)])]
fn a_computed_entry_commit_uses_the_write_and_read_keys(
    #[case] key: &str,
    #[case] expected: [(i64, i64); 3],
) {
    let code = formatdoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(3, 20)]))
        for request in [(sku=1,), (sku=2,)]:
            with begin():
                stock[request.sku] := 1 + or_zero(stock[{key}])
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "stock"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "stock"),
        Some(1)
    );
    assert_eq!(map_entries_int(&final_mut_var_value(&code)), expected);
}

#[test]
fn a_projected_map_write_captures_the_key_of_the_split_field() {
    let code = indoc! {r#"
        state: Cell({stock: Map(Int, Int), count: Int}) := (stock=empty_map(), count=0)
        for key in [1, 2]:
            with begin():
                state.stock[key + 1] := key
                state.count += 1
        await_final(state).stock
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert!(
        plans[0].is_some(),
        "the split map field has evaluated entry accesses"
    );
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(2, 1), (3, 2)]
    );
}

// ---------------------------------------------------------------------------
// Entry removal: `c.remove(k)`
//
// A removal is a write of the entry `c[k]` that leaves it absent (`docs/chl-spec.md`,
// "Projected writes"). Its footprint and its commit are entry-level, as `c[k] := v`'s are.
// ---------------------------------------------------------------------------

/// A removal drops a present key and leaves the map unchanged at an absent one.
#[rstest]
#[case::present("m.remove(1)", &[(0, 0), (2, 2)])]
#[case::absent("m.remove(7)", &[(0, 0), (1, 1), (2, 2)])]
#[case::both("m.remove(1)\n    m.remove(7)", &[(0, 0), (2, 2)])]
fn a_removal_drops_the_entry_it_names(#[case] removal: &str, #[case] expected: &[(i64, i64)]) {
    let code = formatdoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 0), (1, 1), (2, 2)]))
        with begin():
            {removal}
        await_final(m)
    "#};
    assert_eq!(map_entries_int(&final_mut_var_value(&code)), expected);
}

/// A read after a removal in the same block sees the entry absent, and a write after it adds
/// the entry again.
#[test]
fn a_read_after_a_removal_sees_it_and_a_write_after_it_adds_the_entry_again() {
    let code = indoc! {r#"
        def or_neg(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: -1
        gone: Feed(_)
        back: Feed(_)
        m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        with begin():
            m.remove(1)
            gone << or_neg(m[1])
        with begin():
            m.remove(2)
            m[2] := 7
            back << or_neg(m[2])
        (sum(gone), sum(back), await_final(m))
    "#};
    let Tile::Record { fields, .. } = run_pipeline(code) else {
        panic!("expected a record of the three reads")
    };
    assert_eq!(
        fields.get("_0"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![-1])))
    );
    assert_eq!(
        fields.get("_1"),
        Some(&Tile::Scalar(ColumnValue::ints(vec![7])))
    );
}

/// A block's value can match on an entry the block has just written.
#[test]
fn a_block_valued_by_a_match_on_an_entry_it_wrote() {
    let value = run_pipeline(indoc! {r#"
        def or_neg(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: -1
        m: Cell(Map(Int, Int)) := box(map([(1, 10)]))
        v = with begin():
            m[1] := 3
            or_neg(m[1])
        v
    "#});
    assert_eq!(value, Tile::Scalar(ColumnValue::ints(vec![3])));
}

/// A removal under a guard happens on the iterations whose guard holds.
#[test]
fn a_removal_under_a_guard_fires_where_the_guard_holds() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20), (3, 30)]))
        for k in [1, 2, 3]:
            with begin():
                if k != 2:
                    m.remove(k)
                else:
                    m[k] := 0
        await_final(m)
    "#};
    assert_eq!(map_entries_int(&final_mut_var_value(code)), [(2, 0)]);
}

/// A set's element is removed as a map's entry is.
#[test]
fn a_removal_drops_a_set_element() {
    let code = indoc! {r#"
        s: Cell(Set(Int)) := box(set([1, 2, 3]))
        with begin():
            s.remove(2)
            s.remove(9)
        await_final(s)
    "#};
    let Value::Function(bindings) = final_mut_var_value(code) else {
        panic!("expected a set value")
    };
    let mut keys: Vec<i64> = bindings
        .into_iter()
        .map(|b| match b.input {
            Value::Int(k) => k.to_i64().unwrap(),
            other => panic!("expected an Int element, got {other:?}"),
        })
        .collect();
    keys.sort();
    assert_eq!(keys, [1, 3]);
}

/// A removal through a field, through a borrowed parameter that a helper removes from, and
/// through a reference.
#[rstest]
#[case::field(indoc! {r#"
    r: Cell({items: Map(Int, Int), count: Int}) := (items=box(map([(1, 1), (2, 2)])), count=2)
    with begin():
        r.items.remove(1)
        r.count -= 1
    await_final(r).items
"#})]
#[case::borrowed_parameter(indoc! {r#"
    def drop(c: Mut(Map(Int, Int)), k: Int):
        c.remove(k)
    r: Cell({items: Map(Int, Int), count: Int}) := (items=box(map([(1, 1), (2, 2)])), count=2)
    with begin():
        drop(&r.items, 1)
        r.count -= 1
    await_final(r).items
"#})]
#[case::reference(indoc! {r#"
    def drop(r: Ref(Map(Int, Int)), k: Int):
        (*r).remove(k)
    m: Cell(Map(Int, Int)) := box(map([(1, 1), (2, 2)]))
    with begin():
        drop(ref(m), 1)
    await_final(m)
"#})]
fn a_removal_reaches_its_entry_through_a_path(#[case] code: &str) {
    assert_eq!(map_entries_int(&final_mut_var_value(code)), [(2, 2)]);
}

/// A local mutable map removes entries outside a transaction: in sequence and as a loop
/// accumulator.
#[rstest]
#[case::sequential(indoc! {r#"
    m: Mut(Map(Int, Int)) := box(map([(1, 10), (2, 20), (3, 30)]))
    m.remove(2)
    m[4] := 40
    m
"#}, &[(1, 10), (3, 30), (4, 40)])]
#[case::accumulator(indoc! {r#"
    m: Mut(Map(Int, Int)) := box(map([(1, 10), (2, 20), (3, 30)]))
    for k in [1, 3, 5]:
        m.remove(k)
    m
"#}, &[(2, 20)])]
fn a_local_map_removes_entries(#[case] code: &str, #[case] expected: &[(i64, i64)]) {
    assert_eq!(map_entries_int(&final_mut_var_value(code)), expected);
}

/// Two sites remove and write different keys of one map concurrently, and every edit lands.
/// Each writer's footprint is the entry it names, so neither reads the whole map.
#[test]
fn removals_from_two_sites_at_distinct_keys_both_land() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]))
        for x in [1, 2]:
            with begin():
                m.remove(x)
        for y in [3, 4]:
            with begin():
                m.remove(y)
                m[y + 10] := y
        await_final(m)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert_eq!(planned_map_entries(plan, "reads", "m"), Some(0));
    }
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "m"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plans[1].as_ref(), "writes", "m"),
        Some(2)
    );
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 0), (13, 3), (14, 4)]
    );
}

/// A removal changes a collection's keys, which only a `Map`'s or a `Set`'s type leaves open.
#[test]
fn a_removal_from_a_collection_with_fixed_keys_is_rejected() {
    check_compile_error(
        indoc! {r#"
            a: Cell(Array(2, Int)) := [1, 2]
            with begin():
                a.remove(0)
            await_final(a)
        "#},
        "`a.remove(k)` removes an entry from a `Map` or a `Set`",
    );
}

/// A removal through an entry spells that entry with `!`, as any write through one does.
#[test]
fn a_removal_through_an_entry_needs_its_presence_spelled() {
    check_compile_error(
        indoc! {r#"
            m: Cell(Map(Int, Map(Int, Int))) := box(map([(1, box(map([(2, 3)])))]))
            with begin():
                m[1].remove(2)
            await_final(m)
        "#},
        "an index is an `Option`, so a write through its entry is written with `!`",
    );
}

/// A guarded write with a partial key is a blind edit of a projected root, so it needs no
/// candidate, and the decision never evaluates its key. The map keeps an empty read plan.
///
/// The decision depends on no snapshot entry of `stock`. The guard `divisor > 0` reads only the
/// loop's item. Each arm's key (`10 // divisor`, `1`) and value (`9`, `8`) read only the item
/// and literals. Each write leaves the decision as an edit, an index and a replacement, fed
/// under its arm's path, and the store applies the edit to the entry as it stands at the commit.
/// No term of the decision reads `stock`, so a commit to any entry after the snapshot changes
/// none of the decision's values: the decision computed at that commit's state is the same. The
/// empty read plan therefore validates every dependency, and serial order decides which of two
/// writes of one entry stands.
#[test]
fn a_guarded_entry_write_with_a_partial_key_plans_no_candidates() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 7)]))
        for divisor in [0, 2]:
            with begin():
                if divisor > 0:
                    stock[10 // divisor] := 9
                else:
                    stock[1] := 8
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        Some((0, 0))
    );
    assert_eq!(
        planned_observations(plans[0].as_ref(), "writes", "stock"),
        None
    );
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 7), (1, 8), (5, 9)]
    );
}

/// Each shape of block plans its entry reads wherever a keyed lookup stands: a key the decision
/// can evaluate is observed there, and any other key where the block evaluates it, under that
/// statement's path. A write on the statement spine plans its candidate, and a guarded write is a
/// blind edit with none.
#[rstest]
#[case::write_under_if(
    indoc! {r#"
        old = or_zero(stock[k])
        if k > 1:
            stock[k] := k
        total += k - old
    "#},
    Some((1, 0)),
    None,
    "[1: 10, 2: 2, 3: 3]",
    -24
)]
#[case::write_under_if_else(
    indoc! {r#"
        old = or_zero(stock[k])
        if k > 1:
            stock[k] := k
        else:
            stock[k] := 0
        total += k - old
    "#},
    Some((1, 0)),
    None,
    "[1: 0, 2: 2, 3: 3]",
    -24
)]
#[case::read_under_if(
    indoc! {r#"
        if k > 1:
            total += or_zero(stock[k])
        stock[k] := k
    "#},
    Some((1, 0)),
    Some((1, 0)),
    "[1: 1, 2: 2, 3: 3]",
    20
)]
#[case::write_in_match_arms(
    indoc! {r#"
        match stock[k]:
            case Option::some(v):
                stock[k] := v + k
            case Option::none:
                stock[k] := k
        total += 1
    "#},
    Some((1, 0)),
    None,
    "[1: 11, 2: 22, 3: 3]",
    3
)]
#[case::key_computed_in_a_branch(
    indoc! {r#"
        if k > 1:
            j = k - 1
            total += or_zero(stock[j])
            stock[j] := 0
    "#},
    Some((0, 1)),
    None,
    "[1: 0, 2: 0]",
    30
)]
#[case::conditionally_used_lookup(
    indoc! {r#"
        if k > 1:
            j = 2 // (k - 1)
            old = or_zero(stock[j])
            next = old + 1
            if j > 1:
                stock[j] := next
            else:
                stock.remove(j)
    "#},
    Some((0, 1)),
    None,
    "[2: 21]",
    0
)]
#[case::key_read_from_an_entry(
    indoc! {r#"
        j = or_zero(stock[k])
        if j > 15:
            total += or_zero(stock[j // 10])
    "#},
    Some((1, 1)),
    None,
    "[1: 10, 2: 20]",
    20
)]
// A name every arm of a total case evaluates is evaluated on every path, so the decision
// evaluates its key once.
#[case::key_named_in_every_arm(
    indoc! {r#"
        j = k * 2
        if k > 1:
            total += or_zero(stock[j])
        else:
            total += or_zero(stock[j]) + 1
    "#},
    Some((1, 0)),
    None,
    "[1: 10, 2: 20]",
    21
)]
// A lookup is one occurrence in one arm, so each arm's lookup is observed where that arm
// evaluates it.
#[case::lookup_in_each_arm(
    indoc! {r#"
        if k > 1:
            total += or_zero(stock[k - 1])
        else:
            total += or_zero(stock[k + 1])
    "#},
    Some((0, 2)),
    None,
    "[1: 10, 2: 20]",
    50
)]
fn entry_accesses_are_planned_wherever_they_stand(
    #[case] block: &str,
    #[case] reads: Option<(usize, usize)>,
    #[case] writes: Option<(usize, usize)>,
    #[case] stock: &str,
    #[case] total: i64,
) {
    let mut code = String::from(indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        total: Cell(Int) := 0
        for k in [1, 2, 3]:
            with begin():
    "#});
    for line in block.lines() {
        code.push_str("        ");
        code.push_str(line);
        code.push('\n');
    }
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        reads
    );
    assert_eq!(
        planned_observations(plans[0].as_ref(), "writes", "stock"),
        writes
    );
    let entries = map_entries_int(&final_mut_var_value(&format!("{code}await_final(stock)\n")));
    let rendered = format!(
        "[{}]",
        entries
            .iter()
            .map(|(k, v)| format!("{k}: {v}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    assert_eq!(rendered, stock);
    check_scalar(&format!("{code}await_final(total)\n"), Value::int(total));
}

/// The match tests the entry before it reads the payload under an aggregate. The guard and
/// the projection of the payload select the same entry.
#[test]
fn a_branch_local_entry_supplies_an_aggregate() {
    let code = indoc! {r#"
        groups: Cell(Map(Int, Map(Int, Int))) := box(map([(1, box(map([(2, 30)]))) for u in [()]]))
        total: Cell(Int) := 0
        for k in [0, 1, 2]:
            with begin():
                if k > 0:
                    j = 2 // k
                    match groups[j]:
                        case Option::some(group):
                            total += sum([v for v in values(group)])
                        case Option::none:
                            total += 1
        await_final(total)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "groups"),
        Some((0, 1))
    );
    check_scalar(code, Value::int(31));
}

/// The calls also carry an access to an unspecified entry of each map. Renaming the
/// computed keys when flattening must leave those additional accesses intact.
#[test]
fn flattening_an_inlined_call_preserves_unspecified_entry_reads() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        sold: Cell(Map(Int, Int)) := box(map([(1, 3)]))
        total: Cell(Int) := 0
        def add(have: Mut(Map(Int, Int)), gone: Mut(Map(Int, Int)), k: Int):
            j = k + 1
            total += have[j].unwrap_or(0) - gone[j].unwrap_or(0)
        for k in [0]:
            with begin():
                add(&stock, &sold, k)
                add(&stock, &sold, k + 1)
        await_final(total)
    "#};
    let plans = planned_entry_accesses(code);
    for map in ["stock", "sold"] {
        assert_eq!(planned_observations(plans[0].as_ref(), "reads", map), None);
    }
    check_scalar(code, Value::int(27));
}

/// A map keyed by a recursive nominal type is refused, so entry-access planning never meets a
/// nominal type inside its own representation (`is_entry_key` answers `false` there).
#[test]
fn a_recursive_nominal_key_is_refused() {
    let code = indoc! {r#"
        type Path:
            end
            step(String, Path)
        instance Equatable(Path, Path)
        stock: Cell(Map(Path, Int)) := empty_map()
        for k in [1, 2]:
            with begin():
                stock[Path::end] := k
        sum(values(await_final(stock)))
    "#};
    let Err(errors) = cambra::ccl::context::compile_to(
        &LoadedProgram::test(code),
        cambra::ccl::context::Phase::Planning,
    ) else {
        panic!("a recursive nominal key compiles");
    };
    assert!(
        format!("{errors:?}").contains("a recursive nominal type is not supported yet"),
        "{errors:?}"
    );
}

/// A key of a composite type is an entry key: a tuple or a record built in place, and a nominal
/// type over one. Each is observed where its lookup evaluates it.
#[rstest]
#[case::tuple("Map({Int, String}, Int)", "(k, \"x\")", "", (0, 1))]
#[case::record("Map({id: Int, tag: String}, Int)", "(id=k, tag=\"x\")", "", (0, 1))]
#[case::nominal(
    "Map(Sku, Int)",
    "Sku::new(k)",
    "type Sku = Int\ninstance Equatable(Sku, Sku)\n",
    (1, 0)
)]
fn a_composite_entry_key_plans_entry_accesses(
    #[case] map: &str,
    #[case] key: &str,
    #[case] decls: &str,
    #[case] reads: (usize, usize),
) {
    let code = formatdoc! {r#"
        {decls}def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell({map}) := empty_map()
        for k in [1, 2, 1]:
            with begin():
                stock[{key}] := or_zero(stock[{key}]) + 10
        sum(values(await_final(stock)))
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        Some(reads)
    );
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "stock"),
        Some(1)
    );
    check_scalar(&code, Value::int(30));
}

/// A block that writes through `m[k]!` plans one observation of the entry at `𝑘`, the `match`'s.
/// The checked read that lowering binds beside such a write (`lower_place_write`) types its result
/// `{𝑉 | (snapshot, 𝑘) ▷ lookup? ▷ ctor_is(Option::some) and __elem ≡ …}`. The selection walk reads
/// that lookup like a membership proposition and selects no snapshot for it
/// (`type_mentions` in `src/ccl/mut_read/selections.rs`).
#[rstest]
#[case::bound_key("k")]
#[case::computed_key("k + 1")]
fn a_write_through_an_entry_plans_its_entry(#[case] key: &str) {
    let code = formatdoc! {r#"
        orders: Cell(Map(Int, Set(Int))) := empty_map()
        for e in [(1, 10), (2, 20), (1, 30)]:
            k = e.0
            with begin():
                match orders[{key}]:
                    case Option::some(s):
                        orders[{key}]![e.1] := ()
                    case Option::none:
                        orders[{key}] := box(set([e.1 for u in [()]]))
        sum([1 for s in values(await_final(orders)) for x in s])
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "orders"),
        Some((1, 0))
    );
    check_scalar(&code, Value::int(3));
}

/// Two loops of transactions in a write skew through keys computed in branches. Each pair of
/// entries `2𝑖` and `2𝑖 + 1` has one writer per loop, whose guard reads the other's entry and
/// whose write is guarded. Serially exactly one of the two writes, so each pair sums to 1. The
/// guard's lookup observes its entry where the branch evaluates it, and the guarded write is a
/// blind edit with no candidate.
/// The commit engine's `fed_entry_observations_validate_only_where_they_fired` pins the
/// validation of such observations against a commit after the snapshot.
#[rstest]
#[case::direct("stock")]
#[case::helper("read()")]
fn entry_commits_refuse_write_skew_through_keys_computed_in_branches(#[case] map: &str) {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := empty_map()
        def read() => Map(Int, Int) requires Transaction:
            stock
        for x in [1, 2, 3, 4, 5]:
            with begin():
                if x > 0:
                    even = x * 2
                    if or_zero(MAP[even + 1]) == 0:
                        stock[even] := 1
        for y in [1, 2, 3, 4, 5]:
            with begin():
                if y > 0:
                    odd = y * 2 + 1
                    if or_zero(MAP[odd - 1]) == 0:
                        stock[odd] := 1
        await_final(stock)
    "#}
    .replace("MAP", map);
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert_eq!(planned_observations(plan, "reads", "stock"), Some((0, 1)));
        assert_eq!(planned_observations(plan, "writes", "stock"), None);
    }
    let entries = map_entries_int(&final_mut_var_value(&code));
    for i in 1..=5 {
        let at = |k: i64| entries.iter().find(|(e, _)| *e == k).map_or(0, |(_, v)| *v);
        assert_eq!(
            at(2 * i) + at(2 * i + 1),
            1,
            "exactly one write of the pair at {}: {entries:?}",
            2 * i
        );
    }
}

/// The lookup is conditional even when a preceding edit supplies the key's new value.
/// Resolving the lookup must leave the division under its guard.
#[rstest]
#[case::snapshot("", 10)]
#[case::after_an_edit("stock[5] := 7", 8)]
fn a_guarded_lookup_can_keep_whole_map_validation(#[case] edit: &str, #[case] expected: i64) {
    let code = formatdoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(5, 9)]))
        count: Cell(Int) := 0
        for divisor in [0, 2]:
            with begin():
                {edit}
                count := count + (or_zero(stock[10 // divisor]) if divisor > 0 else 1)
        await_final(count)
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        None
    );
    check_scalar(&code, Value::int(expected));
}

#[test]
fn a_computed_entry_commit_evaluates_its_key_once() {
    let code = indoc! {r#"
        def next_key(calls: Mut(Int)) => Int:
            calls += 1
            calls
        calls: Cell(Int) := 0
        stock: Cell(Map(Int, Int)) := empty_map()
        with begin():
            stock[next_key(&calls)] := 10
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "stock"),
        Some(1)
    );
    assert_eq!(map_entries_int(&final_mut_var_value(code)), [(1, 10)]);
}

/// Two transactions that each read the entry the other writes, from one snapshot, are a write
/// skew: entry validation sends the later one back, and its retry sees the earlier one's write.
#[test]
fn entry_commits_refuse_write_skew_across_entries() {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(1, 0), (2, 0)]))
        with begin():
            if or_zero(stock[1]) == 0:
                stock[2] := 1
        with begin():
            if or_zero(stock[2]) == 0:
                stock[1] := 1
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert_eq!(planned_map_entries(plan, "reads", "stock"), Some(1));
        assert_eq!(planned_map_entries(plan, "writes", "stock"), Some(1));
    }
    let entries = map_entries_int(&final_mut_var_value(code));
    assert!(
        entries == [(1, 0), (2, 1)] || entries == [(1, 1), (2, 0)],
        "exactly one transaction writes: {entries:?}"
    );
}

/// A write skew through computed read keys: each lookup key is the term `idx + 0`, so a wrong key
/// capture reads another entry and commits an outcome no serial order gives. Serially either the
/// first transaction writes `stock[1]` and the second reads 99 (`seen == 119`), or the second runs
/// first, moves `idx`, and the first transaction's guard fails (`seen == 30`, `stock[1] == 10`).
/// The result is
/// `seen * 1000` plus the sum of the map, 119149 or 30060.
#[test]
fn entry_commits_refuse_write_skew_through_computed_keys() {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20), (3, 30)]))
        idx: Cell(Int) := 1
        seen: Cell(Int) := 0
        with begin():
            if idx == 1:
                stock[1] := 99
        for key in [1]:
            with begin():
                a = or_zero(stock[idx + 0])
                idx := idx + key
                seen := a + or_zero(stock[idx + 0])
        await_final(seen) * 1000 + sum(await_final(stock))
    "#};
    let outcome = cambra::interpreter::tile_operators::scalar_tile_to_column_value(run_program(
        &LoadedProgram::test(code),
    ))
    .as_single()
    .unwrap();
    assert!(
        outcome == Value::int(119_149) || outcome == Value::int(30_060),
        "no serial order gives {outcome:?}"
    );
}

/// Entry commits are planned for a map keyed by `Int`, `String` or `Bool`. An array cell
/// validates and commits whole, even where its writers name disjoint positions.
#[test]
fn an_array_cell_commits_whole() {
    let code = indoc! {r#"
        stock: Cell(Array(2, Int)) := [1, 2]
        with begin():
            stock[0] := 7
        with begin():
            stock[1] := 9
        await_final(stock)
    "#};
    assert_eq!(planned_entry_accesses(code), [None, None]);
    assert_eq!(
        index_int_entries(final_mut_var_value(code)),
        [(0, 7), (1, 9)]
    );
}

// ---------------------------------------------------------------------------
// A loop in a transaction
//
// A `for` loop in a `with begin():` block is an induction loop over the transaction-local
// value of each cell it writes, in its source's key order, and the block commits once
// (`src/ccl/design/mutability.md`, "A loop in a transaction"). A cell a loop writes commits
// whole: its footprint is the whole cell.
// ---------------------------------------------------------------------------

/// A loop over a literal writes each item's entry, beside the entries the map held.
#[test]
fn a_loop_in_a_block_writes_an_entry_per_item() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 5)]))
        with begin():
            for k in [1, 2, 3]:
                m[k] := k * 10
        await_final(m)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 5), (1, 10), (2, 20), (3, 30)]
    );
}

/// A loop accumulates into a scalar cell: each iteration reads the previous one's write.
#[test]
fn a_loop_in_a_block_accumulates_into_a_cell() {
    check_scalar(
        indoc! {r#"
            x: Cell(Int) := 0
            for i in [1, 2]:
                with begin():
                    for j in [1, 2]:
                        x := x * 10 + j
            await_final(x)
        "#},
        Value::int(1212),
    );
}

/// Each planned writer's read keys and write keys, nested writers included.
fn planned_footprints(code: &str) -> Vec<(Vec<String>, Vec<String>)> {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };
    fn collect(expr: &Expr, out: &mut Vec<(Vec<String>, Vec<String>)>) {
        if let TypedExprNode::Transact { writers, .. } = &expr.node {
            let names = |keys: &[cambra::ccl::Name]| keys.iter().map(|k| k.to_string()).collect();
            out.extend(
                writers
                    .iter()
                    .map(|w| (names(&w.read_keys), names(&w.write_keys))),
            );
        }
        expr.walk_children(|child| collect(child, out));
    }
    let planned =
        compile_to(&LoadedProgram::test(code), Phase::Planning).expect("plan transactions");
    let mut out = Vec::new();
    collect(&planned, &mut out);
    out
}

/// A cell a loop writes commits per entry: the loop's assignments ride the decision as edits,
/// and the loop folds no recurrence. A block that only assigns the cell's entries reads none of
/// it, so its writer takes no snapshot of the cell, and validation reads none of its entries.
#[test]
fn a_cell_a_loop_writes_commits_per_entry() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1, 2]:
            with begin():
                for k in [0, 10]:
                    m[k + x] := x
        await_final(m)
    "#};
    assert_eq!(
        planned_footprints(code),
        [(vec![], vec!["m".to_string()])],
        "one writer, which writes `m` and reads nothing of it"
    );
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(1, 1), (2, 2), (11, 1), (12, 2)]
    );
}

/// A block that reads an entry of the cell a loop in it assigns observes the entry it reads and
/// none of the loop's: the loop's assignments replace their entries without reading them.
#[test]
fn a_loop_writing_a_cell_the_block_reads_observes_only_the_read_entries() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 5)]))
        for x in [1, 2]:
            with begin():
                base = m[0].unwrap_or(0)
                for k in [0, 10]:
                    m[k + x] := base + x
        await_final(m)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1, "the loop folds no recurrence of its own");
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "m"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "m"),
        Some(0)
    );
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 5), (1, 6), (2, 7), (11, 6), (12, 7)]
    );
}

/// A loop that reads the cell it writes folds it as an accumulator, and the cell commits
/// whole: the loop's reads see its earlier writes, which no edit gives a value.
#[test]
fn a_cell_a_loop_reads_and_writes_commits_whole() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(0, 1)]))
        with begin():
            for k in [1, 2]:
                m[k] := m[k - 1].unwrap_or(0) + 1
        await_final(m)
    "#};
    assert_eq!(planned_entry_accesses(code), [None, None]);
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 1), (1, 2), (2, 3)]
    );
}

/// A loop runs over a list read from a cell's entry at the block's snapshot.
#[test]
fn a_loop_in_a_block_runs_over_a_list_read_from_a_cell() {
    let code = indoc! {r#"
        lists: Cell(Map(Int, List(Int))) := box(map([(1, box([4, 5, 6]))]))
        seen: Cell(Map(Int, Int)) := empty_map()
        with begin():
            for x in lists[1].unwrap_or(box([])):
                seen[x] := x + 1
        await_final(seen)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(4, 5), (5, 6), (6, 7)]
    );
}

/// Loops write and remove entries keyed by a tuple. Each value encodes its key, so the sum
/// names the entries left: `(3, 8)`, `(4, 9)` and `(5, 9)`.
#[test]
fn a_loop_in_a_block_writes_and_removes_tuple_keys() {
    check_scalar(
        indoc! {r#"
            index: Cell(Map({Int, Int}, Int)) := box(map([((1, 7), 17), ((2, 7), 27), ((3, 8), 38)]))
            with begin():
                for i in [1, 2]:
                    index.remove((i, 7))
                for i in [4, 5]:
                    index[(i, 9)] := i * 10 + 9
            sum(await_final(index))
        "#},
        Value::int(38 + 49 + 59),
    );
}

/// A statement after a loop reads the loop's writes: the map is `{1: 100, 2: 200}`.
#[test]
fn a_read_after_a_loop_sees_its_writes() {
    check_scalar(
        indoc! {r#"
            m: Cell(Map(Int, Int)) := box(map([(1, 1)]))
            out: Cell(Int) := 0
            with begin():
                for k in [1, 2]:
                    m[k] := k * 100
                out := sum(m) + m[2].unwrap_or(0)
            await_final(out)
        "#},
        Value::int(500),
    );
}

/// A read in a loop sees the statements before the loop and the earlier iterations: key 1
/// goes 5, 15, 25, key 2 goes 1, 11, and key 3 is written once. A read of a cell the loop
/// does not write reads the block's snapshot.
#[rstest]
#[case::own_writes(indoc! {r#"
    m: Cell(Map(Int, Int)) := box(map([(1, 5)]))
    with begin():
        m[2] := 1
        for k in [1, 2, 3, 1]:
            m[k] := m[k].unwrap_or(0) + 10
    await_final(m)
"#}, &[(1, 25), (2, 11), (3, 10)])]
#[case::another_cell(indoc! {r#"
    prices: Cell(Map(Int, Int)) := box(map([(1, 5), (2, 7)]))
    m: Cell(Map(Int, Int)) := empty_map()
    with begin():
        for k in [1, 2, 3]:
            m[k] := prices[k].unwrap_or(0)
    await_final(m)
"#}, &[(1, 5), (2, 7), (3, 0)])]
fn a_read_in_a_loop_sees_earlier_writes(#[case] code: &str, #[case] expected: &[(i64, i64)]) {
    assert_eq!(map_entries_int(&final_mut_var_value(code)), expected);
}

/// Iterations run in the source's key order, so the last write of a key is the one left.
#[test]
fn a_loop_writing_a_key_twice_leaves_the_later_write() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        with begin():
            for (k, v) in [(1, 10), (2, 20), (1, 30)]:
                m[k] := v
        await_final(m)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(1, 30), (2, 20)]
    );
}

/// A loop under `if` runs in the transactions whose guard holds.
#[test]
fn a_loop_under_a_guard_runs_where_the_guard_holds() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1, 2]:
            with begin():
                if x == 2:
                    for k in [0, 1]:
                        m[k + x] := x * 100
                else:
                    m[0] := x
        await_final(m)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(0, 1), (2, 200), (3, 200)]
    );
}

/// A loop in a helper the block calls writes the cell the helper captures, and the place a
/// borrowed parameter names.
#[rstest]
#[case::captured_cell(indoc! {r#"
    m: Cell(Map(Int, Int)) := empty_map()
    def add_all(ks: List(Int)):
        for k in ks:
            m[k] := k * 2
    with begin():
        add_all(box([1, 2]))
    await_final(m)
"#})]
#[case::borrowed_parameter(indoc! {r#"
    m: Cell(Map(Int, Int)) := empty_map()
    def add_all(acc: Mut(Map(Int, Int)), ks: List(Int)):
        for k in ks:
            acc[k] := k * 2
    with begin():
        add_all(&m, box([1, 2]))
    await_final(m)
"#})]
fn a_loop_in_a_helper_writes_the_cell_it_reaches(#[case] code: &str) {
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(1, 2), (2, 4)]
    );
}

/// An exception escaping the block after a loop discards the loop's writes and its feeds. The
/// second transaction raises: only `x == 1` commits, writing keys 1 and 11 and feeding 1 and
/// 11.
#[test]
fn an_abort_after_a_loop_discards_its_writes() {
    check_scalar(
        indoc! {r#"
            out: Feed(_)
            m: Cell(Map(Int, Int)) := box(map([(0, 100)]))
            for x in [1, 2]:
                try:
                    with begin():
                        for k in [0, 10]:
                            m[k + x] := x
                            out << k + x
                        if x == 2:
                            raise x
                except Int:
                    pass
            sum(out) * 1000 + sum(await_final(m))
        "#},
        Value::int(12 * 1000 + 102),
    );
}

/// Two sources run blocks whose loops write one map. Each block commits whole, so a
/// conflicting commit retries against the other's writes, and every write lands.
#[test]
fn loops_from_two_sources_write_one_map() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1, 2]:
            with begin():
                for k in [0, 10]:
                    m[k + x] := x
        for y in [3]:
            with begin():
                for k in [0, 1]:
                    m[k + y] := y * 100
        await_final(m)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(1, 1), (2, 2), (3, 300), (4, 300), (11, 1), (12, 2)]
    );
}

/// A feed in a loop sends one value per iteration when the block commits.
#[test]
fn a_feed_in_a_loop_sends_each_iteration() {
    check_scalar(
        indoc! {r#"
            out: Feed(_)
            m: Cell(Map(Int, Int)) := empty_map()
            with begin():
                for k in [1, 2, 3]:
                    m[k] := k
                    out << k * 10
            sum(out) * 1000 + sum(await_final(m))
        "#},
        Value::int(60 * 1000 + 6),
    );
}

/// A loop nested in a loop in a block writes an entry per pair of items.
#[test]
fn nested_loops_in_a_block_write_an_entry_per_pair() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        with begin():
            for a in [1, 2]:
                for b in [10, 20]:
                    m[a + b] := a
        await_final(m)
    "#};
    assert_eq!(
        map_entries_int(&final_mut_var_value(code)),
        [(11, 1), (12, 2), (21, 1), (22, 2)]
    );
}

/// The carts-by-item index: each update replaces a cart's lines and moves the cart's
/// `(item, cart)` entries in the index to match. The index equals the one computed from
/// scratch from the final carts, `(i, c) ↦ i * 10 + c` for every line `i` of cart `c`. In
/// source order the final carts are `1: [3]`, `2: [2]` and `3: [1, 3]`.
#[test]
fn a_carts_by_item_index_matches_its_computation_from_scratch() {
    let code = indoc! {r#"
        carts: Cell(Map(Int, List(Int))) := empty_map()
        index: Cell(Map({Int, Int}, Int)) := empty_map()
        updates = [(1, box([1, 2])), (2, box([2])), (1, box([3])), (3, box([1, 3]))]
        for (c, new_lines) in updates:
            with begin():
                old_lines = carts[c].unwrap_or(box([]))
                carts[c] := new_lines
                for i in old_lines:
                    index.remove((i, c))
                for i in new_lines:
                    index[(i, c)] := i * 10 + c
        final_carts = await_final(carts)
        scratch: Mut(Map({Int, Int}, Int)) := empty_map()
        for c in [1, 2, 3]:
            for i in final_carts[c].unwrap_or(box([])):
                scratch[(i, c)] := i * 10 + c
        (scratch, await_final(index))
    "#};
    let Tile::Record { fields, .. } = run_pipeline(code) else {
        panic!("expected a pair of maps")
    };
    let entries = |field: &str| {
        let Value::Function(bindings) = tile_value(fields[field].clone()) else {
            panic!("expected a map")
        };
        let int = |v: &Value| match v {
            Value::Int(n) => n.to_i64().unwrap(),
            other => panic!("expected an Int, got {other:?}"),
        };
        let mut out: Vec<((i64, i64), i64)> = bindings
            .iter()
            .map(|entry| {
                let Value::Record(key) = &entry.input else {
                    panic!("expected an (item, cart) key, got {:?}", entry.input)
                };
                ((int(&key["_0"]), int(&key["_1"])), int(&entry.output))
            })
            .collect();
        out.sort();
        out
    };
    let maintained = entries("_1");
    assert_eq!(maintained, entries("_0"));
    assert_eq!(
        maintained,
        [((1, 3), 13), ((2, 2), 22), ((3, 1), 31), ((3, 3), 33)]
    );
}

#[test]
fn direct_path_key() {
    check_scalar(
        indoc! {r#"
        type Sku = Int
        instance Equatable(Sku, Sku)
        m: Cell(Map(Sku, Int)) := empty_map()
        for x in [32]:
            with begin():
                m[Sku::new(1)] := x
        sum(await_final(m))
    "#},
        Value::int(32),
    );
}

#[test]
fn direct_path_compound() {
    check_scalar(
        indoc! {r#"
        v: Cell(Array(2, {count: Int, extra: Int})) := [(count=1, extra=5), (count=2, extra=6)]
        a = 0
        for x in [32]:
            with begin():
                v[a]!.count := x
        sum([r.count for r in await_final(v)])
    "#},
        Value::int(34),
    );
}

#[test]
fn direct_path_array() {
    check_scalar(
        indoc! {r#"
        v: Cell(Array(2, Int)) := [1, 2]
        a = 0
        for x in [32]:
            with begin():
                v[a] := x
        sum(await_final(v))
    "#},
        Value::int(34),
    );
}

#[test]
fn direct_path_nominal() {
    check_scalar(
        indoc! {r#"
        type Price = {amount: Int, tax: Int}
        v: Cell({inner: {price: Price, tax: Int}, extra: Int}) := (inner=(price=Price::new((amount=1, tax=2)), tax=1), extra=0)
        for x in [32]:
            with begin():
                v.inner.price := Price::new((amount=x, tax=3))
        Price::extract(await_final(v).inner.price).amount
    "#},
        Value::int(32),
    );
}

#[test]
fn direct_path_alias() {
    check_scalar(
        indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        m: Cell(Map(Int, Int)) := box(map([(1, 1), (2, 2)]))
        for x in [32]:
            with begin():
                m[1] := x
                m[1] := or_zero(m[1]) + 3
        sum(await_final(m))
    "#},
        Value::int(37),
    );
}

#[test]
fn direct_path_branch() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 1), (2, 2)]))
        for x in [19, 32]:
            with begin():
                if x < 20:
                    m[1] := x
                else:
                    m[2] := x
        sum(await_final(m))
    "#},
        Value::int(51),
    );
}

#[test]
fn direct_path_later_replacement_resets_prior_edits_and_keeps_following_children() {
    check_scalar(
        indoc! {r#"
        v: Cell(Array(2, {count: Int, extra: Int})) := [(count=1, extra=5), (count=2, extra=6)]
        a = 0
        with begin():
            v[a]!.extra := 8
            v[a] := (count=10, extra=9)
            v[a]!.count := 7
        sum([r.count * 10 + r.extra for r in await_final(v)])
    "#},
        Value::int(105),
    );
}

#[test]
fn direct_path_tuple_below_an_index_preserves_its_sibling() {
    check_scalar(
        indoc! {r#"
        v: Cell(Array(2, {Int, Int})) := [(1, 5), (2, 6)]
        a = 0
        with begin():
            v[a]!.0 := 7
        sum([r.0 * 10 + r.1 for r in await_final(v)])
    "#},
        Value::int(101),
    );
}

#[test]
fn direct_path_dynamic_aliases_follow_source_order() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1]:
            with begin():
                m[x + 1] := 2
                m[x] := 2
                m[1] := 5
        sum(await_final(m))
    "#},
        Value::int(7),
    );
}

#[test]
fn direct_path_map_packet_contains_only_an_index_and_a_replacement() {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };
    fn collect(expr: &Expr, packets: &mut Vec<Type>) {
        if let TypedExprNode::Transact { writers, .. } = &expr.node {
            for writer in writers {
                let Type::Record(fields) = writer.body.ty.codomain().unwrap() else {
                    panic!()
                };
                let (_, Type::Record(slots)) = fields
                    .into_iter()
                    .find(|(k, _)| *k == cambra::ccl::F_WRITES)
                    .unwrap()
                else {
                    panic!()
                };
                packets.extend(slots.into_iter().map(|(_, ty)| ty));
            }
        }
        expr.walk_children(|child| collect(child, packets));
    }
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1, 2]:
            with begin():
                m[x] := x + 1
        await_final(m)
    "#};
    let mut plan = compile_to(&LoadedProgram::test(code), Phase::Planning).unwrap();
    fn count_builtin(expr: &Expr, op: &cambra::ccl::Builtin) -> usize {
        let mut count = usize::from(matches!(&expr.node,TypedExprNode::Builtin(b) if b==op));
        expr.walk_children(|c| count += count_builtin(c, op));
        count
    }
    assert_eq!(
        count_builtin(&plan, &cambra::ccl::Builtin::PlaceWrites),
        1,
        "a checked projected root has just one place operation"
    );
    assert_eq!(
        count_builtin(&plan, &cambra::ccl::Builtin::Insert),
        0,
        "the typed assignment does not also build an updated map"
    );
    let mut typed = vec![];
    collect(&plan, &mut typed);
    assert!(
        matches!(typed.as_slice(), [Type::Variant(..)]),
        "the checked writer still states a whole fired or idle value"
    );
    cambra::ccl::mut_elim::lower_executable_writes(&mut plan).unwrap();
    assert_eq!(
        count_builtin(&plan, &cambra::ccl::Builtin::PlaceWrites),
        0,
        "executable writers carry only the assignment operands"
    );
    let mut packets = vec![];
    collect(&plan, &mut packets);
    let [Type::Tuple(slots)] = packets.as_slice() else {
        panic!("one projected root has one ordered packet")
    };
    let [Type::Variant(arms, _)] = slots.as_slice() else {
        panic!("a single assignment has a single conditional slot")
    };
    let fields = arms
        .iter()
        .find_map(|(_, arm)| {
            if let Type::Record(fields) = arm {
                Some(fields)
            } else {
                None
            }
        })
        .expect("a fired map assignment has a record payload");
    assert_eq!(
        fields.len(),
        2,
        "the packet contains exactly the index and its edit"
    );
    assert!(
        fields
            .iter()
            .any(|(label, ty)| label.runtime_key() == "index"
                && matches!(ty.peel_refinements(), Type::Base(BaseType::Int)))
    );
    assert!(fields.iter().any(|(label,ty)| label.runtime_key()=="edit" && matches!(ty,Type::Record(child) if child.len()==1 && child[0].0.runtime_key()=="replace" && matches!(child[0].1.peel_refinements(),Type::Base(BaseType::Int)))));
}

#[test]
fn direct_path_conditional_read_after_write() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        result: Cell(Int) := 0
        for x in [2, 3]:
            with begin():
                if x < 3:
                    m[1] := x + 1
                else:
                    m[2] := x + 1
                result := sum(m)
        await_final(result)
    "#},
        Value::int(7),
    );
}

#[test]
fn direct_path_abort_discards_a_branch_edit() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [1, 2, 3]:
            try:
                with begin():
                    if x < 3:
                        m[1] := x
                    else:
                        m[2] := x
                    if x == 2:
                        raise x
            except Int:
                pass
        sum(await_final(m))
    "#},
        Value::int(4),
    );
}

#[test]
fn direct_path_nested_guard_protects_the_update_operand() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        for x in [0, 1, 2]:
            with begin():
                if x > 0:
                    if x < 2:
                        m[1] := 10 // x
                    else:
                        m[2] := 10 // x
        sum(await_final(m))
    "#},
        Value::int(15),
    );
}

#[test]
fn direct_path_conditional_reply_sees_the_executed_write() {
    check_tile(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        out: Feed(_)
        for x in [1, 2, 3]:
            with begin():
                if x > 1:
                    m[1] := x + 1
                    out << sum(m)
                else:
                    m[2] := 0
        out
    "#},
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![3, 4]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

#[test]
fn direct_path_live_keys_are_evaluated_per_event_before_source_close() {
    let code = indoc! {r#"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        counts: Cell(Map(Int, Int)) := empty_map()
        replies: Feed(_)
        for idx in source1():
            with begin():
                next_count = or_zero(counts[idx]) + 1
                counts[idx] := next_count
                replies << next_count
        replies
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    fn contains_packet(e: &cambra::ccl::Expr) -> bool {
        if let cambra::ccl::TypedExprNode::Transact { writers, .. } = &e.node {
            for w in writers {
                let Some(Type::Record(fields)) = w.body.ty.codomain() else {
                    continue;
                };
                let accesses = fields
                    .iter()
                    .find(|(k, _)| *k == cambra::ccl::F_ENTRY_ACCESSES)
                    .map(|(_, ty)| ty);
                if planned_map_entries(accesses, "writes", "counts") != Some(1) {
                    continue;
                }
                for (key, t) in fields {
                    if key == cambra::ccl::F_WRITES
                        && let Type::Record(slots) = t
                        && slots.iter().any(|(_, ty)| matches!(ty, Type::Tuple(_)))
                    {
                        return true;
                    }
                }
            }
        }
        e.any_child(contains_packet)
    }
    assert!(
        contains_packet(&compiled.ast),
        "the live write actually uses a direct assignment packet"
    );
    let mut runner = crate::it::serving::ProgramRunner::new(compiled);
    for (i, key) in [2, 9, 2].into_iter().enumerate() {
        let pos = Value::UInt(i as u64);
        {
            let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
            input.add_data(&[(pos.clone(), Value::int(key))]);
            input.set_yield_predicate(Predicate::at_or_below(pos));
        }
        let mut tile = runner.run();
        tile.compact();
        assert!(
            !tile.is_terminal(),
            "an open input may still supply requests"
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("replies are keyed by request")
        };
        let row = (0..domain.len())
            .find(|&j| domain.index_at(j) == Value::UInt(i as u64))
            .expect("each request receives a reply before the next arrives");
        assert_eq!(
            codomain.index_at(row),
            Value::int([1, 1, 2][i]),
            "only earlier occurrences of this map key contribute"
        );
    }
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert!(runner.run().is_terminal());
}

#[test]
fn direct_path_root_replacement_discards_earlier_assignments() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        with begin():
            m[1] := 40
            m := box(map([(2, 3)]))
            m[3] := 4
        sum(await_final(m))
    "#},
        Value::int(7),
    );
}

#[test]
fn direct_path_idle_assignment_leaves_the_map_unchanged() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 8)]))
        for x in [1, 2]:
            with begin():
                if x > 2:
                    m[1] := x
        sum(await_final(m))
    "#},
        Value::int(8),
    );
}

// ---------------------------------------------------------------------------
// Paths through a partial map's entry (`m[k]!`)
//
// A `!` step through a partial map's entry is a checked read: the compiler accepts it where the
// facts in scope prove the key present, and refuses it as a type error at the `!` otherwise
// (`docs/chl-spec.md`, "Projected writes"). A `match` on the entry's lookup proves it in the `some`
// arm. The write is an entry edit at each level of the path.
// ---------------------------------------------------------------------------

/// The `Type` of every ordered write packet the executable writers of `code` carry.
fn executable_write_packets(code: &str) -> Vec<Type> {
    use cambra::ccl::{
        Expr, TypedExprNode,
        context::{Phase, compile_to},
    };
    fn collect(expr: &Expr, packets: &mut Vec<Type>) {
        if let TypedExprNode::Transact { writers, .. } = &expr.node {
            for writer in writers {
                let Some(Type::Record(fields)) = writer.body.ty.codomain() else {
                    panic!("a writer's decision is a record")
                };
                let Some((_, Type::Record(slots))) = fields
                    .into_iter()
                    .find(|(k, _)| *k == cambra::ccl::F_WRITES)
                else {
                    panic!("a writer's decision has its writes")
                };
                for (_, packet) in slots {
                    let Type::Tuple(ordered) = packet else {
                        panic!("a projected root's writes are an ordered packet")
                    };
                    packets.extend(ordered);
                }
            }
        }
        expr.walk_children(|child| collect(child, packets));
    }
    let mut plan = compile_to(&LoadedProgram::test(code), Phase::Planning).expect("plan");
    cambra::ccl::mut_elim::lower_executable_writes(&mut plan).expect("executable writes");
    let mut packets = Vec::new();
    collect(&plan, &mut packets);
    packets
}

/// The fired payload of a conditional write slot: the record `(index:, edit:)` of an entry edit.
fn fired_edit(slot: &Type) -> Option<&[(cambra::ccl::Label, Type)]> {
    let Type::Variant(arms, _) = slot else {
        return None;
    };
    arms.iter().find_map(|(_, arm)| match arm {
        Type::Record(fields) => Some(fields.as_slice()),
        _ => None,
    })
}

/// The edit an entry edit applies at its index, where `fields` is `(index:, edit:)`.
fn entry_edit(fields: &[(cambra::ccl::Label, Type)]) -> Option<&[(cambra::ccl::Label, Type)]> {
    if fields.len() != 2 || !fields.iter().any(|(k, _)| k.runtime_key() == "index") {
        return None;
    }
    fields.iter().find_map(|(k, ty)| match ty {
        Type::Record(edit) if k.runtime_key() == "edit" => Some(edit.as_slice()),
        _ => None,
    })
}

#[test]
fn a_write_through_a_present_entry_edits_the_entry_of_the_entry() {
    let code = indoc! {r#"
        index: Cell(Map(String, Set(String))) := empty_map()
        with begin():
            match index["k"]:
                case Option::some(s):
                    index["k"]!["x"] := ()
                case Option::none:
                    index["k"] := box(set(["x"]))
        sum([1 for s in values(await_final(index)) for e in s])
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "index"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "index"),
        Some(1)
    );
    let packets = executable_write_packets(code);
    let nested = packets
        .iter()
        .filter_map(fired_edit)
        .filter_map(entry_edit)
        .filter_map(entry_edit)
        .collect::<Vec<_>>();
    let [inner] = nested.as_slice() else {
        panic!("one slot edits an entry of an entry: {packets:?}")
    };
    assert!(
        matches!(inner, [(k, _)] if k.runtime_key() == "replace"),
        "the inner entry is replaced, the inner set is not rebuilt: {inner:?}"
    );
    check_scalar(code, Value::int(1));
}

#[test]
fn a_hand_maintained_inverted_index_matches_the_one_computed_from_scratch() {
    check_scalar(
        indoc! {r#"
        orders: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Set(String))) := empty_map()
        for e in [("o1", "a"), ("o2", "b"), ("o3", "a"), ("o4", "c"), ("o5", "a")]:
            with begin():
                orders[e.0] := e.1
                match index[e.1]:
                    case Option::some(s):
                        index[e.1]![e.0] := ()
                    case Option::none:
                        index[e.1] := box(set([e.0 for u in [()]]))
        final_orders = await_final(orders)
        final_index = await_final(index)
        indexed = sum([1 for s in values(final_index) for x in s])
        from_scratch = sum([1 for sku in values(final_orders)])
        indexed * 100 + from_scratch * 10 + sum([1 for s in values(final_index)])
    "#},
        Value::int(553),
    );
}

#[test]
fn a_compound_write_through_a_present_entry() {
    check_scalar(
        indoc! {r#"
        c: Cell(Map(String, Int)) := box(map([("k", 3)]))
        for x in [1, 2]:
            with begin():
                match c["k"]:
                    case Option::some(s):
                        c["k"]! += x
                    case Option::none:
                        c["k"] := 0
        sum(await_final(c))
    "#},
        Value::int(6),
    );
}

#[test]
fn a_checked_read_in_the_arm_that_proves_the_key_present() {
    check_scalar(
        indoc! {r#"
        c: Cell(Map(String, Int)) := box(map([("k", 3)]))
        with begin():
            match c["k"]:
                case Option::some(s):
                    c["k"] := c["k"]! + 1
                case Option::none:
                    c["k"] := 0
        sum(await_final(c))
    "#},
        Value::int(4),
    );
}

#[test]
fn a_compound_entry_write_after_a_write_to_another_entry() {
    check_scalar(
        indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("b", 5)]))
        with begin():
            m["a"] := 1
            match m["b"]:
                case Option::some(s):
                    m["b"]! += 1
                case Option::none:
                    m["b"] := 0
        sum(await_final(m))
    "#},
        Value::int(7),
    );
}

#[test]
fn an_entry_keyed_by_an_outer_arm_s_payload() {
    // `prev` is read out of `orders[e.0]`'s payload, and the inner arm proves `index[prev]`
    // present: both facts name the same lookup however the payload read is spelled.
    check_scalar(
        indoc! {r#"
        orders: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Map(String, Int))) := empty_map()
        for e in [("o1", "a"), ("o2", "a"), ("o1", "b")]:
            with begin():
                match orders[e.0]:
                    case Option::some(prev):
                        match index[prev]:
                            case Option::some(s):
                                index[prev]![e.0] := 7
                            case Option::none:
                                index[prev] := box(map([(e.0, 1) for u in [()]]))
                    case Option::none:
                        orders[e.0] := e.1
                orders[e.0] := e.1
        sum([b for s in values(await_final(index)) for b in values(s)])
    "#},
        Value::int(1),
    );
}

#[test]
fn a_write_through_an_entry_nothing_proves_present_is_refused_at_the_bang() {
    check_compile_error(
        indoc! {r#"
        index: Cell(Map(String, Set(String))) := empty_map()
        with begin():
            index["k"]!["x"] := ()
        sum([1 for s in values(await_final(index)) for e in s])
    "#},
        "a value read with no case for `Option::none`",
    );
}

#[test]
fn a_hand_maintained_inverted_index_with_moves_matches_the_one_computed_from_scratch() {
    // An order leaving a sku is marked 0 in its set and an order in it 1, rather than removed
    // (`a_hand_maintained_inverted_index_with_removal_matches_the_one_computed_from_scratch`
    // removes it). The block writes the old sku's entry and then reads the index back to
    // write the new sku's, so the second write's intermediate entry is read from the first's
    // result (`place::select_entry`). Commit order across the loop is unpinned; every order
    // leaves each sku's live count equal to the count of orders at that sku.
    check_scalar(
        indoc! {r#"
        def live_in(ix: Map(String, Map(String, Int)), sku: String) => Int:
            match ix[sku]:
                case Option::some(s):
                    sum(values(s))
                case Option::none:
                    0
        orders: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Map(String, Int))) := empty_map()
        for e in [("o1", "a"), ("o2", "a"), ("o3", "b"), ("o1", "b"), ("o2", "c")]:
            with begin():
                match orders[e.0]:
                    case Option::some(prev):
                        match index[prev]:
                            case Option::some(s):
                                index[prev]![e.0] := 0
                            case Option::none:
                                index[prev] := box(map([(e.0, 0) for u in [()]]))
                    case Option::none:
                        orders[e.0] := e.1
                orders[e.0] := e.1
                match index[e.1]:
                    case Option::some(s):
                        index[e.1]![e.0] := 1
                    case Option::none:
                        index[e.1] := box(map([(e.0, 1) for u in [()]]))
        final_orders = await_final(orders)
        final_index = await_final(index)
        scratch_a = sum([1 for v in values(final_orders) if v == "a"])
        scratch_b = sum([1 for v in values(final_orders) if v == "b"])
        scratch_c = sum([1 for v in values(final_orders) if v == "c"])
        a = 1 if live_in(final_index, "a") == scratch_a else 0
        b = 1 if live_in(final_index, "b") == scratch_b else 0
        c = 1 if live_in(final_index, "c") == scratch_c else 0
        live = sum([n for s in values(final_index) for n in values(s)])
        (a + b + c) * 100 + live * 10 + sum([1 for v in values(final_orders)])
    "#},
        Value::int(333),
    );
}

/// The index a seed loop builds, `{a: {x, y}, b: {z}}`, as the start of a cell the program's
/// later blocks edit. A cell's start is the final value of the seed, so the blocks that read it
/// run after every seed transaction.
const SEEDED_INDEX: &str = indoc! {r#"
    seed: Cell(Map(String, Set(String))) := empty_map()
    for (k, x) in [("a", "x"), ("a", "y"), ("b", "z")]:
        with begin():
            match seed[k]:
                case Option::some(s):
                    seed[k]![x] := ()
                case Option::none:
                    seed[k] := box(set([x for u in [()]]))
    index: Cell(Map(String, Set(String))) := await_final(seed)
"#};

/// A removal through a present entry, `index[k]!.remove(x)`, takes the route of a write
/// through one: lowering reads `index[k]!` beside it, and the writer's packet is an entry edit
/// of the outer map whose edit is the inner removal, which commits as
/// `Change::Entries{k: Entries{x: Remove}}`. Its entry accesses are the outer map's entry.
#[test]
fn a_removal_through_a_present_entry_edits_the_entry_of_the_entry() {
    let code = format!(
        "{SEEDED_INDEX}\n{}",
        indoc! {r#"
        with begin():
            match index["a"]:
                case Option::some(s):
                    index["a"]!.remove("x")
                case Option::none:
                    index.remove("a")
        f = await_final(index)
        sum([1 for s in values(f) for e in s]) * 10 + sum([1 for s in values(f)])
    "#}
    );
    let plans = planned_entry_accesses(&code);
    let index_plans = plans
        .iter()
        .filter(|plan| planned_map_entries(plan.as_ref(), "writes", "index").is_some())
        .collect::<Vec<_>>();
    let [plan] = index_plans.as_slice() else {
        panic!("one block writes `index`: {plans:?}")
    };
    assert_eq!(
        planned_map_entries(plan.as_ref(), "reads", "index"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plan.as_ref(), "writes", "index"),
        Some(1)
    );
    let packets = executable_write_packets(&code);
    let removals = packets
        .iter()
        .filter_map(fired_edit)
        .filter_map(entry_edit)
        .filter_map(entry_edit)
        .filter(|inner| matches!(inner, [(k, _)] if k.runtime_key() == "remove"))
        .count();
    assert_eq!(
        removals, 1,
        "one slot removes an entry of an entry: {packets:?}"
    );
    // `{a: {y}, b: {z}}`.
    check_scalar(&code, Value::int(22));
}

/// A block drops the outer entry once its inner set is empty: it removes the element through
/// the present entry, reads the entry back, and removes the key where the set it reads has no
/// elements.
#[test]
fn a_removal_that_empties_an_inner_set_drops_its_entry() {
    let code = format!(
        "{SEEDED_INDEX}\n{}",
        indoc! {r#"
        for (k, x) in [("a", "x"), ("b", "z")]:
            with begin():
                match index[k]:
                    case Option::some(s):
                        index[k]!.remove(x)
                        match index[k]:
                            case Option::some(t):
                                if sum([1 for e in t]) == 0:
                                    index.remove(k)
                            case Option::none:
                                index.remove(k)
                    case Option::none:
                        index.remove(k)
        f = await_final(index)
        sum([1 for s in values(f) for e in s]) * 10 + sum([1 for s in values(f)])
    "#}
    );
    // `{a: {y}}`: `b`'s set became empty, and `b` left the index.
    check_scalar(&code, Value::int(11));
}

#[test]
fn a_hand_maintained_inverted_index_with_removal_matches_the_one_computed_from_scratch() {
    // Each event moves an order to a sku, or deletes it (`-`): the block removes the order from
    // its previous sku's set, drops that sku once its set would be empty, and adds the order to
    // its new sku's set. Commit order across the loop is unpinned, and every order leaves the
    // index equal to the one computed from the final orders.
    check_scalar(
        indoc! {r#"
        def has(ix: Map(String, Set(String)), sku: String, o: String) => Int:
            match ix[sku]:
                case Option::some(s):
                    match s[o]:
                        case Option::some(u):
                            1
                        case Option::none:
                            0
                case Option::none:
                    0
        def listed(ix: Map(String, Set(String)), os: Map(String, String), o: String) => Int:
            match os[o]:
                case Option::some(sku):
                    has(ix, sku, o)
                case Option::none:
                    0
        def size_at(ix: Map(String, Set(String)), sku: String) => Int:
            match ix[sku]:
                case Option::some(s):
                    sum([1 for e in s])
                case Option::none:
                    0
        orders: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Set(String))) := empty_map()
        for e in [("o1", "a"), ("o2", "a"), ("o3", "b"), ("o1", "b"), ("o2", "-"), ("o4", "c"), ("o3", "b"), ("o4", "-"), ("o5", "a")]:
            with begin():
                match orders[e.0]:
                    case Option::some(prev):
                        match index[prev]:
                            case Option::some(s):
                                index[prev]!.remove(e.0)
                                if sum([1 for x in keys(s) if x != e.0]) == 0:
                                    index.remove(prev)
                            case Option::none:
                                index.remove(prev)
                    case Option::none:
                        orders.remove(e.0)
                if e.1 == "-":
                    orders.remove(e.0)
                else:
                    orders[e.0] := e.1
                    match index[e.1]:
                        case Option::some(s):
                            index[e.1]![e.0] := ()
                        case Option::none:
                            index[e.1] := box(set([e.0 for u in [()]]))
        fo = await_final(orders)
        fi = await_final(index)
        n = sum([1 for v in values(fo)])
        members = sum([listed(fi, fo, o) for o in keys(fo)])
        indexed = sum([1 for s in values(fi) for x in s])
        sizes = sum([1 if size_at(fi, sku) == sum([1 for v in values(fo) if v == sku]) else 0 for sku in ["a", "b", "c"]])
        skus = sum([1 if sum([1 for v in values(fo) if v == sku]) > 0 else 0 for sku in ["a", "b", "c"]])
        keys_ok = 1 if sum([1 for s in values(fi)]) == skus else 0
        (1 if members == n else 0) * 1000 + (1 if indexed == n else 0) * 100 + sizes * 10 + keys_ok
    "#},
        Value::int(1131),
    );
}

/// PIN: a loop in a block that looks up entries of a cell it also writes (`match index[i]`, then a
/// write through `index[i]!`) folds the cell as an accumulator, so the cell keeps whole-cell
/// validation and has no entry plan. The per-entry design is
/// `src/ccl/design/mutability.md`, "Reading a loop's own edits [Planned]".
#[test]
fn pin_a_loop_that_reads_and_writes_entries_plans_no_entry_accesses() {
    let code = indoc! {r#"
        index: Cell(Map(String, Set(String))) := empty_map()
        for cid in ["c1", "c2", "c1"]:
            with begin():
                for i in ["x", "y"]:
                    match index[i]:
                        case Option::some(s):
                            index[i]![cid] := ()
                        case Option::none:
                            index[i] := box(set([cid for u in [()]]))
        sum([1 for s in values(await_final(index)) for c in s])
    "#};
    // The writer and the loop's nested recurrence.
    for plan in planned_entry_accesses(code) {
        assert_eq!(planned_observations(plan.as_ref(), "reads", "index"), None);
        assert_eq!(planned_observations(plan.as_ref(), "writes", "index"), None);
    }
    check_scalar(code, Value::int(4));
}

#[test]
fn a_hand_maintained_carts_by_item_index_with_loops_matches_the_one_computed_from_scratch() {
    // A cart's lines are a list of its three slots (`-` for an empty one), and the block
    // replaces a cart's lines: a loop over the old lines removes the cart from each item's set,
    // dropping an item whose set becomes empty, and a loop over the new lines adds it. `raw`
    // keeps each cart's input for the from-scratch count. Commit order across the outer loop
    // is unpinned; every order leaves the index equal to the one computed from the final carts.
    check_scalar(
        indoc! {r#"
        import std::string
        def size_at(ix: Map(String, Set(String)), item: String) => Int:
            match ix[item]:
                case Option::some(s):
                    sum([1 for c in s])
                case Option::none:
                    0
        def slot(line: String, k: Int) => String:
            string::slice(line, 3 + 2 * k, 4 + 2 * k)
        def count_in(line: String, item: String) => Int:
            sum([1 if slot(line, k) == item else 0 for k in [0, 1, 2]])
        no_lines: List(String) = box([])
        carts: Cell(Map(String, List(String))) := empty_map()
        raw: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Set(String))) := empty_map()
        for line in ["c1 x y -", "c2 y - -", "c1 z - -", "c3 y z x", "c2 - - -", "c3 - - z"]:
            cid = string::slice(line, 0, 2)
            new_lines = box([slot(line, k) for k in [0, 1, 2]])
            with begin():
                old_lines = carts[cid].unwrap_or(no_lines)
                carts[cid] := new_lines
                raw[cid] := line
                for i in old_lines:
                    if i != "-":
                        match index[i]:
                            case Option::some(s):
                                index[i]!.remove(cid)
                                match index[i]:
                                    case Option::some(t):
                                        if sum([1 for c in t]) == 0:
                                            index.remove(i)
                                    case Option::none:
                                        index.remove(i)
                            case Option::none:
                                index.remove(i)
                for i in new_lines:
                    if i != "-":
                        match index[i]:
                            case Option::some(s):
                                index[i]![cid] := ()
                            case Option::none:
                                index[i] := box(set([cid for u in [()]]))
        fr = await_final(raw)
        fi = await_final(index)
        pairs = sum([count_in(l, "x") + count_in(l, "y") + count_in(l, "z") for l in values(fr)])
        indexed = sum([1 for s in values(fi) for c in s])
        ok_x = 1 if size_at(fi, "x") == sum([count_in(l, "x") for l in values(fr)]) else 0
        ok_y = 1 if size_at(fi, "y") == sum([count_in(l, "y") for l in values(fr)]) else 0
        ok_z = 1 if size_at(fi, "z") == sum([count_in(l, "z") for l in values(fr)]) else 0
        nonempty = sum([1 if sum([1 for c in s]) > 0 else 0 for s in values(fi)])
        keys_ok = 1 if nonempty == sum([1 for s in values(fi)]) else 0
        (1 if pairs == indexed else 0) * 100 + (ok_x + ok_y + ok_z) * 10 + keys_ok
    "#},
        Value::int(131),
    );
}

// PIN: in a nested induction loop, a comprehension over the keys of a `match` arm's payload
// filtered by an outer loop's variable fails lambda elimination's type check. It fails the same
// way outside a transaction, over a local `Mut` map. Reading the entry back after the removal
// and testing `sum([1 for c in t]) == 0` compiles
// (`a_hand_maintained_carts_by_item_index_with_loops_matches_the_one_computed_from_scratch`).
#[test]
#[should_panic(expected = "post-lambda-elim produced an invalid tree")]
fn pin_a_filtered_comprehension_over_an_arm_s_payload_in_an_inner_loop() {
    check_scalar(
        indoc! {r#"
        index: Mut(Map(String, Set(String))) := empty_map()
        for e in [("c1", ["x", "y", "-"]), ("c2", ["y", "-", "-"])]:
            cid = e.0
            ls = box(e.1)
            for i in ls:
                if i != "-":
                    match index[i]:
                        case Option::some(s):
                            if sum([1 for c in keys(s) if c != cid]) == 0:
                                index.remove(i)
                        case Option::none:
                            index.remove(i)
        sum([1 for s in values(index) for c in s])
    "#},
        Value::int(0),
    );
}

// PIN: `o.unwrap_or(box([]))` whose elements key a checked lookup: the empty list's element
// type does not meet the key type. A default bound with its type written,
// `no_lines: List(String) = box([])`, compiles.
#[test]
fn pin_an_empty_list_default_whose_elements_key_a_lookup() {
    check_compile_error(
        indoc! {r#"
        m: Map(String, Int) = box(map([("x", 1)]))
        cs: Map(String, List(String)) = box(map([("c", box(["x"]))]))
        ls = cs["c"].unwrap_or(box([]))
        sum([m[i].unwrap_or(0) for i in ls])
    "#},
        "No type meets every requirement on this value",
    );
}

// PIN: a block that writes a computed collection as a whole entry and then reads the map back.
// Planning keeps the written collection's domain refined by the literal it was built from where
// the read expects the plain key type.
#[test]
#[should_panic(expected = "post-planning produced an invalid tree")]
fn pin_a_map_read_back_after_a_computed_collection_entry_write() {
    check_scalar(
        indoc! {r#"
        index: Cell(Map(String, Map(String, Int))) := empty_map()
        for k in ["b", "b"]:
            with begin():
                index["a"] := box(map([("q", 1) for u in [()]]))
                match index[k]:
                    case Option::some(s):
                        index[k]!["y"] := 5
                    case Option::none:
                        index[k] := box(map([("x", 2) for u in [()]]))
        sum([n for s in values(await_final(index)) for n in values(s)])
    "#},
        Value::int(8),
    );
}

/// The helper copies the map inside an operand of the increment. That copy must see the
/// preceding write even though the writer never walks the helper as a statement.
#[test]
fn a_collection_entry_read_through_an_inlined_operand_sees_the_edit() {
    let code = indoc! {r#"
        groups: Cell(Map(Int, Map(Int, Int))) := empty_map()
        def amount(k: Int) => Int requires Transaction:
            match groups[k]:
                case Option::some(group):
                    sum([v for v in values(group)])
                case Option::none:
                    0
        total: Cell(Int) := 0
        for key in [1, 2]:
            with begin():
                groups[key] := box(map([(5, 3)]))
                total += amount(key)
        await_final(total)
    "#};
    check_scalar(code, Value::int(6));
}

/// A block that writes a whole collection-valued entry and then reads the map back. The map
/// keeps whole-map validation and is delivered as a level, not as a shared root
/// (`src/ccl/design/mutability.md`, "Map entry commits").
#[test]
fn a_map_read_back_after_a_collection_valued_entry_write() {
    check_scalar(
        indoc! {r#"
        index: Cell(Map(String, Map(String, Int))) := empty_map()
        with begin():
            index["a"] := empty_map()
            match index["b"]:
                case Option::some(s):
                    index["c"] := empty_map()
                case Option::none:
                    index["b"] := empty_map()
        sum([1 for s in values(await_final(index))])
    "#},
        Value::int(2),
    );
}

// PIN: a `++` whose operands read the transaction's snapshot. Lambda elimination lifts it to
// `(f, g) ▷ zip ≫ copair`, a copairing beneath the transaction's level, and the tagged union
// merges only at the outermost level.
#[test]
fn pin_a_concatenation_computed_per_transaction() {
    check_compile_error(
        indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 3)]))
        best: Cell(Int) := 0
        with begin():
            best := max([0] ++ [v for v in values(m)])
        await_final(best)
    "#},
        "a copairing beneath a standing level",
    );
}

#[test]
fn a_map_rebuilt_from_a_cell_s_values_in_a_transaction() {
    check_scalar(
        indoc! {r#"
        src: Cell(Map(String, String)) := box(map([("a", "x")]))
        out: Cell(Map(String, String)) := empty_map()
        with begin():
            out := box(map([(e, e) for e in values(src)]))
        sum([1 for v in values(await_final(out))])
    "#},
        Value::int(1),
    );
}

// PIN: a list literal whose elements are collections built by `set(…)` or `map(…)`. The element
// lowers to a group-by computation, and op-conversion takes a collection-valued element only
// written out as a list literal (`src/ccl/design/collections.md`,
// "Constructor lowering: runtime `groupby` now, constant-folding later").
#[test]
fn pin_a_nested_map_literal() {
    check_compile_error(
        indoc! {r#"
        index: Cell(Map(String, Map(String, String))) := box(map([("k", box(map([("x", "1")])))]))
        sum([1 for s in values(await_final(index)) for v in values(s)])
    "#},
        "a collection-valued list element must be written out as a list literal",
    );
}

#[test]
fn the_inner_set_is_counted_in_the_arm_that_reads_it() {
    // Emptiness is `sum([1 for e in s]) == 0`: no `len` or `is_empty` exists yet.
    check_scalar(
        indoc! {r#"
        index: Cell(Map(String, Set(String))) := empty_map()
        sizes: Cell(Map(String, Int)) := empty_map()
        for (k, x) in [("a", "x"), ("a", "y"), ("b", "x")]:
            with begin():
                match index[k]:
                    case Option::some(s):
                        index[k]![x] := ()
                        sizes[k] := 1 if sum([1 for e in s]) == 0 else sum([1 for e in s]) + 1
                    case Option::none:
                        index[k] := box(set([x for u in [()]]))
                        sizes[k] := 1
        sum(await_final(sizes))
    "#},
        Value::int(3),
    );
}

#[test]
fn lookups_keyed_by_the_inner_set_read_in_its_arm() {
    // The second transaction to commit reads the first one's element, whichever it is.
    check_scalar(
        indoc! {r#"
        index: Cell(Map(String, Set(String))) := empty_map()
        price: Cell(Map(String, Int)) := box(map([("x", 3), ("y", 9)]))
        best: Cell(Int) := 0
        for (k, x) in [("a", "x"), ("a", "y")]:
            with begin():
                match index[k]:
                    case Option::some(s):
                        index[k]![x] := ()
                        best := sum([price[e].unwrap_or(0) for e in keys(s)]) + price[x].unwrap_or(0)
                    case Option::none:
                        index[k] := box(set([x for u in [()]]))
        await_final(best)
    "#},
        Value::int(12),
    );
}

// PIN: an inner map rebuilt from its own entries in a `match` arm. The row does not
// carry a collection indexed by the union of the filtered positions and the new one.
#[test]
fn pin_an_inner_map_rebuilt_in_its_arm() {
    check_compile_error(
        indoc! {r#"
        idx: Cell(Map(String, Map(String, String))) := empty_map()
        for x in ["a", "b", "c", "a"]:
            with begin():
                match idx["k"]:
                    case Option::some(s):
                        idx["k"] := box(map([(e, e) for e in values(s) if e != x] ++ [(x, x) for u in [()]]))
                    case Option::none:
                        idx["k"] := box(map([(x, x) for u in [()]]))
        sum([1 for m in values(await_final(idx)) for k in values(m)])
    "#},
        "no collection in the enclosing row has domain",
    );
}

#[test]
fn an_arm_that_does_nothing_is_pass() {
    // `pass` is the statement that does nothing (`docs/chl-spec.md`, "4.7 `pass`"); an arm
    // written on its own line holds it. An arm on the `case` line takes an expression instead.
    check_scalar(
        indoc! {r#"
        m: Cell(Map(String, Int)) := box(map([("a", 1)]))
        for k in ["a", "b", "a"]:
            with begin():
                match m[k]:
                    case Option::some(n):
                        m[k]! += 1
                    case Option::none:
                        pass
                m["z"] := 1
        sum(await_final(m))
    "#},
        Value::int(4),
    );
}

/// A transaction that writes a map whole in one branch, and reads an entry by its checked lookup
/// and then writes that entry in the other. The decision builds the map's value from the
/// snapshot beside the whole value, so the snapshot is not delivered as a shared root.
#[test]
fn a_whole_write_beside_an_entry_lookup_and_write() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        seen: Cell(Int) := 0
        out = test_sink()

        for r in [1, 2, 3]:
            with begin():
                if r == 2:
                    stock := empty_map()
                else:
                    match stock["btc"]:
                        case Option::some(q):
                            seen := q
                        case Option::none:
                            seen := 0
                    stock["btc"] := r * 100
                out << seen
    "#};
    check_sink(code, "[2, 2, 0]");
}

/// A whole write of a map in one branch beside each kind of access in the other. A projected
/// root written whole is not shared, and its read plan still lists the entries the other branch
/// observes.
#[rstest]
#[case::lookup_and_write(indoc! {r#"
    match stock["btc"]:
        case Option::some(q):
            seen := q
        case Option::none:
            seen := 0
    stock["btc"] := r * 100
"#}, 0, Some((1, 0)))]
#[case::lookup_only(indoc! {r#"
    match stock["btc"]:
        case Option::some(q):
            seen := q
        case Option::none:
            seen := 0
"#}, 0, Some((1, 0)))]
#[case::write_only(indoc! {r#"
    stock["btc"] := r * 100
"#}, 0, Some((0, 0)))]
#[case::nothing(indoc! {r#"
    seen := seen + 0
"#}, 0, None)]
#[case::remove(indoc! {r#"
    stock.remove("btc")
"#}, 0, Some((0, 0)))]
#[case::lookup_and_remove(indoc! {r#"
    match stock["btc"]:
        case Option::some(q):
            seen := q
            stock.remove("btc")
        case Option::none:
            seen := 0
"#}, 0, Some((1, 0)))]
#[case::loop_edits(indoc! {r#"
    for k in ["btc", "eth"]:
        stock[k] := r
"#}, 0, Some((0, 0)))]
#[case::match_arms(indoc! {r#"
    match stock["eth"]:
        case Option::some(q):
            stock["eth"] := q + 1
        case Option::none:
            stock := empty_map()
    match stock["btc"]:
        case Option::some(q):
            seen := q
        case Option::none:
            seen := 0
"#}, 0, Some((2, 0)))]
fn a_whole_write_in_one_branch_beside_entry_accesses_in_the_other(
    #[case] other: &str,
    #[case] expected: i64,
    #[case] reads: Option<(usize, usize)>,
) {
    let mut code = String::from(indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        seen: Cell(Int) := 0
        for r in [1, 2, 3]:
            with begin():
                if r == 2:
                    stock := empty_map()
                else:
    "#});
    for line in other.lines() {
        code.push_str("                ");
        code.push_str(line);
        code.push('\n');
    }
    code.push_str("await_final(seen)\n");
    let plans = planned_entry_accesses(&code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        reads
    );
    check_scalar(&code, Value::int(expected));
}

/// A write in one branch of an `if` precedes the statements after the `if` and none in the other
/// branch (`read_back` in `src/ccl/mut_elim.rs`). The removal phase writes `members` in the first
/// branch and reads it in the second, so the block does not read `members` back, and the writer
/// delivers it as a shared root read at points, with a read plan of the entry at `k`.
#[test]
fn a_read_in_a_sibling_branch_of_a_write_is_not_read_back() {
    let code = indoc! {r#"
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        for e in [(1, 10), (2, 20), (1, 30), (1, 40)]:
            k = e.0
            with begin():
                if e.1 == 30:
                    members.remove(k)
                else:
                    match members[k]:
                        case Option::some(m):
                            members[k]![e.1] := e.1
                        case Option::none:
                            members[k] := box(map([(e.1, e.1) for u in [()]]))
        sum([v for m in values(await_final(members)) for v in values(m)])
    "#};
    assert_eq!(planned_point_reads(code), vec![vec!["members".to_string()]]);
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "members"),
        Some((1, 0))
    );
    check_scalar(code, Value::int(60));
}

/// A keyed lookup of a map whose entries are collections, after the block edits the map,
/// resolves through the edits to the snapshot's entry at the key (`WriterWalk::resolve_keyed` in
/// `src/ccl/mut_elim.rs`). The block holds no whole value of the map, so the writer delivers it
/// as a shared root read at points, and its read plan observes the looked-up entries.
#[rstest]
#[case::inner_edit_then_outer_lookup(
    indoc! {r#"
        match members[k]:
            case Option::some(g):
                members[k]![e.1] := e.1
            case Option::none:
                members[k] := box(map([(e.1, e.1) for u in [()]]))
        out << size_of(members[k])
    "#},
    "[1, 1, 2, 3]"
)]
#[case::inner_edit_then_inner_lookup(
    indoc! {r#"
        match members[k]:
            case Option::some(g):
                members[k]![e.1] := e.1
            case Option::none:
                members[k] := box(map([(e.1, e.1) for u in [()]]))
        match members[k]:
            case Option::some(g):
                out << g[e.1].unwrap_or(0)
            case Option::none:
                out << 0
    "#},
    "[`out<<(0): 10, `out<<(1): 20, `out<<(2): 30, `out<<(3): 40]"
)]
#[case::removal_then_lookup(
    indoc! {r#"
        if e.1 == 30:
            members.remove(k)
        else:
            members[k] := box(map([(e.1, e.1) for u in [()]]))
        out << size_of(members[k]) + size_of(members[2])
    "#},
    "[1, 2, 1, 2]"
)]
#[case::lookup_of_another_key_after_a_write(
    indoc! {r#"
        members[k] := box(map([(e.1, e.1) for u in [()]]))
        out << size_of(members[3 - k]) * 10 + size_of(members[k])
    "#},
    "[1, 11, 11, 11]"
)]
fn a_keyed_lookup_after_an_edit_resolves_through_the_edit(
    #[case] block: &str,
    #[case] expected: &str,
) {
    let mut code = String::from(indoc! {r#"
        def size_of(s: Option(Map(Int, Int))) => Int:
            match s:
                case Option::some(m):
                    sum([1 for x in values(m)])
                case Option::none:
                    0
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        out = test_sink()
        for e in [(1, 10), (2, 20), (1, 30), (1, 40)]:
            k = e.0
            with begin():
    "#});
    for line in block.lines() {
        code.push_str("        ");
        code.push_str(line);
        code.push('\n');
    }
    let planned = with_feed_sink(&code);
    assert_eq!(
        planned_point_reads(&planned),
        vec![vec!["members".to_string()]]
    );
    let plans = planned_entry_accesses(&planned);
    assert!(planned_observations(plans[0].as_ref(), "reads", "members").is_some());
    check_sink(&code, expected);
}

/// `code` with its test sink `out` replaced by a feed the program sums, which planning accepts.
fn with_feed_sink(code: &str) -> String {
    format!(
        "{}sum(out)\n",
        code.replace("out = test_sink()", "out: Feed(Int)")
    )
}

/// Lookups of a map after its edits at a key that reads a cell the block writes between them
/// resolve each at the key's value where it stands. The resolved lookups are memoized by their key
/// term (`WriterWalk::resolve_keyed_under` in `src/ccl/mut_elim.rs`). Each read of `i` after a
/// write reads the write's own binding, so no two of the key terms are one term. A mutable local
/// declared inside the block is refused as unbound, so a cell stands for the key variable here.
#[test]
fn lookups_at_a_key_written_between_them_resolve_at_each_value() {
    let code = indoc! {r#"
        def size_of(s: Option(Map(Int, Int))) => Int:
            match s:
                case Option::some(m):
                    sum([1 for x in values(m)])
                case Option::none:
                    0
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        i: Cell(Int) := 0
        out = test_sink()
        for e in [1, 2]:
            with begin():
                i := 0
                members[0] := box(map([(e, e) for u in [()]]))
                members[1] := box(map([(x, x) for x in [1, 2]]))
                a = size_of(members[i])
                i := i + 1
                b = size_of(members[i])
                i := i + 1
                out << a * 100 + b * 10 + size_of(members[i])
    "#};
    assert_eq!(
        planned_point_reads(&with_feed_sink(code)),
        vec![vec!["members".to_string()]]
    );
    check_sink(code, "[120, 120]");
}

/// A lookup after an edit of a map keyed by tuples compares the edit's key with the looked-up one
/// as the map's keys compare (`edit.index == key`, the language's equality): the lookup at each
/// edited key reads its edit, the key with its components swapped included, and the lookup at a key
/// no edit names reads the snapshot.
#[test]
fn a_lookup_after_an_edit_of_a_tuple_keyed_map_matches_the_edited_key() {
    let code = indoc! {r#"
        def size_of(s: Option(Map(Int, Int))) => Int:
            match s:
                case Option::some(m):
                    sum([1 for x in values(m)])
                case Option::none:
                    0
        members: Cell(Map({Int, Int}, Map(Int, Int))) := empty_map()
        out = test_sink()
        for e in [1, 2]:
            with begin():
                members[(2, 1)] := box(map([(x, x) for x in [1, 2]]))
                members[(1, 2)] := box(map([(e, e) for u in [()]]))
                out << size_of(members[(1, 2)]) * 100 + size_of(members[(2, 1)]) * 10 + size_of(members[(2, 2)])
    "#};
    check_sink(code, "[120, 120]");
}

/// A lookup in a write's place or value is observed where the walk stands
/// (`WriterWalk::observe_lookups` in `src/ccl/mut_elim.rs`): A-normalization binds the place's
/// lookup before the write, and the walk observes the value's. A key built in place, a tuple here,
/// is observed where its lookup evaluates it, so these lookups are the walk's to observe. A lookup
/// the walk misses, one whose key reads a binding of the comprehension around it, leaves its slot
/// short, so the map has no read plan and the store validates it whole rather than not at all.
/// Each pair of writers below reads the other's entry of `prices` in a write to `prices`. Serially
/// exactly one of the two reads the other's write, so the second commit of each pair is refused:
/// in the place, one writer of each pair writes a new entry; in the value, one writes `2`.
#[rstest]
#[case::in_the_place("prices[(k + 10 * prices[(OTHER, 0)].unwrap_or(0), 0)] := 1", Some((0, 1)), 906)]
#[case::in_the_value("prices[(k, 0)] := prices[(OTHER, 0)].unwrap_or(0) + 1", Some((0, 1)), 609)]
#[case::missed_in_a_comprehension(
    "prices[(k, 0)] := sum([prices[(OTHER + j, 0)].unwrap_or(0) for j in [0]]) + 1",
    None,
    609
)]
fn a_lookup_in_a_write_validates_its_map(
    #[case] write: &str,
    #[case] observations: Option<(usize, usize)>,
    #[case] expected: i64,
) {
    let (first, second) = (
        write.replace("OTHER", "k + 1"),
        write.replace("OTHER", "k - 1"),
    );
    let code = formatdoc! {r#"
        prices: Cell(Map({{Int, Int}}, Int)) := box(map([((k, 0), 0) for k in [2, 3, 4, 5, 6, 7]]))
        for x in [1, 2, 3]:
            k = x * 2
            with begin():
                {first}
        for y in [1, 2, 3]:
            k = y * 2 + 1
            with begin():
                {second}
        f = await_final(prices)
        sum([1 for v in values(f)]) * 100 + sum(values(f))
    "#};
    let plans = planned_entry_accesses(&code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert_eq!(planned_observations(plan, "reads", "prices"), observations);
    }
    check_scalar(&code, Value::int(expected));
}

/// Pins the refusal of a second write through `m[k]!` after a write through `m[k]!` in the arm
/// that proves `k` present. Inference does not carry the arm's fact `k ∈ keys(m)` past the first
/// write, so the second write's checked read asks for a case for `Option::none`. The refusal comes
/// from inference, before the writer walk drops refinements that read an edited root
/// (`subst::forget_reads_in_types`).
#[test]
#[should_panic(expected = "a value read with no case for `Option::none`")]
fn pin_a_second_write_through_an_entry_after_an_edit_is_refused() {
    let code = indoc! {r#"
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        for e in [(1, 10), (2, 20), (1, 30)]:
            k = e.0
            with begin():
                match members[k]:
                    case Option::some(g):
                        members[k]![e.1] := e.1
                        members[k]![e.1 + 1] := 1
                    case Option::none:
                        members[k] := box(map([(e.1, e.1) for u in [()]]))
        sum([v for m in values(await_final(members)) for v in values(m)])
    "#};
    check_scalar(code, Value::int(10 + 20 + 30 + 1));
}

/// A lookup after a loop that writes the map is not resolved through the loop's edits
/// (`keyed_read_back` in `src/ccl/mut_elim.rs`): the loop folds the map as an accumulator, and the
/// lookup reads its final value.
#[test]
fn a_keyed_lookup_after_a_loop_of_edits_reads_the_loops_final_value() {
    let code = indoc! {r#"
        def size_of(s: Option(Map(Int, Int))) => Int:
            match s:
                case Option::some(m):
                    sum([1 for x in values(m)])
                case Option::none:
                    0
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        out = test_sink()
        for e in [1, 2]:
            with begin():
                for p in [1, 2]:
                    members[p] := box(map([(e, e) for u in [()]]))
                out << size_of(members[2])
    "#};
    check_sink(code, "[1, 1]");
}

/// Two loops of transactions in a write skew through a keyed lookup after an edit. Each pair of
/// entries `2𝑖` and `2𝑖 + 1` has one writer per loop. Each writer first edits its own entry, then
/// writes `0` into it where the other entry, looked up after the edit, holds nothing at `0`.
/// Serially exactly one of the two writes `0`. The lookup resolves to the snapshot's entry of the
/// other key, which the read plan observes, so the second commit of each pair is refused.
#[test]
fn entry_commits_refuse_write_skew_through_a_lookup_after_an_edit() {
    let code = indoc! {r#"
        def at_zero(o: Option(Map(Int, Int))) => Int:
            match o:
                case Option::some(m): m[0].unwrap_or(0)
                case Option::none: 0
        stock: Cell(Map(Int, Map(Int, Int))) := box(map([(k, box(map([(9, 9)]))) for k in [2, 3, 4, 5, 6, 7]]))
        for x in [1, 2, 3]:
            k = x * 2
            with begin():
                stock[k] := box(map([(9, 9), (1, 1)]))
                if at_zero(stock[k + 1]) == 0:
                    stock[k] := box(map([(9, 9), (1, 1), (0, 1)]))
        for y in [1, 2, 3]:
            k = y * 2 + 1
            with begin():
                stock[k] := box(map([(9, 9), (1, 1)]))
                if at_zero(stock[k - 1]) == 0:
                    stock[k] := box(map([(9, 9), (1, 1), (0, 1)]))
        sum([v for m in values(await_final(stock)) for v in values(m)])
    "#};
    assert_eq!(
        planned_point_reads(code),
        vec![vec!["stock".to_string()], vec!["stock".to_string()]]
    );
    let plans = planned_entry_accesses(code);
    for plan in plans.iter().map(Option::as_ref) {
        assert!(planned_observations(plan, "reads", "stock").is_some());
    }
    check_scalar(code, Value::int(6 * 9 + 6 + 3));
}

/// A loop in a block over the members of a map read from a cell: the keys or values of the whole
/// map, of an entry, or the elements of a set-valued entry. Each iteration looks up an entry of a
/// second cell and writes an entry of a third under a condition. The loop's source reads the
/// writer's snapshot, which its item's type states as a witness of the source
/// (`rewrite_pairing_projections` in `src/ccl/subst.rs`).
#[rstest]
#[case::keys_of_a_cell(
    indoc! {r#"
        for k in keys(keyed):
            if price(k) > 0:
                lines[k] := price(k) * 2
    "#},
    None,
    60
)]
#[case::values_of_a_cell(
    indoc! {r#"
        for k in values(keyed):
            if price(k) > 0:
                lines[k] := price(k) * 2
    "#},
    None,
    60
)]
#[case::keys_of_an_entry(
    indoc! {r#"
        match groups[7]:
            case Option::some(g):
                for k in keys(g):
                    if price(k) > 0:
                        lines[k] := price(k) * 2
            case Option::none:
                _ = ()
    "#},
    Some("groups"),
    20
)]
#[case::values_of_an_entry(
    indoc! {r#"
        match groups[7]:
            case Option::some(g):
                for k in values(g):
                    if price(k) > 0:
                        lines[k] := price(k) * 2
            case Option::none:
                _ = ()
    "#},
    Some("groups"),
    20
)]
#[case::unguarded_writes_over_a_set_entry(
    indoc! {r#"
        match members[7]:
            case Option::some(s):
                for k in keys(s):
                    lines[k] := price(k) * 2
            case Option::none:
                _ = ()
    "#},
    Some("members"),
    40
)]
#[case::elements_of_a_set_entry(
    indoc! {r#"
        match members[7]:
            case Option::some(s):
                for k in keys(s):
                    if price(k) > 0:
                        lines[k] := price(k) * 2
            case Option::none:
                _ = ()
    "#},
    Some("members"),
    40
)]
fn a_loop_in_a_block_over_the_members_of_a_cell(
    #[case] block: &str,
    #[case] entry: Option<&str>,
    #[case] expected: i64,
) {
    let mut code = String::from(indoc! {r#"
        keyed: Cell(Map(Int, Int)) := box(map([(1, 1), (2, 2)]))
        groups: Cell(Map(Int, Map(Int, Int))) := empty_map()
        members: Cell(Map(Int, Set(Int))) := empty_map()
        prices: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20), (3, 30)]))
        lines: Cell(Map(Int, Int)) := empty_map()
        def price(k: Int) => Int requires Transaction:
            prices[k].unwrap_or(0)
        for x in [1]:
            with begin():
                groups[7] := box(map([(x, x) for u in [()]]))
                members[7] := box(set([x + 1 for u in [()]]))
        with begin():
    "#});
    for line in block.lines() {
        code.push_str("    ");
        code.push_str(line);
        code.push('\n');
    }
    code.push_str("sum(values(await_final(lines)))\n");
    assert!(
        planned_entry_accesses(&code).iter().any(|plan| {
            matches!(planned_observations(plan.as_ref(), "reads", "prices"), Some((0, n)) if n > 0)
        }),
        "{code}"
    );
    // The loop's lookups read `prices` at points, and an iterated entry is read at its key.
    let point_reads = planned_point_reads(&code);
    let in_loop = point_reads
        .iter()
        .find(|reads| reads.contains(&"prices".to_string()))
        .expect("the loop's writer reads `prices` at points");
    if let Some(cell) = entry {
        assert!(in_loop.contains(&cell.to_string()));
        let plans = planned_entry_accesses(&code);
        assert!(
            plans
                .iter()
                .any(|plan| planned_map_entries(plan.as_ref(), "reads", cell) == Some(1))
        );
    }
    check_scalar(&code, Value::int(expected));
}

/// Two loops of transactions in a write skew through writes into entries. Each pair of entries
/// `2𝑖` and `2𝑖 + 1` has one writer per loop, which writes `0` into its own entry through `m[𝑘]!`
/// where the other entry holds nothing at `0`. Serially exactly one of the two writes. The write
/// through an entry plans a read of the map rather than validating it whole, and the guard's
/// lookup of the other entry is observed, so the second commit of each pair is refused.
#[test]
fn entry_commits_refuse_write_skew_through_writes_into_entries() {
    let code = indoc! {r#"
        def at_zero(o: Option(Map(Int, Int))) => Int:
            match o:
                case Option::some(m): m[0].unwrap_or(0)
                case Option::none: 0
        stock: Cell(Map(Int, Map(Int, Int))) := box(map([(k, box(map([(9, 9)]))) for k in [2, 3, 4, 5, 6, 7]]))
        for x in [1, 2, 3]:
            k = x * 2
            with begin():
                if at_zero(stock[k + 1]) == 0:
                    match stock[k]:
                        case Option::some(s):
                            stock[k]![0] := 1
                        case Option::none:
                            _ = ()
        for y in [1, 2, 3]:
            k = y * 2 + 1
            with begin():
                if at_zero(stock[k - 1]) == 0:
                    match stock[k]:
                        case Option::some(s):
                            stock[k]![0] := 1
                        case Option::none:
                            _ = ()
        sum([v for m in values(await_final(stock)) for v in values(m)])
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 2);
    for plan in plans.iter().map(Option::as_ref) {
        assert!(planned_observations(plan, "reads", "stock").is_some());
    }
    check_scalar(code, Value::int(6 * 9 + 3));
}

/// Pins the refusal of a write through `m[𝑘]!` under an `if` inside the `match` arm that proves
/// `𝑘` present, where the `if`'s guard reads `m` again. The arm's fact `𝑘 ∈ keys(m)` does not reach
/// the write's checked read past that read, so inference asks for a case for `Option::none`. A
/// guard that does not read `m`, or the `if` around the `match`, is accepted
/// (`entry_commits_refuse_write_skew_through_writes_into_entries`).
#[test]
#[should_panic(expected = "a value read with no case for `Option::none`")]
fn pin_a_write_through_an_entry_under_an_if_in_the_proving_arm_is_refused() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Map(Int, Int))) := box(map([(k, box(map([(9, 9)]))) for k in [2, 3]]))
        def at_zero(o: Option(Map(Int, Int))) => Int:
            match o:
                case Option::some(m): m[0].unwrap_or(0)
                case Option::none: 0
        for k in [2, 3]:
            with begin():
                match stock[k]:
                    case Option::some(s):
                        if at_zero(stock[5 - k]) == 0:
                            stock[k]![0] := 1
                    case Option::none:
                        _ = ()
        sum([v for m in values(await_final(stock)) for v in values(m)])
    "#};
    check_scalar(code, Value::int(19));
}

/// The writer decision the transaction phase builds for `code`'s transactions, rendered: the
/// definition of each `__commits` binding.
fn commit_decisions(code: &str) -> String {
    use cambra::ccl::context::{Phase, compile_to};
    fn collect(e: &cambra::ccl::Expr, out: &mut String) {
        if let cambra::ccl::TypedExprNode::LetRec { bindings, .. } = &e.node {
            for (b, def) in bindings {
                if b.name.base() == "__commits" {
                    out.push_str(&cambra::ccl::symbolic::symbolic(def));
                    out.push('\n');
                }
            }
        }
        e.walk_children(|c| collect(c, out));
    }
    let tree =
        compile_to(&LoadedProgram::test(code), Phase::Transact).expect("the program compiles");
    let mut out = String::new();
    collect(&tree, &mut out);
    assert!(!out.is_empty(), "the program has a transaction:\n{code}");
    out
}

/// A `match` arm binds its payload once, however many of the arm's writes, feeds and guards
/// read it: the decision projects the payload out of the scrutinee in one place
/// (`ccl_utils::tag_case_to_guard_case`).
#[test]
fn a_match_arm_binds_its_payload_once() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 5), (2, 1)]))
        t: Cell(Int) := 0
        u: Cell(Int) := 0
        out = test_sink()
        for k in [1, 2, 3]:
            with begin():
                match m[k]:
                    case Option::some(p):
                        if p > 1:
                            t := t + p
                            u := u + p * 2
                            out << p
                        else:
                            t := t - p
                    case Option::none:
                        out << 0
                out << t
    "#};
    let decision = commit_decisions(&with_feed_sink(code));
    assert_eq!(
        decision.matches("variant_project(`some)").count(),
        1,
        "the payload is projected once:\n{decision}"
    );
    check_sink(
        code,
        "[`out<<(0): 5, `out<<#1(2): 0, `out<<#2(0): 5, `out<<#2(1): 4, `out<<#2(2): 4]",
    );
}

/// A binding whose type names another binding of the writer, the `match` that `unwrap_or` inlines
/// to, refined by facts about the value it matches, stays a binding and is evaluated once
/// however many reads it has (`keeps_under` in `src/ccl/mut_elim.rs`).
#[test]
fn a_binding_refined_by_an_earlier_binding_is_evaluated_once() {
    let code = indoc! {r#"
        import std::string
        t: Cell(Int) := 0
        for line in ["5", "x"]:
            n = string::parse_int(line).unwrap_or(0)
            with begin():
                t := t + n * 2 + n * 3 + n
        await_final(t)
    "#};
    let decision = commit_decisions(code);
    assert_eq!(
        decision.matches("Option::none(").count(),
        1,
        "the `match` is evaluated once:\n{decision}"
    );
    check_scalar(code, Value::int(30));
}

/// A feed under nested `if`s leaves each level as its tap, and no level gates it again: each
/// merged tuple's slot is the tap itself, with no `Bool` beside it, and the decision builds each
/// tap once, where the feed is fed. The decision holds one `` `fired `` construction per feed
/// and write whatever the depth, and no ``variant_project(`fired)`` (`WriterWalk::merge_as_tuple`
/// in `src/ccl/mut_elim.rs`).
#[test]
fn a_feed_under_nested_ifs_leaves_each_level_as_its_tap() {
    fn nested(depth: usize) -> String {
        let mut body = String::new();
        for d in 0..depth {
            let indent = "    ".repeat(d + 2);
            body.push_str(&format!(
                "{indent}v{d} = i * {f}\n{indent}x := x + v{d}\n{indent}out << v{d}\n\
                 {indent}if i > {d}:\n",
                f = d + 2
            ));
        }
        let indent = "    ".repeat(depth + 2);
        body.push_str(&format!("{indent}out << i\n"));
        formatdoc! {r#"
            x: Cell(Int) := 0
            out: Feed(Int)
            for i in [0, 1, 2, 3, 4]:
                with begin():
            {body}
            sum(out)
        "#}
    }
    for depth in [2, 4] {
        let decision = commit_decisions(&nested(depth));
        assert_eq!(
            decision.matches("variant_project(`fired)").count(),
            0,
            "no tap is gated again at depth {depth}:\n{decision}"
        );
        assert!(
            decision
                .lines()
                .filter(|l| l.contains("let __merge :"))
                .all(|l| !l.contains("Bool")),
            "a merged tuple holds no fired flag at depth {depth}:\n{decision}"
        );
        // Each level feeds `out` once and writes `x` once, and the innermost feeds `i`.
        assert!(
            decision.matches("variant_wrap(`fired)").count() <= 2 * depth + 2,
            "each feed and write builds its tap once at depth {depth}:\n{decision}"
        );
    }
    // `2𝑖` for every `𝑖`, `3𝑖` where `𝑖 > 0`, and `𝑖` where `𝑖 > 1`.
    check_scalar(&nested(2), Value::int(20 + 30 + 9));
}

/// Pins a compile panic: a cell initialized from a literal map of boxed maps of different sizes,
/// one entry of which a transaction replaces with a boxed comprehension and reads back through a
/// function, panics in instantiation (`generalize::match_direct`), because the read's sum keeps
/// two of the three candidates the generic sum states.
#[test]
#[should_panic(expected = "a sum over 2 candidates instantiates a generic sum over 3")]
fn pin_a_cell_of_boxed_maps_of_different_sizes_read_after_a_write() {
    let code = indoc! {r#"
        def size_of(s: Option(Map(Int, Int))) => Int:
            match s:
                case Option::some(m):
                    sum([1 for x in values(m)])
                case Option::none:
                    0
        members: Cell(Map(Int, Map(Int, Int))) := box(map([(1, box(map([(1, 1), (2, 2)]))), (2, box(map([(1, 1), (2, 2), (3, 3)])))]))
        i: Cell(Int) := 0
        out: Feed(Int)
        for e in [1, 2]:
            with begin():
                members[0] := box(map([(e, e) for u in [()]]))
                a = size_of(members[i])
                b = size_of(members[i])
                out << a * 10 + b
        sum(out)
    "#};
    check_scalar(code, Value::int(22));
}

#[test]
fn an_idle_arm_keeps_the_boxed_maps_candidate_in_scope() {
    let code = indoc! {r#"
        orders: Cell(Map(String, String)) := empty_map()
        index: Cell(Map(String, Map(String, Int))) := empty_map()
        for e in ["a", "b", "a"]:
            with begin():
                match orders[e]:
                    case Option::some(prev):
                        if prev == "a":
                            index[prev] := box(map([(e, 1) for u in [()]]))
                    case Option::none:
                        _ = ()
                orders[e] := e
        sum([b for s in values(await_final(index)) for b in values(s)])
    "#};
    check_scalar(code, Value::int(1));
}

#[test]
#[ignore = "planning cannot generalize the boxed map domain under curry_over"]
fn a_conditional_boxed_map_in_a_comprehension() {
    let code = indoc! {r#"
        def f(e: String) => Option(Map(String, Int)):
            Option::some(box(map([(e, 1) for u in [()]]))) if e == "a" else Option::none
        xs = [f(e) for e in ["a", "b"]]
        sum([1 for o in xs])
    "#};
    check_scalar(code, Value::int(2));
}

#[test]
fn an_abort_discards_a_variable_held_as_a_tap() {
    check_scalar(
        indoc! {r#"
        x: Cell(Int) := 0
        for i in [1, 2]:
            try:
                with begin():
                    if i > 0:
                        x := i
                    if i == 2:
                        raise i
            except Int:
                pass
        await_final(x)
    "#},
        Value::int(1),
    );
}

#[test]
fn a_binding_refined_by_a_snapshot_is_evaluated_once() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Int)) := box(map([(1, 5)]))
        t: Cell(Int) := 0
        for k in [1, 2]:
            with begin():
                n = m[k].unwrap_or(0)
                t := t + n * 2 + n * 3 + n
        await_final(t)
    "#};
    let decision = commit_decisions(code);
    assert_eq!(decision.matches("Option::none(").count(), 1, "{decision}");
    check_scalar(code, Value::int(30));
}

/// Two writers each claim a key only if the other map has no claim. A serial execution
/// leaves exactly one claim per key, including when both attempts read absence.
#[test]
fn entry_commits_refuse_write_skew_through_a_loop_lookup() {
    let code = indoc! {r#"
        left: Cell(Map(Int, Int)) := empty_map()
        right: Cell(Map(Int, Int)) := empty_map()
        for i in [1, 2, 3]:
            with begin():
                for k in [0, 1]:
                    if right[i * 2 + k].unwrap_or(0) == 0:
                        left[i * 2 + k] := 1
        for j in [1, 2, 3]:
            with begin():
                for k in [0, 1]:
                    if left[j * 2 + k].unwrap_or(0) == 0:
                        right[j * 2 + k] := 1
        sum(values(await_final(left))) + sum(values(await_final(right)))
    "#};
    let plans = planned_entry_accesses(code);
    for cell in ["left", "right"] {
        assert!(
            plans
                .iter()
                .any(|plan| { planned_observations(plan.as_ref(), "reads", cell) == Some((0, 1)) }),
            "{plans:?}"
        );
    }
    check_scalar(code, Value::int(6));
}

#[test]
fn a_loop_over_an_index_observes_quantities_at_points() {
    let code = indoc! {r#"
        index: Cell(Map(Int, Set(Int))) := empty_map()
        qty: Cell(Map(Int, Int)) := empty_map()
        lines: Cell(Map(Int, Int)) := empty_map()
        with begin():
            qty[1] := 4
            index[7] := box(set([1, 2]))
        for s in [7, 8]:
            with begin():
                match index[s]:
                    case Option::some(g):
                        for m in keys(g):
                            lines[m] := qty[m].unwrap_or(0) * 3
                    case Option::none:
                        pass
        sum(values(await_final(lines)))
    "#};
    assert!(
        planned_point_reads(code)
            .iter()
            .any(|reads| reads.iter().any(|r| r == "qty"))
    );
    let plans = planned_entry_accesses(code);
    assert!(
        plans
            .iter()
            .any(|plan| { planned_observations(plan.as_ref(), "reads", "qty") == Some((0, 1)) }),
        "{plans:?}"
    );
    check_scalar(code, Value::int(12));
}

/// A map built by a write through `m[1]!` in one arm of a `match` is placed twice: once in the
/// merge after the `match`, and once in the root of the write under the `if` after it. Each copy
/// of the write's `let __place` binds its own name (`placed_copy` in `src/ccl/mut_elim.rs`).
#[test]
fn a_written_entry_merged_after_a_match_is_read_by_a_later_write() {
    let code = indoc! {r#"
        m: Cell(Map(Int, Map(Int, Int))) := empty_map()
        out = test_sink()
        for t in [0, 1, 2]:
            with begin():
                match m[1]:
                    case Option::some(g):
                        m[1]!.remove(2)
                    case Option::none:
                        m[1] := empty_map()
                if t == 1:
                    m.remove(1)
                out << m
    "#};
    check_sink(code, "[[1: []], [], [1: []]]");
}

/// A loop in a transaction that edits a map a `match` before it wrote in both arms. The value
/// entering the loop is the merge of the arms, which the writer binds before the loop
/// (`bind_inner_seeds` in `src/ccl/mut_elim.rs`). Left in the loop's seed, it stands under the
/// loop's position, and letrec recognition refuses the seed.
#[test]
fn a_loop_after_a_match_writing_its_map_in_both_arms() {
    let code = indoc! {r#"
        src: Cell(Map(Int, Int)) := box(map([(1, 1)]))
        m: Cell(Map(Int, Map(Int, Int))) := empty_map()
        out = test_sink()
        for t in [1, 2]:
            with begin():
                match m[t]:
                    case Option::some(s):
                        m[t]![0] := 0
                    case Option::none:
                        m[t] := empty_map()
                for p in keys(src):
                    m.remove(p)
                out << m
    "#};
    check_sink(code, "[[], [2: []]]");
}

/// Two loops, each under its own `if`, edit one map in a transaction. The second loop's seed is
/// the first loop's final read, which the first `if` merges. Bound in the second `if`'s branch,
/// the seed stays bound when the branch's values are closed over its bindings
/// (`read_by_a_recurrence` in `src/ccl/mut_elim.rs`).
#[test]
fn two_loops_under_ifs_edit_one_map() {
    let code = indoc! {r#"
        src: Cell(Map(Int, Int)) := box(map([(1, 1), (2, 1)]))
        k: Cell(Int) := 1
        v: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        with begin():
            if k > 0:
                for p in keys(src):
                    v.remove(p)
            if k > 0:
                for p in keys(src):
                    v[p] := 1
            out << v
    "#};
    check_sink(code, "[[1: 1, 2: 1]]");
}

/// A group key reads the product category the transaction has just written.
#[test]
fn a_group_by_key_reads_a_cell_written_in_the_transaction() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        products: Cell(Map(Int, {price: Int, category: Int})) := empty_map()
        out = test_sink()
        def category_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    0
        for t in [1, 2]:
            with begin():
                orders[5] := (sku=1, qty=t)
                products[1] := (price=4, category=t)
                out << box([sum([o.qty for o in g]) for g in groupby(values(orders), \o -> category_of(o.sku))])
    "#};
    check_sink(code, "[[1: 1], [2: 2]]");
}

/// Pins a comprehension filter that calls a function reading a cell, inside a transaction:
/// inference resolves the comprehension's type to a sum over an A-normal-form temporary bound
/// outside the type's scope.
#[test]
#[cfg_attr(debug_assertions, should_panic(expected = "outside its telescope"))]
#[cfg_attr(not(debug_assertions), should_panic(expected = "Scope violation"))]
fn pin_a_comprehension_filter_calling_a_reading_function_in_a_transaction() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        products: Cell(Map(Int, {price: Int, category: Int})) := empty_map()
        out = test_sink()
        def category_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    0
        for t in [1, 2]:
            with begin():
                orders[5] := (sku=1, qty=t)
                products[1] := (price=4, category=t)
                out << box([o.qty for o in values(orders) if category_of(o.sku) == t])
    "#};
    check_sink(code, "[[5: 1], [5: 2]]");
}

#[test]
fn a_loop_reads_a_record_after_a_skipped_write_and_removal() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, Int)) := box(map([(2, 2), (4, 2)]))
        products: Cell(Map(Int, {price: Int, category: Int})) := box(map([(2, (price=6, category=1))]))
        v: Cell(Map(Int, Int)) := box(map([(2, 6), (4, 6)]))
        out = test_sink()
        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0
        for t in [2]:
            with begin():
                if t == 1:
                    products[2] := (price=1, category=1)
                    for r in keys(orders):
                        v[r] := price_of(2)
                if t == 2:
                    products.remove(2)
                    for r in keys(orders):
                        v[r] := price_of(2)
                out << v
    "#};
    check_sink(code, "[[2: 0, 4: 0]]");
}

/// The sink's domain still names the local binding of the final map after letrec recognition.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "is read by a type that nothing around it binds")]
fn pin_the_keys_of_a_final_map_after_a_transaction() {
    check_sink(
        indoc! {r#"
        m: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        with begin():
            m[1] := 2
        for k in keys(await_final(m)):
            out << k
    "#},
        "[1]",
    );
}

/// The outer comprehension pairs each key with a map built at that key. After inference the
/// projection of the map and the pair disagree about the map's type.
#[test]
#[should_panic(
    expected = "post-inference produced an invalid tree: [Type mismatch for projection `.1`"
)]
fn pin_a_map_of_maps_built_by_nested_comprehensions() {
    let code = indoc! {r#"
        idx: Cell(Map(Int, Map(Int, Int))) := box(map([(k, box(map([(k, k) for u in [()]]))) for k in [1, 2]]))
        out = test_sink()
        with begin():
            out << idx
    "#};
    check_sink(code, "[[1: [1: 1], 2: [2: 2]]]");
}

/// A later loop reads the merge of earlier writes. The merge contains the earlier loop,
/// which has one history however many later loops read the merge.
#[test]
fn each_conditional_loop_has_one_history() {
    let code = indoc! {r#"
        idx: Cell(Map(Int, Int)) := box(map([(1, 1)]))
        products: Cell(Map(Int, Int)) := box(map([(1, 9)]))
        prices: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        for t in [1, 2, 3]:
            with begin():
                if t == 1:
                    products[1] := t
                    for r in keys(idx):
                        prices[r] := products[r].unwrap_or(0)
                if t == 2:
                    products[1] := t
                    for r in keys(idx):
                        prices[r] := products[r].unwrap_or(0)
                if t == 3:
                    products[1] := t
                    for r in keys(idx):
                        prices[r] := products[r].unwrap_or(0)
                out << prices
    "#};
    fn histories(e: &cambra::ccl::Expr) -> usize {
        let mut count = usize::from(matches!(e.node, cambra::ccl::TypedExprNode::LetRec { .. }));
        e.walk_children(|c| count += histories(c));
        count
    }
    let mut ctx = GlobalContext::default();
    ctx.register_test_sink("out");
    let tree = ctx
        .sources_and_sinks()
        .compile_to(
            &LoadedProgram::test(code),
            cambra::ccl::context::Phase::Transact,
        )
        .unwrap();
    // The commit group and the three inner loops.
    assert_eq!(histories(&tree), 4);
    check_sink(code, "[[1: 1], [1: 2], [1: 3]]");
}

/// The second loop reads the map built by the first at the same keys.
#[test]
#[should_panic(expected = "letrec recognition: snapshot slot is not")]
fn pin_two_loops_in_one_arm_pass_a_map_from_one_to_the_other() {
    let code = indoc! {r#"
        idx: Cell(Map(Int, Int)) := box(map([(1, 1)]))
        m: Cell(Map(Int, Int)) := empty_map()
        v: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        for t in [1, 2]:
            with begin():
                if t == 1:
                    for r in keys(idx):
                        m[r] := t
                    for r in keys(idx):
                        v[r] := m[r].unwrap_or(0)
                out << v
    "#};
    check_sink(code, "[[1: 1], [1: 1]]");
}

/// Planning loses track of the first history when the second loop reads the edited map.
#[test]
#[should_panic(expected = "letrec recognition: unhandled history read")]
fn pin_a_maximum_after_removing_and_reinserting_an_entry_in_two_loops() {
    let code = indoc! {r#"
        idx: Cell(Map(Int, Int)) := box(map([(1, 1)]))
        products: Cell(Map(Int, Int)) := box(map([(1, 9)]))
        members: Cell(Map(Int, Map(Int, Int))) := empty_map()
        maxima: Cell(Map(Int, Int)) := empty_map()
        with begin():
            members[1] := box(map([(1, 9), (2, 5)]))
        out = test_sink()
        def maximum(g: Option(Map(Int, Int))) => Int:
            match g:
                case Option::some(m):
                    max([p for p in values(m)])
                case Option::none:
                    0
        for t in [1]:
            with begin():
                if t == 1:
                    for r in keys(idx):
                        match members[r]:
                            case Option::some(m):
                                members[r]!.remove(r)
                            case Option::none:
                                _ = ()
                        maxima[r] := maximum(members[r])
                    products[t] := 3
                    for r in keys(idx):
                        match members[r]:
                            case Option::some(m):
                                members[r]![r] := products[r].unwrap_or(0)
                            case Option::none:
                                _ = ()
                        maxima[r] := maximum(members[r])
                out << maxima
    "#};
    check_sink(code, "[[1: 5]]");
}

/// The inner loop updates the group at the enclosing position and reads its new maximum.
/// Skipping the loop in the next transaction leaves that maximum in place.
#[test]
fn a_group_maximum_in_a_loop_at_the_outer_position() {
    let code = indoc! {r#"
        idx: Cell(Map(Int, Int)) := box(map([(1, 1)]))
        m: Cell(Map(Int, Map(Int, Int))) := empty_map()
        v: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        for t in [1, 2]:
            with begin():
                if t == 1:
                    for r in keys(idx):
                        match m[t]:
                            case Option::some(g):
                                m[t]![r] := t
                            case Option::none:
                                m[t] := box(map([(r, t) for u in [()]]))
                        match m[t]:
                            case Option::some(g):
                                v[t] := max([p for p in values(g)])
                            case Option::none:
                                _ = ()
                out << v
    "#};
    check_sink(code, "[[1: 1], [1: 1]]");
}

// The batch loops below use identical inputs. Where a step needs its place
// in the serialization, it reads a counter in the same transaction.
#[rstest]
#[case::writer_free(indoc!{r#"
    n: Cell(Int) := 9
    out = test_sink()
    out << history(n)
"#}, "[(): []]")]
#[case::exception(indoc!{r#"
    n: Cell(Int) := 1
    out = test_sink()
    for i in [1, 1, 1]:
        try:
            with begin():
                n += i
                if n == 3:
                    raise i
        except Int:
            pass
    out << history(n)
"#}, "[(): [1: 2]]")]
#[case::denial(indoc!{r#"
    n: Cell(Int) := 1
    out = test_sink()
    for i in [1, 1, 1]:
        with begin():
            if n != 2:
                n += i
    out << history(n)
"#}, "[(): [1: 2]]")]
#[case::one_write_per_commit(indoc!{r#"
    n: Cell(Int) := 1
    out = test_sink()
    for i in [1, 1, 1]:
        with begin():
            n += i
            n += i
    out << history(n)
"#}, "[(): [1: 3, 2: 5, 3: 7]]")]
#[case::sparse(indoc!{r#"
    n: Cell(Int) := 0
    other: Cell(Int) := 0
    out = test_sink()
    for step in [1, 1, 1]:
        with begin():
            other += step
            if other != 2:
                n += other
    out << (history(n), history(other))
"#}, "[(): (_0: [1: 1, 3: 4], _1: [1: 1, 2: 2, 3: 3])]")]
#[case::product(indoc!{r#"
    n: Cell({a: Int, b: Int}) := (a=2, b=5)
    out = test_sink()
    t: Cell(Int) := 0
    for step in [1, 1, 1]:
        with begin():
            t += step
            i = t
            if i != 2:
                n.a += i
            if i != 1:
                n.b += i
    out << history(n)
"#}, "[(): [1: (a: 3, b: 5), 2: (a: 3, b: 7), 3: (a: 6, b: 10)]]")]
#[case::edits(indoc!{r#"
    m: Cell(Map(Int, Int)) := empty_map()
    out = test_sink()
    t: Cell(Int) := 0
    for step in [1, 1]:
        with begin():
            t += step
            i = t
            m[8] := i
            m[i] := i * 2
    out << history(m)
"#}, "[(): [1: [1: 2, 8: 1], 2: [1: 2, 2: 4, 8: 2]]]")]
#[case::sum(indoc!{r#"
    n: Cell(Int) := 3
    out = test_sink()
    for i in [1, 1]:
        with begin():
            n += i
    out << sum([v for v in history(n)])
"#}, "[(): 9]")]
fn cell_history(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

#[rstest]
#[case::direct("n")]
#[case::ref_history("ref(n)")]
fn cell_history_prefix_and_a_loop_advance_while_the_source_is_live(#[case] operand: &str) {
    let code = indoc! {r#"
        n: Cell(Int) := 1
        other: Cell(Int) := 0
        for x in source1():
            with begin():
                other += x
                if x != 2:
                    n += x
        updates: Feed(_)
        for v in history(operand):
            updates << v * 2
        (history(operand), updates)
    "#}
    .replace("operand", operand);
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(&code);
    let mut runner = crate::it::serving::ProgramRunner::new(
        compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded),
    );
    for i in 1..=3 {
        let pos = Value::UInt(i - 1);
        {
            let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
            input.add_data(&[(pos.clone(), Value::int(i as i64))]);
            input.set_yield_predicate(Predicate::at_or_below(pos));
        }
        let tile = runner.run();
        let Tile::Record { fields, .. } = &tile else {
            panic!("expected both history and loop output, got {tile:?}")
        };
        for (field, scale) in [("_0", 1), ("_1", 2)] {
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = &fields[field]
            else {
                panic!("expected a collection, got {tile:?}")
            };
            assert_eq!(domain.len(), if i == 3 { 2 } else { 1 }, "{tile:?}");
            assert_eq!(domain.index_at(0), Value::UInt(1));
            assert_eq!(codomain.index_at(0), Value::int(2 * scale));
            if i == 3 {
                assert_eq!(domain.index_at(1), Value::UInt(3));
                assert_eq!(codomain.index_at(1), Value::int(5 * scale));
            }
            assert!(domain_predicate.contains(&Value::UInt(i)), "{tile:?}");
            assert!(!domain_predicate.contains(&Value::UInt(i + 1)), "{tile:?}");
        }
    }
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert!(runner.run().is_terminal());
}

#[test]
fn cell_history_closes_without_its_live_store_mate() {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for x in [1, 2]:
            with begin():
                a += x
                b += x
        for x in source1():
            with begin():
                b += x
        (history(a), history(b))
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src);
    let loaded = LoadedProgram::test(code);
    let mut runner = crate::it::serving::ProgramRunner::new(
        compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded),
    );
    let Tile::Record { fields, .. } = runner.run() else {
        panic!("expected two histories")
    };
    assert!(fields["_0"].is_terminal());
    assert!(!fields["_1"].is_terminal());
}

#[test]
fn cell_history_unrelated_writers_never_share_a_position() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        with begin():
            a += 1
        with begin():
            b += 1
        out = test_sink()
        out << sum([1 if i == j else 0 for i in keys(history(a)) for j in keys(history(b))])
    "#},
        "[(): 0]",
    );
}

#[test]
fn cell_history_realm_keys_are_distinct() {
    check_compile_error(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int, Audit) := 0
        with begin():
            a += 1
        with begin(Audit):
            b += 2
        h = history(b)
        [h[k] for k in keys(history(a))]
    "#},
        "Txn",
    );
}

#[test]
fn cell_history_cross_realm_comparison() {
    check_compile_error(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int, Audit) := 0
        with begin():
            a += 1
        with begin(Audit):
            b += 2
        [i == j for i in keys(history(a)) for j in keys(history(b))]
    "#},
        "Txn",
    );
}
#[test]
fn cell_history_lookup_in_the_same_realm() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        out = test_sink()
        with begin():
            a += 1
            b += 2
        h = history(b)
        out << [h[k] for k in keys(history(a))]
    "#},
        "[(): [1: Option::some(2)]]",
    );
}

#[test]
fn cell_history_requires_a_root() {
    check_compile_error(
        indoc! {r#"
        history(42)
    "#},
        "is not declared as a root cell",
    );
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 0
        with begin():
            a += sum([v for v in history(a)])
    "#},
        "history is read outside a transaction",
    );
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 0
        final = await_final(a)
        (history(a), final)
    "#},
        "unreferenceable",
    );
}

#[test]
fn cell_history_keys_compare_by_commit_order() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        out = test_sink()
        for n in [1, 1]:
            with begin():
                a += 1
                if a == 2:
                    b += n
        out << [(i == j, i < j) for i in keys(history(a)) for j in keys(history(b))]
    "#},
        "[(): [(_0: 1, _1: 2): (_0: false, _1: true), (_0: 2, _1: 2): (_0: true, _1: false)]]",
    );
}

#[test]
fn cell_history_never_equates_a_tick_with_an_integer() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 0
        with begin():
            a += 1
        [k == 1 for k in keys(history(a))]
    "#},
        "Txn",
    );
}

#[test]
fn cell_history_orders_a_loop_by_commit_position() {
    check_scalar(
        indoc! {r#"
        a: Cell(Int) := 0
        for x in [1, 1, 1]:
            with begin():
                a += x
        acc := 0
        for v in history(a):
            acc := 10 * acc + v
        acc
    "#},
        Value::int(123),
    );
}

#[test]
fn cell_history_unread_does_not_pin_the_store() {
    let peak = peak_held_values(
        indoc! {r#"
        a: Cell(Int) := 0
        for x in source1():
            with begin():
                a += x
        unused = history(a)
        await_final(a)
    "#},
        64,
    );
    assert!(peak["Commit"] <= 7, "{peak:?}");
}

#[test]
fn cell_history_keys_crossing_a_store_scope() {
    let result = run_pipeline(indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        with begin():
            a += 1
            b += 2
        h = history(b)
        [h[k] for k in keys(history(a))]
    "#});
    assert!(result.is_terminal());
}

#[test]
fn cell_history_cannot_feed_its_own_store() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 0
        with begin():
            a += 1
        for x in history(a):
            with begin():
                a += x
    "#},
        "iteration source depends on `history(a)`",
    );
}

#[test]
fn cell_history_after_inlining_is_read_outside_the_block() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 0
        def versions():
            history(a)
        with begin():
            a += sum([v for v in versions()])
    "#},
        "history is read outside a transaction",
    );
}

#[test]
fn cell_history_drives_a_different_store() {
    check_scalar(
        indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        for step in [1, 1, 1]:
            with begin():
                a += step
        for x in history(a):
            with begin():
                b += x
        await_final(b)
    "#},
        Value::int(6),
    );
}

#[test]
fn cell_history_compound_positions_keep_their_realms() {
    check_compile_error(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int, Audit) := 0
        with begin():
            a += 1
        with begin(Audit):
            b += 2
        [(i, 1) == (j, 1) for i in keys(history(a)) for j in keys(history(b))]
    "#},
        "Txn",
    );
}

#[test]
fn a_transaction_writer_iterates_over_a_boxed_map() {
    check_scalar(
        indoc! {r#"
        m = box(map([(8, 3), (5, 4)]))
        n: Cell(Int) := 0
        for x in m:
            with begin():
                n += x
        await_final(n)
    "#},
        Value::int(7),
    );
}

/// An inlined read of the map can supply the caller's lookup. A clause reading
/// the whole map has an independent obligation even if the body reads it too.
#[rstest]
#[case::point("", "", true)]
#[case::inner(", ReadCell(stock)", "", false)]
#[case::wildcard(", ReadCell(*)", "", false)]
#[case::outer("", ", ReadCell(stock)", false)]
fn a_returned_map_supplies_the_callers_lookup(
    #[case] inner: &str,
    #[case] outer: &str,
    #[case] point: bool,
) {
    let code = formatdoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        total: Cell(Int) := 0
        def read() => Map(Int, Int) requires Transaction{inner}:
            stock
        def qty(k: Int) => Int requires Transaction{outer}:
            m = read()
            match m[k]:
                case Option::some(n): n
                case Option::none: 0
        for q in [1, 2]:
            with begin():
                total += qty(q)
        await_final(total)
    "#};
    let points = planned_point_reads(&code);
    let plans = planned_entry_accesses(&code);
    let reads = planned_observations(plans[0].as_ref(), "reads", "stock");
    assert_eq!(points[0].iter().any(|n| n == "stock"), point);
    assert_eq!(reads, point.then_some((1, 0)));
    check_scalar(&code, Value::int(30));
}

/// The same value is both indexed and traversed. Its root must still be validated whole.
#[test]
fn a_returned_map_used_whole_through_an_alias() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        total: Cell(Int) := 0
        def read() => Map(Int, Int) requires Transaction:
            stock
        for q in [1, 2]:
            with begin():
                m = read()
                n = m
                total += m[q].unwrap_or(0) + sum(values(n))
        await_final(total)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        None
    );
    assert!(planned_point_reads(code)[0].is_empty());
    check_scalar(code, Value::int(90));
}

#[test]
fn a_returned_map_keeps_a_partial_key_under_its_guard() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(5, 9)]))
        total: Cell(Int) := 0
        def read() => Map(Int, Int) requires Transaction:
            stock
        for d in [0, 2]:
            with begin():
                total += (read()[10 // d].unwrap_or(0) if d > 0 else 1)
        await_final(total)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        None
    );
    check_scalar(code, Value::int(10));
}

#[rstest]
#[case::one("read()[next_key(&calls)]")]
#[case::several("stock[step(1, &calls)]")]
fn a_returned_map_evaluates_an_effectful_key_once(#[case] lookup: &str) {
    let code = formatdoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        calls: Cell(Int) := 0
        total: Cell(Int) := 0
        def read() => Map(Int, Int) requires Transaction:
            stock
        def next_key(c: Mut(Int)) => Int:
            c += 1
            c
        def step(n: Int, c: Mut(Int)) => Int:
            c += n
            c
        for q in [1, 2]:
            with begin():
                total += {lookup}.unwrap_or(0)
        await_final(total) + await_final(calls)
    "#};
    check_scalar(&code, Value::int(32));
}

/// A helper reading the current map sees the edit inside the transaction.
/// Only the first and last edit and their replies survive.
#[test]
fn a_returned_map_observes_the_edit_and_respects_abort() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := empty_map()
        total: Cell(Int) := 0
        def read() => Map(Int, Int) requires Transaction:
            stock
        for q in [1, 2, 3]:
            try:
                with begin():
                    stock[q] := q
                    total += read()[q].unwrap_or(0)
                    if q == 2:
                        raise q
            except Int:
                pass
        await_final(total) * 10 + sum(await_final(stock))
    "#};
    check_scalar(code, Value::int(44));
}

#[test]
fn a_returned_map_keeps_a_declared_reference_read() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 10), (2, 20)]))
        total: Cell(Int) := 0
        def read(r: Ref(Map(Int, Int))) => Map(Int, Int) requires Transaction, ReadCell(*r):
            stock
        for k in [1, 2]:
            with begin():
                total += read(ref(stock))[k].unwrap_or(0)
        await_final(total)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        None
    );
    assert!(planned_point_reads(code)[0].is_empty());
    check_scalar(code, Value::int(30));
}

#[rstest]
#[case::writer_free(indoc!{r#"
    a: Cell(Int) := 7
    out = test_sink()
    out << (history(ref(a)), await_final(ref(a)))
"#}, "[(): (_0: [], _1: 7)]")]
#[case::selected_after_writes(indoc!{r#"
    a: Cell(Int) := 5
    b: Cell(Int) := 0
    flag: Cell(Int) := 1
    for n in [1, 1, 1]:
        with begin():
            flag += n
            b += n
            if b != 2:
                a += n
                a += n
    r = ref(a) if await_final(flag) == 4 else ref(b)
    out = test_sink()
    out << (history(r), await_final(r))
"#}, "[(): (_0: [1: 7, 3: 9], _1: 9)]")]
#[case::through_parameter(indoc!{r#"
    a: Cell(Int) := 1
    b: Cell(Int) := 5
    def observe(r: Ref(Int)):
        (history(r), await_final(r))
    with begin():
        a += 1
        b += 3
    out = test_sink()
    out << observe(ref(b))
"#}, "[(): (_0: [1: 8], _1: 8)]")]
#[case::each_reference(indoc!{r#"
    a: Cell(Int) := 1
    b: Cell(Int) := 5
    with begin():
        a += 1
        b += 3
    out = test_sink()
    out << [sum([v for v in history(r)]) for r in [ref(a), ref(b)]]
"#}, "[(): [2, 8]]")]
fn ref_history(#[case] source: &str, #[case] expected: &str) {
    check_sink(source, expected);
}

#[test]
fn ref_history_consumes_the_target_only_on_await() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 1
        r = ref(a)
        final = await_final(r)
        (history(a), final)
    "#},
        "unreferenceable",
    );
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 1
        r = ref(a)
        final = await_final(a)
        (history(r), final)
    "#},
        "unreferenceable",
    );
}

#[test]
fn ref_history_observes_each_store() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 1
        b: Cell(Int) := 2
        with begin():
            a += 1
        with begin():
            b += 1
        out = test_sink()
        out << [sum([x for x in history(r)]) for r in [ref(a), ref(b)]]
    "#},
        "[(): [2, 3]]",
    );
}

#[rstest]
#[case::finite(1, true)]
#[case::live(0, false)]
fn ref_history_closes_only_for_the_selected_cell(#[case] select: i64, #[case] terminal: bool) {
    let code = indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        flag: Cell(Int) := 0
        with begin():
            a += 2
            b += 3
        for x in source1():
            with begin():
                b += x
        with begin():
            flag += select
        r = ref(a) if await_final(flag) == 1 else ref(b)
        (history(r), await_final(r))
    "#}
    .replace("select", &select.to_string());
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(&code);
    let mut runner = crate::it::serving::ProgramRunner::new(
        compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded),
    );
    let Tile::Record { fields, .. } = runner.run() else {
        panic!("expected a history and final value")
    };
    assert_eq!(fields["_0"].is_terminal(), terminal);
    assert_eq!(fields["_1"].is_terminal(), terminal);
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert!(runner.run().is_terminal());
}

#[test]
fn ref_history_of_a_public_address() {
    let inventory = indoc! {"
        stock: Cell(Int) := 4
        pub address = ref(stock)
        with begin():
            stock += 2
    "};
    let root = indoc! {"
        run inventory
        sum([v for v in history(inventory::address)]) + await_final(inventory::address)
    "};
    check_program_scalar(
        &super::modules::program(root, &[("inventory", inventory)]),
        Value::int(12),
    );
}

#[test]
fn ref_history_keeps_the_targets_realm() {
    check_compile_error(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int, Audit) := 0
        with begin():
            a += 1
        with begin(Audit):
            b += 2
        h = history(ref(b))
        [h[k] for k in keys(history(ref(a)))]
    "#},
        "Txn",
    );
}

#[test]
fn ref_history_retains_earlier_versions_for_late_requests() {
    let code = indoc! {r#"
        a: Cell(Int) := 1
        b: Cell(Int) := 5
        for n in [1, 1]:
            with begin():
                a += n
                b += n
        result: Feed(_)
        for x in source1():
            r = ref(a) if x == 0 else ref(b)
            result << sum([v for v in history(r)])
        result
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let mut runner = crate::it::serving::ProgramRunner::new(
        compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded),
    );
    assert!(!runner.run().is_terminal());
    for (i, expected) in [5, 13, 5].into_iter().enumerate() {
        let pos = Value::UInt(i as u64);
        {
            let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
            input.add_data(&[(pos.clone(), Value::int((i % 2) as i64))]);
            input.set_yield_predicate(Predicate::at_or_below(pos));
        }
        let mut tile = runner.run();
        tile.compact();
        let Tile::DataFunction {
            domain, codomain, ..
        } = &tile
        else {
            panic!("expected a result collection, got {tile:?}")
        };
        let row = (0..domain.len())
            .find(|&j| domain.index_at(j) == Value::UInt(i as u64))
            .expect("a late request receives the whole selected history");
        assert_eq!(codomain.index_at(row), Value::int(expected), "{tile:?}");
    }
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert!(runner.run().is_terminal());
}

#[test]
fn ref_history_await_inside_a_call_still_requires_an_outside_read() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 1
        b: Cell(Int) := 0
        def finish(r: Ref(Int)):
            await_final(r)
        with begin():
            b += finish(ref(a))
        await_final(b)
    "#},
        "would wait on the commit history that transaction extends",
    );
}

#[test]
fn ref_history_requires_a_known_realm_for_the_clock() {
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 5
        def versions(r):
            history(r)
        with begin():
            a += 1
        versions(ref(a))
    "#},
        "history needs the reference's realm",
    );
}

#[test]
fn ref_history_a_loop_over_a_named_choice() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 5
        b: Cell(Int) := 0
        for n in [1, 1, 1]:
            with begin():
                b += n
                if b != 2:
                    a += n
                    a += n
        r = ref(a) if True else ref(b)
        h = history(r)
        out = test_sink()
        for v in h:
            out << v
    "#},
        "[1: 7, 3: 9]",
    );
}

/// Pin the current distinction while the rule for taking an address after an
/// await is open. A fresh address and a saved one both denote the same site.
/// Neither allows another observation.
#[test]
fn ref_history_address_identity_after_an_await() {
    check_scalar(
        indoc! {r#"
        a: Cell(Int) := 7
        r = ref(a)
        v = await_final(a)
        s = ref(a)
        v if s == r else 0
    "#},
        Value::int(7),
    );
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 7
        v = await_final(a)
        (v, history(ref(a)))
    "#},
        "unreferenceable",
    );
    check_compile_error(
        indoc! {r#"
        a: Cell(Int) := 7
        r = ref(a)
        v = await_final(r)
        (v, await_final(r))
    "#},
        "unreferenceable",
    );
}

#[test]
fn ref_history_an_unused_read_does_not_retain_versions() {
    let peak = peak_held_values(
        indoc! {r#"
        a: Cell(Int) := 0
        for x in source1():
            with begin():
                a += x
        r = ref(a)
        unused = history(r)
        await_final(r)
    "#},
        64,
    );
    assert!(peak["Commit"] <= 7, "{peak:?}");
}

/// Distinct commits in either order, with a shared position for a multi-cell write.
#[test]
fn realm_clock_independent_writers_share_one_order() {
    let tile = run_pipeline(indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 1
        c: Cell(Int) := 2
        with begin():
            a += 1
            c += 1
        with begin():
            b += 1
        (history(a), history(b), history(c))
    "#});
    assert!(tile.is_terminal(), "{tile:?}");
    let Tile::Record { fields, .. } = tile else {
        panic!("three histories")
    };
    let position = |name: &str, value: i64| {
        let Tile::DataFunction {
            domain, codomain, ..
        } = &fields[name]
        else {
            panic!("a history")
        };
        assert_eq!(domain.len(), 1);
        assert_eq!(codomain.index_at(0), Value::int(value));
        domain.index_at(0)
    };
    let a = position("_0", 1);
    let b = position("_1", 2);
    assert_eq!(a, position("_2", 3));
    assert!(matches!(
        (a, b),
        (Value::UInt(1), Value::UInt(2)) | (Value::UInt(2), Value::UInt(1))
    ));
}

#[test]
fn realm_clock_a_final_value_can_seed_a_later_group() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 1
        for n in [1, 1]:
            with begin():
                a += n
        h = history(a)
        b: Cell(Int) := await_final(a)
        with begin():
            b += 4
        out = test_sink()
        out << (h, history(b))
    "#},
        "[(): (_0: [1: 2, 2: 3], _1: [3: 7])]",
    );
}

#[test]
fn realm_clock_a_history_can_drive_another_writer() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 1
        b: Cell(Int) := 5
        with begin():
            a += 2
        for x in history(a):
            with begin():
                b += x
        out = test_sink()
        out << (history(a), history(b))
    "#},
        "[(): (_0: [1: 3], _1: [2: 8])]",
    );
}

#[test]
fn realm_clock_a_named_realm_keeps_its_own_sequence() {
    check_sink(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int, Audit) := 1
        with begin():
            a += 1
        with begin(Audit):
            b += 2
        out = test_sink()
        out << (history(a), history(b))
    "#},
        "[(): (_0: [1: 1], _1: [1: 3])]",
    );
}

#[test]
fn realm_clock_an_idle_writer_settles_gaps_without_closing() {
    let code = indoc! {r#"
        a: Cell(Int) := 1
        b: Cell(Int) := 5
        with begin():
            a += 2
        for x in source1():
            with begin():
                if x != 2:
                    b += x
        (history(a), history(b))
    "#};
    let mut ctx = GlobalContext::default();
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let loaded = LoadedProgram::test(code);
    let mut runner = crate::it::serving::ProgramRunner::new(
        compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded),
    );
    for i in 0..=3 {
        if i > 0 {
            let pos = Value::UInt(i - 1);
            let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
            input.add_data(&[(pos.clone(), Value::int(i as i64))]);
            input.set_yield_predicate(Predicate::at_or_below(pos));
        }
        let tile = runner.run();
        let Tile::Record { fields, .. } = &tile else {
            panic!("two histories")
        };
        assert!(fields["_0"].is_terminal(), "{tile:?}");
        assert!(!fields["_1"].is_terminal(), "{tile:?}");
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = &fields["_1"]
        else {
            panic!("a history")
        };
        assert_eq!(domain.len(), [0, 1, 1, 2][i as usize], "{tile:?}");
        assert!(domain_predicate.contains(&Value::UInt(i + 1)), "{tile:?}");
        assert!(!domain_predicate.contains(&Value::UInt(i + 2)), "{tile:?}");
        if i > 0 {
            assert_eq!(domain.index_at(0), Value::UInt(2));
            assert_eq!(codomain.index_at(0), Value::int(6));
        }
        if i == 3 {
            assert_eq!(domain.index_at(1), Value::UInt(4));
            assert_eq!(codomain.index_at(1), Value::int(9));
        }
    }
    src.write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    assert!(runner.run().is_terminal());
}

#[test]
fn realm_clock_a_committed_exception_leaves_a_gap_for_a_later_store() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 1
        for x in [1, 1, 1]:
            try:
                with begin():
                    a += x
                    if a == 3:
                        raise x
            except Int:
                pass
        b: Cell(Int) := await_final(a)
        with begin():
            b += 1
        out = test_sink()
        out << history(b)
    "#},
        "[(): [4: 3]]",
    );
}

#[test]
fn realm_clock_a_read_only_transaction_precedes_its_reply_consumer() {
    check_sink(
        indoc! {r#"
        a: Cell(Int) := 7
        b: Cell(Int) := 8
        replies: Feed(_)
        with begin():
            replies << a
        for n in replies:
            with begin():
                b += n
        out = test_sink()
        out << history(b)
    "#},
        "[(): [2: 15]]",
    );
}

#[test]
fn realm_clock_identically_named_cells_in_two_runs_are_distinct() {
    let store = indoc! {"
        stock: Cell(Int) := 4
        pub address = ref(stock)
        with begin():
            stock += 2
    "};
    let root = indoc! {"
        run east
        run west
        x = history(east::address)
        y = history(west::address)
        sum(x) + sum(y) + sum([1 if i == j else 0 for i in keys(x) for j in keys(y)])
    "};
    check_program_scalar(
        &super::modules::program(root, &[("east", store), ("west", store)]),
        Value::int(12),
    );
}

#[test]
fn realm_clock_a_writer_can_consume_earlier_positions_in_order() {
    check_scalar(
        indoc! {r#"
        a: Cell(Int) := 0
        copied: Cell(Int) := 0
        for n in [1, 1, 1]:
            with begin():
                a += n
        for x in history(a):
            with begin():
                copied := 10 * copied + x
        await_final(copied)
    "#},
        Value::int(123),
    );
}

/// A sparse history carries one row for each successful writing commit. The digits in
/// each row are the two source values after that commit. The target must append the rows
/// in commit order even when the same history has gaps.
#[test]
fn a_transaction_loop_installs_committed_rows_in_position_order() {
    check_scalar(
        indoc! {r#"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        rows: Cell({a: Int, b: Int}) := (a=0, b=0)
        installed: Cell(Int, Audit) := 0
        for step in [1, 1, 1, 1]:
            with begin():
                a += step
                if a != 2:
                    b += step
                    rows := (a=a, b=b)
        for row in history(rows):
            with begin(Audit):
                installed := installed * 100 + 10 * row.a + row.b
        await_final(installed)
    "#},
        Value::int(113243),
    );
}

#[test]
#[should_panic(expected = "proving lookup membership")]
fn pin_a_history_looked_up_at_its_own_positions() {
    check_scalar(
        indoc! {r#"
        a: Cell(Int) := 0
        b: Cell(Int) := 0
        with begin():
            a += 1
        h = history(a)
        for p in keys(h):
            x = h[p]!
            with begin():
                b += x
        await_final(b)
    "#},
        Value::int(1),
    );
}

#[test]
fn a_loop_over_distinct_positions_reads_just_the_entries_it_writes() {
    let code = indoc! {"
        stock: Cell(Map(Int,Int)) := box(map([(1,2)]))
        changes: Map(Int, Int) = box(map([(1,7),(2,8)]))
        with begin():
            for k in keys(changes):
                stock[k] := stock[k].unwrap_or(0) + 1
        sum(values(await_final(stock)))
    "};
    let plans = planned_entry_accesses(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "stock"),
        Some((0, 1))
    );
    assert_eq!(
        planned_observations(plans[0].as_ref(), "writes", "stock"),
        Some((0, 0))
    );
    assert_eq!(planned_point_reads(code)[0], ["stock"]);
    check_scalar(code, Value::int(4));
}

/// An inferred key type loses its upper bound where an annotation on the map works.
#[test]
#[should_panic(expected = "Type mismatch for keyed write key")]
fn pin_inferred_keys_in_a_loop_over_distinct_positions() {
    check_scalar(
        indoc! {"
        stock: Cell(Map(Int,Int)) := empty_map()
        changes = box(map([(1,7),(2,8)]))
        with begin():
            for k in keys(changes):
                stock[k] := 1
        sum(values(await_final(stock)))
    "},
        Value::int(2),
    );
}

#[rstest]
#[case::repeated_values("[1,1]", "stock[k] := stock[k].unwrap_or(0) + 1", 4)]
#[case::other_position("keys(changes)", "stock[k] := stock[1].unwrap_or(0) + 1", 7)]
#[case::after_write(
    "keys(changes)",
    "stock[k] := 4
        stock[k] := stock[k].unwrap_or(0) + 1",
    10
)]
fn a_loop_over_distinct_positions_requires_independent_reads(
    #[case] source: &str,
    #[case] write: &str,
    #[case] expected: i64,
) {
    let code = indoc! {"
        stock: Cell(Map(Int,Int)) := box(map([(1,2)]))
        changes: Map(Int, Int) = box(map([(1,7),(2,8)]))
        with begin():
            for k in SOURCE:
                WRITE
        sum(values(await_final(stock)))
    "}
    .replace("SOURCE", source)
    .replace("WRITE", write);
    let plans = planned_entry_accesses(&code);
    assert_ne!(
        planned_observations(plans[0].as_ref(), "writes", "stock"),
        Some((0, 0))
    );
    check_scalar(&code, Value::int(expected));
}

/// A binding read as a projected write's key must precede the consuming store.
#[test]
#[should_panic(expected = "splice_stores: key escaped its binder")]
fn pin_a_final_value_as_a_later_stores_entry_key() {
    check_scalar(
        indoc! {"
        orders: Cell(Map(Int,Int)) := box(map([(1,4)]))
        other: Cell(Int) := 0
        with begin():
            other += 1
        key = await_final(other)
        with begin():
            orders[key] := 9
        sum(values(await_final(orders)))
    "},
        Value::int(9),
    );
}

/// The channel a later writer loops over must stay in scope of its contributor.
#[test]
#[should_panic(expected = "channelize: __to_keys_in_0 escaped its binder")]
fn pin_a_feed_from_a_later_declared_store_as_an_entry_source() {
    check_scalar(
        indoc! {"
        orders: Cell(Map(Int,Int)) := box(map([(1,4)]))
        other: Cell(Int) := 0
        keys_in: Feed(_)
        with begin():
            other += 1
            keys_in << other
        for key in keys_in:
            with begin():
                orders[key] := 9
        sum(values(await_final(orders)))
    "},
        Value::int(9),
    );
}

/// The product check now accepts the bound, and the release build prints 4.
/// The debug scope check still finds a reference to the inner batch after letrec.
#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "post-letrec: `batch` is read by a type")
)]
fn pin_cell_history_an_effect_inside_a_loop_over_a_map_snapshot() {
    let dir = crate::it::cli::ScratchDir::new();
    let path = dir.write(
        "snapshot.cambra",
        indoc! {"
        import std::io::stdout
        import std::string
        stock: Cell(Map(Int, Int)) := empty_map()
        with begin():
            stock[1] := 4
        for batch in history(stock):
            for change in batch:
                stdout::writeln(string::from_int(change))
    "},
    );
    let output = crate::it::cli::command().arg(path).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"4\n");
}
