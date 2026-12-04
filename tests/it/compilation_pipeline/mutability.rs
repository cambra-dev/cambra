//! Mutation loops: loop-carried accumulators, multi-accumulator loops, and
//! feeds interleaved with mutations.

use std::collections::HashMap;
use std::time::Duration;

use bit_set::BitSet;
use indoc::indoc;

use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program, render_errors};
use cambra::ccl::load::LoadedProgram;
use cambra::interpreter::{ColumnValue, Consumer, Predicate, Tile, Value};
use rstest_log::rstest;

use super::helpers::*;

#[test]
fn nested_whole_borrowed_writes_reach_the_continuation() {
    check_scalar(
        indoc! {r#"
        def bump(x: Mut(Int)):
            x += 1
        def edit(x: Mut(Int)):
            bump(&x)
            x += 3
        x: Mut(Int) := 2
        edit(&x)
        x
    "#},
        Value::int(6),
    );
}

#[rstest]
#[case::field(indoc! {r#"
    def bump(x: Mut(Int)):
        x += 1
    r: Mut({a: Int, b: Int}) := (a=2, b=5)
    bump(&r.a)
    r.a * 10 + r.b
"#}, 35)]
#[case::nested_reborrow(indoc! {r#"
    def bump(x: Mut(Int)):
        x += 1
    def edit(r: Mut({a: Int, b: Int})):
        bump(&r.a)
        r.b += 3
    r: Mut({p: {a: Int, b: Int}, q: Int}) := (p=(a=2,b=5),q=7)
    edit(&r.p)
    r.p.a * 100 + r.p.b * 10 + r.q
"#}, 387)]
#[case::disjoint_fields(indoc! {r#"
    def swap(a: Mut(Int), b: Mut(Int)):
        first = a
        a := b
        b := first
    r: Mut({a: Int, b: Int}) := (a=2, b=5)
    swap(&r.a, &r.b)
    r.a * 10 + r.b
"#}, 52)]
#[case::index(indoc! {r#"
    def bump(x: Mut(Int)):
        x += 1
    r: Mut(Array(2, Int)) := [4, 5]
    bump(&r[0])
    r[0]! * 10 + r[1]!
"#}, 55)]
#[case::disjoint_indices(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 3
    r: Mut(Array(2, Int)) := [4, 5]
    f(&r[0], &r[1])
    r[0]! * 10 + r[1]!
"#}, 58)]
#[case::guarded_distinct_indices(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 3
    def edit_indices(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        r: Mut(Array(2, Int)) := [4, 5]
        a = i
        b = j
        if a != b:
            f(&r[a], &r[b])
        r[0]! * 10 + r[1]!
    edit_indices(0, 1)
"#}, 58)]
#[case::else_of_equal_indices(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 3
    def edit_indices(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        r: Mut(Array(2, Int)) := [4, 5]
        a = i
        b = j
        if a == b:
            r[a]! += 100
        else:
            f(&r[a], &r[b])
        r[0]! * 10 + r[1]!
    edit_indices(0, 1)
"#}, 58)]
#[case::index_evaluated_once(indoc! {r#"
    def pick(c: Mut(Int)) => {Int where _ == 0}:
        c += 1
        0
    def bump(a: Mut(Int)):
        a += 1
        a += 2
    calls: Mut(Int) := 0
    r: Mut(Array(2, Int)) := [4, 5]
    bump(&r[pick(&calls)])
    calls * 100 + r[0]! * 10 + r[1]!
"#}, 175)]
#[case::transaction(indoc! {r#"
    def bump(x: Mut(Int)):
        x += 1
    r: Cell({a: Int, b: Int}) := (a=2, b=5)
    with begin():
        bump(&r.a)
    result = await_final(r)
    result.a * 10 + result.b
"#}, 35)]
fn projected_loans(#[case] program: &str, #[case] expected: i64) {
    check_scalar(program, Value::int(expected));
}

#[rstest]
#[case::same_field(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 2
    r: Mut({a: Int, b: Int}) := (a=2, b=5)
    f(&r.a, &r.a)
    r
"#}, "reached twice")]
#[case::prefix(indoc! {r#"
    def f(a: Mut({x: Int}), b: Mut(Int)):
        a.x += 1
        b += 2
    r: Mut({a: {x: Int}}) := (a=(x=2))
    f(&r.a, &r.a.x)
    r
"#}, "reached twice")]
#[case::same_index(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 2
    r: Mut(Array(2, Int)) := [4, 5]
    f(&r[0], &r[0])
    r
"#}, "reached twice")]
#[case::unproven_indices(indoc! {r#"
    def f(a: Mut(Int), b: Mut(Int)):
        a += 1
        b += 2
    def edit_indices(i: {Int where 0 <= _ and _ < 2}, j: {Int where 0 <= _ and _ < 2}):
        r: Mut(Array(2, Int)) := [4, 5]
        f(&r[i], &r[j])
        r
    edit_indices(0, 1)
"#}, "reached twice")]
#[case::partial_map(indoc! {r#"
    def bump(a: Mut(Int)):
        a += 1
    r: Mut(Map(Int, Int)) := box(map([(1, 2)]))
    bump(&r[1])
    r
"#}, "proof that the key is present")]
#[case::outside_array(indoc! {r#"
    def bump(a: Mut(Int)):
        a += 1
    r: Mut(Array(2, Int)) := [4, 5]
    bump(&r[3])
    r
"#}, "keyed loan key")]
fn projected_loans_reject_invalid_places(#[case] program: &str, #[case] message: &str) {
    expect_place_error(program, message);
}

#[rstest]
#[case::nested_record(indoc! {r#"
    r: Mut({a: {x: Int, y: Int}, b: Int}) := (a=(x=1, y=2), b=3)
    saved = r
    r.a.x := 7
    r.a.x += 2
    r.b := 4
    saved.a.x * 1000 + r.a.x * 100 + r.a.y * 10 + r.b
"#}, 1924)]
#[case::tuple(indoc! {r#"
    p: Mut({Int, {x: Int, y: Int}}) := (1, (x=2, y=3))
    p.1.x := 9
    p.0 += 4
    p.0 + p.1.x + p.1.y
"#}, 17)]
#[case::loop_write(indoc! {r#"
    r: Mut({a: Int, b: Int}) := (a=0, b=9)
    for i in [1, 2, 3]:
        r.a += i
    r.a * 10 + r.b
"#}, 69)]
#[case::borrowed_root(indoc! {r#"
    def bump(r: Mut({a: Int, b: Int}), n: Int):
        r.a += n
    r: Mut({a: Int, b: Int}) := (a=2, b=5)
    bump(&r, 3)
    r.a * 10 + r.b
"#}, 55)]
#[case::indexed_compound(indoc! {r#"
    r: Mut(Array(2, Int)) := [4, 5]
    r[0]! += 3
    r[0]! * 10 + r[1]!
"#}, 75)]
#[case::key_evaluated_once(indoc! {r#"
    def pick(c: Mut(Int)) => {Int where _ == 0}:
        c += 1
        0
    calls: Mut(Int) := 0
    r: Mut(Array(2, Int)) := [4, 5]
    r[pick(&calls)]! += 3
    calls * 100 + r[0]! * 10 + r[1]!
"#}, 175)]
#[case::inferred_field_types(indoc! {r#"
    r: Mut({a: _, b: _}) := (a=0, b=5)
    r.a := 7
    r.a * 10 + r.b
"#}, 75)]
#[case::total_collection_entry(indoc! {r#"
    r: Mut(Array(2, {x: Int, y: Int})) := [(x=1,y=2), (x=3,y=4)]
    r[0]!.x := 7
    r[0]!.x * 10 + r[0]!.y
"#}, 72)]
#[case::transaction(indoc! {r#"
    r: Cell({a: {x: Int, y: Int}, b: Int}) := (a=(x=1, y=2), b=3)
    for i in [1, 2, 3]:
        with begin():
            r.a.x += i
    result = await_final(r)
    result.a.x * 100 + result.a.y * 10 + result.b
"#}, 723)]
#[case::map_field(indoc! {r#"
    r: Cell({a: Int, b: Map(String, Int)}) := (a=5, b=box(map([("x", 1)])))
    with begin():
        r.b["y"] := 7
    result = await_final(r)
    result.a + sum(result.b)
"#}, 13)]
#[case::write_after_a_projected_loan(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    r: Mut({a: Int, b: Int}) := (a=1, b=2)
    r.a := bump(&r.a)
    r.a * 1000 + r.b
"#}, 1002)]
#[case::compound_write_beside_a_disjoint_loan(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    r: Mut({a: Int, b: Int}) := (a=1, b=2)
    r.a += bump(&r.b)
    r.a * 1000 + r.b
"#}, 2012)]
#[case::compound_write_beside_a_loan_at_a_distinct_key(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    a = 0
    b = 1
    r: Mut(Array(2, Int)) := [1, 2]
    r[a]! += bump(&r[b])
    r[a]! * 1000 + r[b]!
"#}, 2012)]
fn projected_writes(#[case] program: &str, #[case] expected: i64) {
    check_scalar(program, Value::int(expected));
}

/// An index returns an `Option`, so a write reads its entry where the path continues past an
/// index and at the last index of a compound write, and writes it `!` there; the last index of
/// `:=` makes the key present and takes none (`docs/chl-spec.md`, "Projected writes").
#[rstest]
#[case::path_past_an_index(
    "r: Mut(Array(2, {x: Int, y: Int})) := [(x=1,y=2), (x=3,y=4)]\nr[0].x := 7\nr[0]!.x",
    "written with `!` after the index"
)]
#[case::compound_without_proof(
    "r: Mut(Array(2, Int)) := [4, 5]\nr[0] += 3\nr[0]!",
    "its last index is written with `!`"
)]
#[case::assign_with_proof(
    "r: Mut(Array(2, Int)) := [4, 5]\nr[0]! := 3\nr[0]!",
    "its last index takes no `!`"
)]
fn an_index_spells_its_presence_by_the_statement(#[case] program: &str, #[case] needle: &str) {
    expect_compile_error(program, needle);
}

/// Two parts of one statement that neither part's value orders cannot share a place one of
/// them writes (`docs/chl-spec.md`, "Ordering within a statement"). A compound write reads
/// its target beside its right-hand side, as the write it abbreviates does, and evaluates its
/// indices beside both.
#[rstest]
#[case::compound_write(indoc! {r#"
    def bump(c: Mut({a: Int, b: Int})) => Int:
        c.a += 10
        c.b += 100
        1
    r: Mut({a: Int, b: Int}) := (a=1, b=2)
    r.a += bump(&r)
    r.a
"#})]
#[case::compound_write_through_a_projected_loan(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    r: Mut({a: Int, b: Int}) := (a=1, b=2)
    r.a += bump(&r.a)
    r.a
"#})]
#[case::compound_write_whole(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    x += bump(&x)
    x
"#})]
#[case::spelled_out_compound_write(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    x := x + bump(&x)
    x
"#})]
#[case::tuple_elements(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    t = (x, bump(&x))
    t.0
"#})]
#[case::tuple_elements_reversed(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    t = (bump(&x), x)
    t.0
"#})]
#[case::argument_beside_a_sibling_call(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 1
        0
    def first(value, unused):
        value
    x: Mut(Int) := 7
    first(x, bump(&x))
"#})]
#[case::two_calls(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    y = bump(&x) + bump(&x)
    y
"#})]
#[case::read_also_an_argument(indoc! {r#"
    def keep(v: Int, c: Mut(Int)) => Int:
        c += 10
        v
    x: Mut(Int) := 1
    y = x + keep(x, &x)
    y
"#})]
#[case::branch_beside_an_operand(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    x: Mut(Int) := 1
    y = (bump(&x) if x > 0 else 0) + x
    y
"#})]
#[case::index_beside_value(indoc! {r#"
    def step(c: Mut(Int)) => Int:
        c += 1
        0
    x: Mut(Int) := 1
    m: Mut(Map(Int, Int)) := box(map([(0, 1)]))
    m[step(&x)] := x
    x
"#})]
#[case::index_beside_compound_value(indoc! {r#"
    def pick(c: Mut(Int)) => {Int where _ == 0}:
        c += 1
        0
    calls: Mut(Int) := 0
    r: Mut(Array(2, Int)) := [4, 5]
    r[pick(&calls)]! += calls
    calls
"#})]
// Two tops name no place to compare: one may write a cell the other may read.
#[case::tops_beside_tops(indoc! {r#"
    x: Cell(Int) := 0
    def both(
        g: (Int => Int requires Context causes Effect except (Raise(*), RunTransaction)),
        r: (Int => Int requires Context causes Effect except (Raise(*), RunTransaction)),
    ) => Int:
        g(1) + r(2)
    with begin():
        both(\k -> k, \k -> k)
    await_final(x)
"#})]
#[case::compound_write_beside_a_loan_at_an_equal_key(indoc! {r#"
    def bump(c: Mut(Int)) => Int:
        c += 10
        1
    a = 0
    b = 0
    r: Mut(Array(2, Int)) := [1, 2]
    r[a]! += bump(&r[b])
    r[a]!
"#})]
#[case::compound_write_beside_a_captured_write_at_an_equal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [6, 2]
    a = 0
    b = 0
    def set_b() => Int:
        stock[b] := 9
        1
    with begin():
        stock[a]! += set_b()
    await_final(stock)
"#})]
#[case::compound_write_beside_a_write_at_an_equal_formal_key(indoc! {r#"
    stock: Cell(Array(2, Int)) := [6, 2]
    a = 0
    b = 0
    def set_at(k) => Int:
        stock[k] := 9
        1
    with begin():
        stock[a]! += set_at(b)
    await_final(stock)
"#})]
fn unordered_parts_of_a_statement_cannot_share_a_written_place(#[case] program: &str) {
    expect_place_error(program, "nothing orders them");
}

/// A part of a statement runs after every part whose value it uses, and the right operand of
/// `and` or `or` and a selected branch after the condition, so these share a written place.
#[rstest]
#[case::write_after_its_value(indoc! {r#"
    x := bump(&x)
    x
"#}, 1)]
#[case::call_after_its_arguments(indoc! {r#"
    y = keep(x, &x)
    x * 10 + y
"#}, 111)]
#[case::and_after_its_left_operand(indoc! {r#"
    b = bump(&x) > 0 and x > 10
    x * 10 + (1 if b else 0)
"#}, 111)]
#[case::branch_after_its_condition(indoc! {r#"
    y = bump(&x) if x > 0 else 0
    x * 10 + y
"#}, 111)]
fn ordered_parts_of_a_statement_share_a_written_place(
    #[case] statements: &str,
    #[case] expected: i64,
) {
    let program = format!(
        "{}{statements}",
        indoc! {r#"
            def bump(c: Mut(Int)) => Int:
                c += 10
                1
            def keep(v: Int, c: Mut(Int)) => Int:
                c += 10
                v
            x: Mut(Int) := 1
        "#}
    );
    check_scalar(&program, Value::int(expected));
}

#[rstest]
#[case::missing_field(indoc! {r#"
    r: Mut({a: Int}) := (a=0)
    r.b := 5
    r.a
"#}, "field")]
#[case::wrong_value(indoc! {r#"
    r: Mut({a: Int}) := (a=0)
    r.a := "bad"
    r.a
"#}, "write to mutable variable")]
#[case::immutable(indoc! {r#"
    r = (a=0)
    r.a := 5
    r.a
"#}, "not a mutable variable")]
#[case::outside_array_domain(indoc! {r#"
    r: Mut(Array(2, Int)) := [1, 2]
    r[3] := 7
    r
"#}, "keyed write key")]
#[case::partial_map_entry(indoc! {r#"
    r: Mut(Map(Int, {x: Int})) := box(map([(1, (x=2))]))
    r[1]!.x := 3
    r
"#}, "proof that the key is present")]
fn projected_writes_reject_invalid_targets(#[case] program: &str, #[case] message: &str) {
    expect_place_error(program, message);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            x += i
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![6]))
)]
// A mutable variable seeded from a **computed** expression rather than a literal.
//
// Every other case here seeds from a bare literal, which is a weaker exercise of the
// mutable variable law than it looks: a projection *selects*, so `r.a` carries the field's
// refinement into the seed, and the mutable variable's value type is right only because the
// loop's writes join with it. A seed contributes verbatim and the join is the lattice's
// — the intersection over every contribution — so the refinement drops out here and the
// mutable variable types as `Mut(Int)`.
#[case(
    indoc::indoc! {r#"

        r = (a=0, b=9)
        x := r.a
        for i in [1, 2, 3]:
            x += i
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![6]))
)]
// The same seed with **no writes at all**. The join has one member, so the mutable variable
// keeps its seed's refinement — and that is correct, since it really does hold that
// value at every position. Nothing pre-emptively widens it.
#[case(
    indoc::indoc! {r#"

        r = (a=7, b=9)
        x := r.a
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![7]))
)]
// A mutable variable whose only write goes **through a `Mut` parameter**. The write is not
// lexically visible at `x`, so the join needs the call itself to contribute: passing a
// mutable variable to a `Mut(V)` parameter means the callee may write any `V` there.
//
// Without that contribution the mutable variable's value type was left claiming its seed
// (`{Int | __elem == 0}`) while the parameter demanded `Mut(Int)`, and since `Mut` is
// invariant the call was rejected outright. The ordinary application edges cannot supply
// it — `apply` records `arg <: d` against a *fresh variable*, so a `Mut` argument meets
// an `Infer` and takes the deliberate deref arm, which is right for a bare read
// (`cnt + 1`) and drops the place here.
#[case(
    indoc::indoc! {r#"

        def fw(c: Mut(Int)):
          c += 1
        x := 0
        for i in [1, 2, 3]:
          fw(&x)
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![3]))
)]
// The same contribution at an argument position that is **not the first**. A call is
// curried, and `apply` types each application as a fresh variable, so the type of the
// function being applied says nothing about this parameter — the contribution has to
// come off the head of the spine (`parameter_type`). Reading it off the applied type
// instead covers `fw(x, n)` and silently skips this, which then fails the invariance
// check against `Mut(Int)` because the mutable variable still claims its seed.
#[case(
    indoc::indoc! {r#"

        def fw(n: Int, c: Mut(Int)):
          c += n
        x := 0
        for i in [1, 2, 3]:
          fw(2, &x)
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![6]))
)]
// Two mutable variables in one call: every argument position is walked, not just one.
#[case(
    indoc::indoc! {r#"

        def fw(a: Mut(Int), b: Mut(Int)):
          a += 1
          b += 2
        x := 0
        y := 0
        for i in [1, 2, 3]:
          fw(&x, &y)
        (x, y)"#},
    Tile::record(HashMap::from([
        ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![3]))),
        ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![6]))),
    ]))
)]
// A mutable variable reaching its writer through *two* calls. The inner call's contribution is
// `Mut(Int)`'s value against the outer parameter's, so the mutable variable's join closes over
// the whole forwarding chain rather than just the frame it was named in.
#[case(
    indoc::indoc! {r#"

        def inner(c: Mut(Int)):
          c += 1
        def outer(n: Int, c: Mut(Int)):
          inner(&c)
        x := 0
        for i in [1, 2, 3]:
          outer(7, &x)
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![3]))
)]
// The `:=` operator marks mutability syntactically — a bare `x := 0` induction
// accumulator (no `Mut(…)` annotation) written with `x := x + i`.
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            x := x + i
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![6]))
)]
// The accumulator's value type can be spelled concretely: `Mut(Int)`
// annotates the binding at `Int` (checked against init and updates).
#[case(
    indoc::indoc! {r#"

        x: Mut(Int) := 0
        for i in [1, 2, 3]:
            x += i
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![6]))
)]
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in []:
            x += 1
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![0]))
)]
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            x := x + i + 1
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![9]))
)]
#[case(
    indoc::indoc! {r#"

        x := 0
        o: Feed(_)
        for i in [1, 2, 3]:
            x := x + i
            o << x
        o"#},
    make_int_list(&[1,3,6])
)]
#[case(
    indoc::indoc! {r#"

        x := 0
        o: Feed(_)
        o << x
        for i in [1, 2, 3]:
            x := x + i
            o << x
        for j in [4, 5]:
            x := x + j
            o << x
        o"#},
    Tile::data_function(
        // Tags map each domain entry to its source variant: index 0 (pre-loop
        // feed of `x = 0`) → variant 0; indices 1-3 (loop1 running sums) →
        // variant 1; indices 4-5 (loop2 running sums) → variant 2.
        channel_union(&["o<<", "o<<#1", "o<<#2"], &[0, 1, 1, 1, 2, 2], vec![
            Tile::Scalar(ColumnValue::Units(1)),
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
        ]),
        Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 1, 3, 6, 10, 15]))),
        channel_predicate(&["o<<", "o<<#1", "o<<#2"]),
        BitSet::new(),
    ))]
// Pre-mutation let `y = x + 1` introduces a non-trivial let that survives
// lambda_elim as `(let y = … in …) ▷ const` (the loop body doesn't depend
// on `i`).  This exercises the const-of-function shortcut in op-conversion
// — without it, op-conversion tries to const-lift a function-tiled value.
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            y = x + 1
            x := y * 2
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![14]))
)]
// As above, but `y` depends on `i` so the source list survives.  This
// gives a Compose `[1,2,3] ≫ (let y = … in (y, 2) ▷ mul)` — the let is
// nested inside the iteration, and its `bound_expr` `(x, i) ▷ add`
// captures both the cyclic accumulator (function-tiled) and the per-i
// stream.
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2, 3]:
            y = x + i
            x := y * 2
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![22]))
)]
#[case(
    indoc::indoc! {r#"

        x := 1
        y := 0
        for i in [1, 2, 3]:
            y := y + i
            x := x * i
        (x, y, x + y)"#},
    Tile::record(HashMap::from([
        ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![6]))),
        ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![6]))),
        ("_2".into(), Tile::Scalar(ColumnValue::ints(vec![12]))),
    ]))
)]
// Multi-accumulator mutation loop combined with a feed.  Per-iter values:
//   iter 0 (i=1): y=0+1=1, x=1*1=1, feed: 1+1=2
//   iter 1 (i=2): y=1+2=3, x=1*2=2, feed: 2+3=5
//   iter 2 (i=3): y=3+3=6, x=2*3=6, feed: 6+6=12
#[case(
    indoc::indoc! {r#"

        x := 1
        y := 0
        o: Feed(_)
        for i in [1, 2, 3]:
            y := y + i
            x := x * i
            o << x + y
        o"#},
    make_int_list(&[2, 5, 12])
)]
// Multi-accumulator loop with a pre-mutation feed that observes both
// previous-iteration accumulator values.  Per-iter values:
//   iter 0 (i=1): feed prev: 1+10=11; x=1+1=2, y=10*1=10
//   iter 1 (i=2): feed prev: 2+10=12; x=2+2=4, y=10*2=20
//   iter 2 (i=3): feed prev: 4+20=24; x=4+3=7, y=20*3=60
#[case(
    indoc::indoc! {r#"

        x := 1
        y := 10
        o: Feed(_)
        for i in [1, 2, 3]:
            o << x + y
            x := x + i
            y := y * i
        o"#},
    make_int_list(&[11, 12, 24])
)]
// Two feeds to the same defer within a single mutation loop — exercises
// the lifted-feed lowering in `lower_mutation_loop`.  Each feed must be
// computed against the per-iteration accumulator value, *not* used as the
// accumulator update itself.  Per-iter values:
//   iter 0: x = 0+1 = 1, feeds: 1, 1+100 = 101
//   iter 1: x = 1+2 = 3, feeds: 3, 103
//   iter 2: x = 3+3 = 6, feeds: 6, 106
// The two feeds form variants 0 and 1 of the resulting union.
#[case(
    indoc::indoc! {r#"

        x := 0
        o: Feed(_)
        for i in [1, 2, 3]:
            x := x + i
            o << x
            o << x + 100
        o"#},
    Tile::data_function(channel_union(&["o<<", "o<<#1"], &[0, 0, 0, 1, 1, 1], vec![
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            ]), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 3, 6, 101, 103, 106]))), channel_predicate(&["o<<", "o<<#1"]), BitSet::new())
)]
// Feeds in every part of the loop body: a pre-loop feed, an in-loop
// pre-mutation feed (which sees the previous-iteration accumulator
// value), and an in-loop post-mutation feed (which sees the freshly
// updated accumulator).  Per-iter values:
//   iter 0 (i=1): prev_x=0 → feed_pre=0; x=0+1=1; feed_post=1*10=10
//   iter 1 (i=2): prev_x=1 → feed_pre=1; x=1+2=3; feed_post=3*10=30
//   iter 2 (i=3): prev_x=3 → feed_pre=3; x=3+3=6; feed_post=6*10=60
#[case(
    indoc::indoc! {r#"

        x := 0
        o: Feed(_)
        o << x
        for i in [1, 2, 3]:
            o << x
            x := x + i
            o << x * 10
        o"#},
    Tile::data_function(channel_union(&["o<<", "o<<#1", "o<<#2"], &[0, 1, 1, 1, 2, 2, 2], vec![
                Tile::Scalar(ColumnValue::Units(1)),
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            ]), Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 0, 1, 3, 10, 30, 60]))), channel_predicate(&["o<<", "o<<#1", "o<<#2"]), BitSet::new())
)]
// Borrowed `Mut` param, driven by a loop: `bump(c)` writes its
// borrowed mutable variable on each iteration. `bump(cnt)` inlines to `MutWrite(cnt,
// cnt + 1)`, and the letrec phase reads the hidden write off the `For` marker
// as an accumulator recurrence: 0 → 1 → 2 → 3 over [1, 2, 3].
#[case(
    indoc::indoc! {r#"

        def bump(c: Mut(Int)):
            c += 1
        cnt: Mut(Int) := 0
        for x in [1, 2, 3]:
            bump(&cnt)
        cnt"#},
    Tile::Scalar(ColumnValue::ints(vec![3]))
)]
// The same borrowing writer applied once, outside any loop: the inlined
// `MutWrite(cnt, cnt + 1)` normalizes to a shadowing `let`, so `cnt` reads 1.
#[case(
    indoc::indoc! {r#"

        def bump(c: Mut(Int)):
            c += 1
        cnt: Mut(Int) := 0
        bump(&cnt)
        cnt"#},
    Tile::Scalar(ColumnValue::ints(vec![1]))
)]
// Two independent mutation loops of *different* domain lengths, both read in
// one trailing expression. `a` accumulates over [0,1] (→ 2), `b` over [0,2]
// (100 → 103). Regression: combining the two extracted finals must wait for
// *both* loops to converge — the shorter loop (`a`) converging first must not
// declare the whole result terminal and read `b` as an empty (→ 0) arm.
#[case(
    indoc::indoc! {r#"

        a := 0
        b := 100
        for x in [1, 2]:
            a += 1
        for x in [1, 2, 3]:
            b += 1
        a * 1000 + b"#},
    Tile::Scalar(ColumnValue::ints(vec![2103]))
)]
// As above, but the longer loop reads the shorter loop's final mutable-variable value:
// `b += a` broadcasts `a` (= 2) across [0,2]: 100 → 102 → 104 → 106.
// Broadcasting the not-yet-converged `a` must yield an empty (non-terminal)
// contribution, not panic on a `repeat`-of-empty.
#[case(
    indoc::indoc! {r#"

        a := 0
        b := 100
        for x in [1, 2]:
            a += 1
        for x in [1, 2, 3]:
            b += a
        a * 1000 + b"#},
    Tile::Scalar(ColumnValue::ints(vec![2106]))
)]
// A borrowing writer whose body is *two* statements, applied once outside a
// loop. Inlining splices `ExprStmt(ExprStmt(cnt := cnt+1, cnt := cnt+2), cnt)`;
// flat-spine normalization un-nests it so both writes land on the spine.
#[case(
    indoc::indoc! {r#"

        def bump2(c: Mut(Int)):
            c += 1
            c += 2
        cnt: Mut(Int) := 0
        bump2(&cnt)
        cnt"#},
    Tile::Scalar(ColumnValue::ints(vec![3]))
)]
// A borrowing writer applied in *value* position (`y = bump(cnt)`). Inlining
// binds `y` to a bare `MutWrite`; flat-spine normalization hoists the write onto
// the spine (its value is `unit`), so the mutable-variable advance reaches the trailing read.
#[case(
    indoc::indoc! {r#"

        def bump(c: Mut(Int)):
            c += 1
        cnt: Mut(Int) := 0
        y = bump(&cnt)
        cnt"#},
    Tile::Scalar(ColumnValue::ints(vec![1]))
)]
// A top-level mutable write followed by a read: the terminal-write path shadows
// `cnt` so the read observes the advanced value.
#[case(
    indoc::indoc! {r#"

        cnt := 0
        cnt += 1
        cnt"#},
    Tile::Scalar(ColumnValue::ints(vec![1]))
)]
// I1(b): a non-`Mut` annotated local (`y: Int = …`) inside a mutation-loop
// body lowers as an ordinary per-iteration annotated `let`, not rejected.
// Per iter: y = 2·i; acc += y over [1,2,3] → 2+4+6 = 12.
#[case(
    indoc::indoc! {r#"

        acc := 0
        for i in [1, 2, 3]:
            y: Int = i * 2
            acc += y
        acc"#},
    Tile::Scalar(ColumnValue::ints(vec![12]))
)]
// A nested loop's accumulator is carried through both levels, so the overwrite reads what
// the position before it left whichever level that position sat at: 0 →11→32→44→66.
#[case(
    indoc::indoc! {r#"

        x := 0
        for i in [1, 2]:
            for j in [10, 20]:
                x := x + i + j
        x"#},
    Tile::Scalar(ColumnValue::ints(vec![66]))
)]
// A **conditional feed** riding an accumulator loop: the `o << i` fires only on
// the guard's route, so the tap stream carries just the fired positions (loop
// positions 1, 2 where i = 20, 30). The writer walk puts the feed's tap under
// the guard's path, `` `fired `` there and `` `idle `` elsewhere; the
// `InductionStore` omits the tap from a non-firing position's delta, and
// `StoreDenseRead` (non-carry) reads only fired positions.
#[case(
    indoc::indoc! {r#"

        o: Feed(_)
        cnt := 0
        for i in [10, 20, 30]:
            cnt := cnt + 1
            if i > 15:
                o << i
        o"#},
    Tile::data_function(Tile::from_uints(vec![1, 2]), Box::new(Tile::Scalar(ColumnValue::ints(vec![20, 30]))), Predicate::True, BitSet::new())
)]
// A **conditional write** with an unconditional feed after it: `cnt` increments
// only when `i > 15`, and `o << cnt` fires every position. The feed after the `if`
// reads the merged `cnt` on the loop spine, so the tap is one route over every
// position: 0 ↦ 0, 1 ↦ 1, 2 ↦ 2.
#[case(
    indoc::indoc! {r#"

        o: Feed(_)
        cnt := 0
        for i in [10, 20, 30]:
            if i > 15:
                cnt := cnt + 1
            o << cnt
        o"#},
    Tile::data_function(Tile::from_uints(vec![0, 1, 2]), Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 1, 2]))), Predicate::True, BitSet::new())
)]
// A full `if/else` write with a trailing feed: each position takes exactly one
// arm (`i < 2` → `x += i`, else `x += 100`) and feeds the merged `x` on the loop
// spine: 0 ↦ 0, 1 ↦ 1, 2 ↦ 101, 3 ↦ 201.
#[case(
    indoc::indoc! {r#"

        o: Feed(_)
        x := 0
        for i in [0, 1, 2, 3]:
            if i < 2:
                x := x + i
            else:
                x := x + 100
            o << x
        o"#},
    Tile::data_function(Tile::from_uints(vec![0, 1, 2, 3]), Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 1, 101, 201]))), Predicate::True, BitSet::new())
)]
// A `mut` accumulator over a **filtered** source. `restrict` keeps an element at
// its original position, so `kept`'s domain is the subset `{1, 2}` of the
// extent `0..3` — the recurrence runs over exactly those two positions and
// never over the filtered-out 0. The iteration ticks are the positions' (a
// position `p` decides tick `p + 1`), so the changelog skips tick 1 the way the
// domain skips position 0.
#[case(
    indoc! {r#"
        kept = [x for x in [1, 2, 3] if x > 1]
        n := 0
        for l in kept:
            n := n + 1
        n"#},
    Tile::Scalar(ColumnValue::ints(vec![2]))
)]
// The same source un-bound, so planning materializes the filter at the loop's own
// iteration site rather than at a `let`.
#[case(
    indoc! {r#"
        n := 0
        for l in [x for x in [1, 2, 3] if x > 1]:
            n := n + 1
        n"#},
    Tile::Scalar(ColumnValue::ints(vec![2]))
)]
// A filter with an **interior** gap that keeps position 0: the domain is
// `{0, 2, 4}`, so the driver's next position is neither its predecessor's
// successor nor the store's tick cursor. 1 + 3 + 5.
#[case(
    indoc! {r#"
        kept = [x for x in [1, 2, 3, 4, 5] if x != 2 if x != 4]
        n := 0
        for l in kept:
            n := n + l
        n"#},
    Tile::Scalar(ColumnValue::ints(vec![9]))
)]
// A filter that keeps nothing: the loop runs zero iterations over a non-empty
// extent and the read falls back to the seed. Distinct from an empty extent —
// the source is complete with no position above the cursor from the first pull,
// which is the shape a driver that read "position 0 absent" as "source ended"
// could not tell apart from a filtered-out leading position.
#[case(
    indoc! {r#"
        kept = [x for x in [1, 2, 3] if x > 10]
        n := 0
        for l in kept:
            n := n + 1
        n"#},
    Tile::Scalar(ColumnValue::ints(vec![0]))
)]
// A feed inside a filtered loop: the tap fires once per *iterated* position, so
// its stream is keyed by the source's positions (2, 3, 4) rather than by a count
// of iterations. Running sums 3, 3+4, 3+4+5.
#[case(
    indoc! {r#"
        kept = [x for x in [1, 2, 3, 4, 5] if x > 2]
        n := 0
        o: Feed(_)
        for l in kept:
            n := n + l
            o << n
        o"#},
    Tile::data_function(Tile::Scalar(ColumnValue::UInts(vec![2, 3, 4])), Box::new(Tile::Scalar(ColumnValue::ints(vec![3, 7, 12]))), Predicate::True, BitSet::new())
)]
// The same nest with a feed after the write. A `<<` appends at the site it is written, so
// the channel is keyed by the **position pair** the nest names — one value per innermost
// position rather than one per outer group.
#[case(
    indoc::indoc! {r#"

        x := 0
        o: Feed(_)
        for i in [1, 2]:
            for j in [10, 20]:
                x := x + i + j
                o << x
        o"#},
    Tile::data_function(
        Tile::record(HashMap::from([
            ("_0".into(), Tile::from_uints(vec![0, 0, 1, 1])),
            ("_1".into(), Tile::from_uints(vec![0, 1, 0, 1])),
        ])),
        Box::new(Tile::Scalar(ColumnValue::ints(vec![11, 32, 44, 66]))),
        Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::True),
        ])),
        BitSet::new(),
    )
)]
fn test_mutability(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// A mutable variable's value type is the join of its seed and every write, whether or not
/// anything reads it. A variable declared at one tag and written at another holds both, in a
/// loop's recurrence and a transaction's store as at the top level, including where nothing
/// reads it and where a loop body declares it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::top_level(indoc! {"
    st := `ok(0)
    st := `err(5)
    match st:
        case `ok(n):
            n
        case `err(e):
            e
"}, Value::int(5))]
#[case::loop_written(indoc! {"
    st := `ok(0)
    for i in [1, 2, 3]:
        if i == 2:
            st := `err(i)
    match st:
        case `ok(n):
            n
        case `err(e):
            e
"}, Value::int(2))]
#[case::loop_written_unread(indoc! {"
    o: Feed(_)
    st := `ok(0)
    for i in [1, 2, 3]:
        o << i
        if i == 2:
            st := `err(i)
    sum(o)
"}, Value::int(6))]
#[case::body_introduced(indoc! {"
    t := 0
    for i in [1, 2]:
        inner := `ok(0)
        for j in [10, 20]:
            if j == 20:
                inner := `err(j)
        match inner:
            case `ok(_):
                pass
            case `err(e):
                t := t + e
    t
"}, Value::int(40))]
#[case::ints(indoc! {"
    x := 1
    for i in [1, 2, 3]:
        x := i * 10
    x
"}, Value::int(30))]
#[case::transactional(indoc! {"
    st: Cell(_) := `ok(0)
    for r in [10, 20]:
        with begin():
            if r == 20:
                st := `err(r)
    match await_final(st):
        case `ok(n):
            n
        case `err(e):
            e
"}, Value::int(20))]
#[case::transactional_unread(indoc! {"
    o: Feed(_)
    st: Cell(_) := `ok(0)
    for r in [10, 20]:
        with begin():
            o << r
            if r == 20:
                st := `err(r)
    sum(o)
"}, Value::int(30))]
fn a_mutable_variable_holds_the_join_of_its_writes(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Place checks (`src/ccl/design/mutability.md`, "No aliasing: `Mut` values are
// second-class (downward-only)"). A borrow lends only a place variable (rule 1),
// and a place type is never nested in a composite type or returned from a
// function (rule 2). Only a `MutDecl` and a borrowed parameter bind a `Mut`.
// ---------------------------------------------------------------------------

/// Compile `code`, expect failure, and assert the rendered errors contain
/// `needle`.
fn expect_place_error(code: &str, needle: &str) {
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::from_text("<place-test>", code);
    let errs = match compile_program(&mut ctx, &loaded, consumer) {
        Ok(_) => panic!("expected a place error containing {needle:?}, but the program compiled"),
        Err(e) => e,
    };
    let rendered = render_errors(&errs, loaded.sources());
    assert!(
        rendered.contains(needle),
        "expected a Mut-discipline error containing {needle:?}, got:\n{rendered}"
    );
}

/// Compile `code`, expect failure, and return the rendered errors.
fn compile_errors(code: &str) -> String {
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::from_text("<compile-error-test>", code);
    match compile_program(&mut ctx, &loaded, consumer) {
        Ok(_) => panic!("expected a compile error, but the program compiled"),
        Err(errs) => render_errors(&errs, loaded.sources()),
    }
}

/// Compile `code`, expect failure, and assert the rendered errors contain
/// `needle`. The kind-agnostic sibling of [`expect_place_error`], for
/// surface diagnostics that surface at lowering or channelization.
fn expect_compile_error(code: &str, needle: &str) {
    let rendered = compile_errors(code);
    assert!(
        rendered.contains(needle),
        "expected a compile error containing {needle:?}, got:\n{rendered}"
    );
}

/// A `+=` (or `:=` write) to a plain `=` binding is rejected: writes require a
/// mutable variable, they never mean shadowing. Introduce the mutable variable with `:=`.
///
/// This is also what pins the *skipped* half of the write rule. A target that is not
/// a mutable variable
/// gets **no** type constraint at all — the diagnosis belongs to the mutability
/// discipline, and a type error raised at the write would pre-empt it with a worse
/// message. The write's own demand is exercised by
/// [`write_of_the_wrong_type_is_rejected_against_the_mut_vars_value_type`].
#[test]
fn augmented_assignment_to_non_mutable_rejected() {
    expect_place_error(
        indoc::indoc! {r#"
        x = 0
        x += 1
        x"#},
        "not a mutable variable",
    );
}

/// The same rejection when the target's binder is **gone by the time the check runs**.
///
/// `def f(…)` binds a generalized `let`, and coalesce rebuilds a generalized `let` as the
/// chain of its per-use specializations — an empty chain, and no binder at all, when the
/// only mention of `f` is the write. The write survives naming a binder that no longer
/// exists, so a check keyed on "the binder says it is not mutable" finds nothing to
/// object to. A write target must *resolve to a mutable binder*, and an absent one
/// satisfies that no better than an immutable one does.
///
/// The program has to leave `f` otherwise unread: a later `f + 1` is an ordinary type
/// error against the function type, and inference reports that before the discipline
/// check runs at all.
#[test]
fn a_write_to_a_binder_monomorphization_dropped_is_rejected() {
    expect_place_error(
        indoc! {r#"
        def f(v):
            v + 1
        f := 10
        1
    "#},
        "not a mutable variable",
    );
}

/// The other half: when the target *is* a mutable variable, the write is demanded
/// against the variable's real value type — the demand is not relaxed to buy diagnostic ordering.
/// `Mut(Int)` genuinely demands `Int` of every write.
#[test]
fn write_of_the_wrong_type_is_rejected_against_the_mut_vars_value_type() {
    expect_compile_error(
        indoc! {r#"
            x: Mut(Int) := 0
            for i in [1]:
                x := "s"
            x
        "#},
        "write to mutable variable `x`",
    );
}

/// A `Mut(V)` annotation takes one type argument.
#[test]
fn mut_annotation_with_too_many_arguments_rejected() {
    expect_compile_error(
        indoc::indoc! {r#"
            x: Mut(Int, Int, Int) := 0
            x"#},
        "takes one type argument",
    );
}

/// A commit domain cannot be written on a `Mut` declaration.
#[test]
fn mut_annotation_with_commit_domain_rejected() {
    expect_compile_error(
        indoc::indoc! {r#"
            x: Mut(Int, Txn) := 0
            x"#},
        "a run-owned variable is declared `x: Cell(V) := init`",
    );
}

/// A mutable variable a for-loop body **introduces** accumulates over the rest of that
/// iteration, so it is a recurrence nested inside the loop's — the nested `Transact` a nest builds.
/// Its updates carry across the statements of one iteration and it restarts at its seed on
/// the next, which is what makes `y := i; t += y` answer the same as `t += i`.
///
/// Both spellings, because whether the introduction carries a type annotation says nothing
/// about whether it introduces a mutable variable. (The spellings are the ones a `:=`
/// binder accepts at all — see `mut_decl_annotation_is_exact_and_is_a_mut`.)
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::annotated_mut(indoc! {r#"
    t := 0
    for i in [1, 2, 3]:
        y: Mut(Int) := i
        t += y
    t
"#})]
#[case::bare(indoc! {r#"
    t := 0
    for i in [1, 2, 3]:
        y := i
        t += y
    t
"#})]
fn a_mutable_variable_introduced_inside_a_loop_accumulates_over_the_iteration(#[case] code: &str) {
    check_scalar(code, Value::int(6));
}

/// The introduction is scoped to the block that writes it, so an `if` branch introduces
/// one of its own and a sibling branch introduces a separate one. A branch body is a
/// statement chain like the loop body around it, and the same rule reads it.
///
/// The splice that carries the post-`if` statements onto each branch goes *inside* the
/// introduction, as it does inside a `let`. Splicing after it leaves the whole
/// introduction in effect position, where the recurrence phase has no arm for it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_branch(
    indoc! {r#"
        t := 0
        for i in [1, 2, 3]:
            if i > 1:
                y := 0
                y += i
                y += 10
                t += y
        t
    "#},
    25
)]
#[case::both_branches(
    indoc! {r#"
        t := 0
        for i in [1, 2]:
            if i > 1:
                y := i
                t += y
            else:
                z := i * 100
                t += z
        t
    "#},
    102
)]
// One name, introduced in each branch.
#[case::one_name_in_both_branches(
    indoc! {r#"
        t := 0
        for i in [1, 2]:
            if i > 1:
                y := i
                t += y
            else:
                y := i * 100
                t += y
        t
    "#},
    102
)]
// A branch introducing a name the body introduces again after it: the branch's is its own.
#[case::a_branch_before_the_bodys_introduction(
    indoc! {r#"
        t := 0
        for i in [1, 2]:
            if i > 1:
                y := 100
                t += y
            y := i
            t += y
        t
    "#},
    103
)]
fn a_mutable_variable_introduced_inside_a_branch_is_scoped_to_it(
    #[case] code: &str,
    #[case] total: i64,
) {
    check_scalar(code, Value::int(total));
}

/// `x: Mut(V) = init` is rejected for its **operator**, in a loop body as anywhere else:
/// `=` is a plain immutable binding and a mutable variable is introduced solely with `:=`.
/// The message points at `:=` rather than at the loop, a loop body being somewhere a
/// mutable variable may now be introduced.
#[test]
fn a_mut_annotation_with_the_immutable_operator_points_at_the_operator() {
    expect_compile_error(
        indoc! {r#"
            t := 0
            for i in [1, 2, 3]:
                y: Mut(Int) = i
                t += y
            t
        "#},
        "use `:=` instead",
    );
}

/// A root cell belongs to the run rather than to the loop around a declaration.
#[test]
fn a_transactional_mutable_variable_introduced_inside_a_loop_is_rejected() {
    expect_compile_error(
        indoc! {r#"
            t := 0
            for i in [1, 2, 3]:
                y: Cell(Int) := i
                t += y
            t
        "#},
        "a Cell belongs to the run and must be declared at a module's top level",
    );
}

/// A mutable variable introduced in a loop whose only writes are transactional is rejected:
/// the loop carries no variable of its own, so the introduction has no recurrence to nest in.
#[test]
fn an_introduction_in_a_loop_carrying_only_transactional_writes_is_rejected() {
    expect_compile_error(
        indoc! {r#"
            bal: Cell(Int) := 0
            for r in [1, 2]:
                amt := r
                amt += 10
                with begin():
                    bal += amt
            await_final(bal)
        "#},
        "`amt` is a mutable variable introduced inside a for-loop body",
    );
}

/// A `for` nested in a mutation loop that neither feeds nor writes a mutable variable declared
/// outside it has no recurrence to fold and contributes nothing, and is refused at lowering.
/// One that feeds is a feed-only loop (`tests/it/differential_interp.rs`).
#[rstest]
#[case::binds_only(indoc! {r#"
    t := 0
    for i in [1, 2]:
        t += i
        for j in [10, 20]:
            k = j
    t
"#})]
#[case::writes_its_own(indoc! {r#"
    t := 0
    for i in [1, 2]:
        t += i
        for j in [10, 20]:
            z := j
            z += 1
    t
"#})]
fn a_nested_loop_neither_feeding_nor_writing_outside_it_is_rejected(#[case] code: &str) {
    expect_compile_error(
        code,
        "a nested `for` loop must write a mutable variable declared outside it",
    );
}

/// An annotation on a `:=` binder is **exact** and is a **`Mut(…)`**. Both halves
/// are rejections rather than reinterpretations, and they share one diagnostic
/// because they share one remedy.
///
/// A plain value type names the wrong thing — `y: Int := 0` binds `y` at
/// `Mut(Int, D)`, not at `Int`, so reading the annotation as the value type would
/// make `:` mean something at a `:=` binder that it means at no other. And `<:`
/// claims nothing `:` does not: `Type::History` is invariant in both payloads, so
/// the only type below `Mut(V, D)` is `Mut(V, D)` itself.
#[rstest]
#[case::bare_value_exact(indoc::indoc! {r#"
    y: Int := 0
    y"#})]
#[case::bare_value_bounded(indoc::indoc! {r#"
    y <: Int := 0
    y"#})]
#[case::mut_bounded(indoc::indoc! {r#"
    y <: Mut(Int) := 0
    y"#})]
fn mut_decl_annotation_is_exact_and_is_a_mut(#[case] code: &str) {
    expect_compile_error(code, "is not a valid mutable-variable annotation");
}

/// The remedy the diagnostic names is the one that compiles, in both the plain and
/// the transactional case — the rejection is not hiding a second problem.
#[test]
fn the_exact_mut_spelling_the_diagnostic_names_compiles() {
    check_scalar(
        indoc! {r#"
            y: Mut(Int) := 0
            y += 5
            y
        "#},
        Value::int(5),
    );
}

/// A `Mut(…)` annotation is exact wherever it is written, so the same invariance
/// argument rejects a bounded borrowed parameter.
#[test]
fn a_bounded_mut_param_is_rejected() {
    expect_compile_error(
        indoc! {r#"
            def bump(c <: Mut(Int)):
                c := c + 1
            cnt: Mut(Int) := 0
            for i in [1, 2, 3]:
                bump(&cnt)
            cnt
        "#},
        "invariant in its value type",
    );
}

/// `op=` inside a for-loop body is a **mutable write**, so a target that is not a
/// mutable variable declared before the loop is a type error rather than a rebind —
/// the spec's *"a `+=` to an immutable binding is a type error, not a silent
/// rebind"*.
///
/// The fallback this replaces was a per-iteration shadowing `let`, wrong twice over:
/// the update is discarded at the iteration boundary, and since `op=` reads the old
/// value, each iteration read the binding's *initial* value rather than the running
/// one. It is the `op=` half of the same hole the `:=` rejection above closes.
#[rstest]
#[case::body_local(indoc! {r#"
    t := 0
    for i in [1, 2, 3]:
        y = 0
        y += i
        t += y
    t
"#})]
#[case::iteration_variable(indoc! {r#"
    t := 0
    for i in [1, 2, 3]:
        i += 1
        t += i
    t
"#})]
// The generator path (a `yield` body with no loop-carried writes) reaches its own
// statement lowering, and had the same fallback.
#[case::generator_body(
    indoc! {r#"
        def g(xs):
            for x in xs:
                y = 0
                y += x
                yield y
        g([1, 2, 3])
    "#}
)]
fn aug_assign_to_a_non_mutable_inside_a_loop_is_rejected(#[case] code: &str) {
    expect_compile_error(code, "is not a mutable variable");
}

/// The immutable counterpart still works, and is what the rejection above points
/// at: a per-iteration value binds with `=`.
#[test]
fn per_iteration_value_binding_inside_a_loop_is_allowed() {
    check_scalar(
        indoc! {r#"
            t := 0
            for i in [1, 2, 3]:
                y = i
                t += y
            t
        "#},
        Value::int(6),
    );
}

/// A `Mut(…)` annotation with the immutable `=` operator is contradictory —
/// `Mut` introduces a mutable variable, which is `:=`'s job. Rejected at lowering, pointing
/// at `:=`.
#[test]
fn mut_annotation_with_plain_equals_is_rejected() {
    expect_compile_error(
        indoc::indoc! {r#"
        x: Mut(Int) = 0
        x"#},
        "use `:=` instead",
    );
}

/// A plain `=` to a mutable variable bound outside a loop is a mistaken accumulator: `=`
/// binds immutably, so it would be a per-iteration shadow that silently discards
/// each update. Rejected pointing at `:=` — including when the loop is the
/// block's *final* statement (the position that once slipped past the guard and
/// compiled to a silent no-op).
#[test]
fn plain_equals_to_outer_mutable_in_final_loop_is_rejected() {
    let code = indoc::indoc! {r#"
        cnt := 0
        for i in [1, 2, 3]:
            cnt = cnt + 1
            i"#};
    expect_compile_error(code, "binds immutably");
}

/// A reference *cycle* among defer channels (`x <<= y; y <<= x`) has no
/// well-founded solution — channels carry no guard — so it is rejected rather
/// than looped on.
#[test]
fn cross_channel_cycle_is_rejected() {
    let code = indoc::indoc! {r#"
        x: Feed(_)
        y: Feed(_)
        x <<= y
        y <<= x
        x"#};
    expect_compile_error(code, "mutually recursive cycle");
}

/// `b = a` off a mutable **reads** it — a value snapshot, exactly as `a + 1` or
/// `f(a)` read it. There is no alias to reject, because a `Let` cannot bind a
/// mutable variable: only `MutDecl` (`:=`) and a borrowed `Mut` parameter can, so
/// the copy is an ordinary value binding by construction.
#[test]
fn plain_assignment_off_a_mutable_is_a_value_read() {
    check_scalar(
        indoc! {r#"
            a := 0
            a += 5
            b = a
            b
        "#},
        Value::int(5),
    );
}

/// And the copy is *not* mutable, so writing through it is rejected — which is
/// what used to need rule 3, and now falls out of the write-target check. The
/// error names the write (the actual mistake) rather than the binding.
#[test]
fn writing_through_a_value_copy_of_a_mutable_is_rejected() {
    expect_place_error(
        indoc! {r#"
        a := 0
        b = a
        b += 1
        b
    "#},
        "not a mutable variable",
    );
}

/// A mutable variable's **value type is invariant** across a borrowing call:
/// the callee's declared value type may be neither narrower nor wider than the
/// caller's mutable variable.
///
/// Narrowing is the unsound direction and the reason invariance exists. If
/// `Mut({a: Int, b: Int})` could flow into a `Mut({a: Int})` parameter, the callee's
/// `r := (a=5)` would drop a field the caller's declaration still promises, and the
/// caller's later `x.b` would type-check against a value that no longer has it.
///
/// Both directions are rejected by one rule: a call lends the variable with `&`, which keeps
/// its place type (`emit::emit_borrow`), so the `(History, History)` arm relates the two
/// value types invariantly (`Type::History`'s docs). These tests pin the *property*.
#[test]
fn a_mut_vars_value_type_is_invariant_across_a_mut_parameter() {
    // Narrowing: the callee would drop `b`, and the diagnostic names that field —
    // `.b` is the whole of what makes this unsound, so it is a sharper needle than
    // the kind of error it happens to be reported as.
    expect_compile_error(
        indoc! {r#"
            def narrow(r: Mut({a: Int})):
                r := (a=5)
            x: Mut({a: Int, b: Int}) := (a=1, b=2)
            for i in [1]:
                narrow(&x)
            x.b
        "#},
        ".b",
    );
    // Widening: the callee would demand a field the mutable variable does not have — again
    // `.b`, from the other side.
    expect_compile_error(
        indoc! {r#"
            def wide(r: Mut({a: Int, b: Int})):
                r := (a=5, b=6)
            x: Mut({a: Int}) := (a=1)
            for i in [1]:
                wide(&x)
            x.a
        "#},
        ".b",
    );
}

/// The equal-width case still works, which is what makes the two rejections above a
/// statement about *variance* rather than about borrowing being broken.
#[test]
fn an_equal_width_mut_parameter_still_accepts_a_mut_var() {
    check_scalar(
        indoc! {r#"
            def bump(r: Mut(Int)):
                r += 1
            x: Mut(Int) := 0
            for i in [1, 2, 3]:
                bump(&x)
            x
        "#},
        Value::int(3),
    );
}

/// A comprehension filtering on a mutable variable compiles, and the filter reads the
/// value the variable holds where the comprehension stands.
///
/// The predicate rides the cast's domain type. A-normalization renames the filter's
/// read to a binding ahead of the comprehension, and `crate::ccl::mut_read` seals it
/// opaque, so the predicate mentions that binder rather than the mutable variable — and
/// an opaque binder is not discharged when the type leaves its scope. A read the
/// program names first (`k = x`) keeps `k` in the type: `inline` does not substitute a
/// read into a type.
#[rstest]
#[case::on_the_variable(
    indoc! {r#"
        x := 2
        ys = [i for i in [1, 2, 3] if i < x]
        ys
    "#},
    vec![1]
)]
#[case::before_a_write(
    indoc! {r#"
        x := 2
        ys = [i for i in [1, 2, 3] if i < x]
        x := 9
        ys
    "#},
    vec![1]
)]
#[case::through_a_copy(
    indoc! {r#"
        x := 2
        k = x
        ys = [i for i in [1, 2, 3] if i < k]
        ys
    "#},
    vec![1]
)]
#[case::after_writes(
    indoc! {r#"
        x := 0
        for i in [1, 2]:
            x += i
        k = x
        ys = [j for j in [1, 2, 3] if j < k]
        ys
    "#},
    vec![1, 2]
)]
fn a_refinement_may_depend_on_a_read(#[case] code: &str, #[case] expected: Vec<i64>) {
    check_tile(
        code,
        Tile::data_function(
            Tile::uints_from_rows(0..expected.len()),
            Box::new(Tile::Scalar(ColumnValue::ints(expected))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

/// A diagnostic spells a mutable variable's read as the **variable**, never as
/// the binder the read was given.
///
/// The binder exists for inference, so a message carrying one names something the
/// reader cannot look up (`src/ccl/design/mutability.md`, "A read is named while
/// inference runs"). A mismatch over a collection filtered on the variable carries one,
/// in the filter's predicate. A write the declaration's refinement refuses carries none:
/// the write's contribution is joined over the variable's reads, so its found type drops
/// the refinement naming the read (`src/ccl/design/type-inference.md`, "A contribution
/// crosses the binders after its target").
#[rstest]
#[case::a_write_the_declaration_refines(
    indoc! {r#"
        n = 0 - 1
        x: Mut({Int where _ >= 0}) := 0
        x := x ^+ n
        x
    "#},
    "expected {Int where _ >= 0}, found Int"
)]
#[case::a_filter_on_the_variable(
    indoc! {r#"
        x := 2
        ys = [i for i in [1, 2, 3] if i < x]
        n: Int = ys
        n
    "#},
    "[1, 2, 3][_]! < x}"
)]
fn a_diagnostic_spells_a_read_as_its_variable(#[case] code: &str, #[case] expected: &str) {
    let rendered = compile_errors(code);
    assert!(
        rendered.contains(expected),
        "expected {expected:?} in:\n{rendered}"
    );
    for binder in ["__read", "__anf"] {
        assert!(
            !rendered.contains(binder),
            "`{binder}` reached a diagnostic:\n{rendered}"
        );
    }
}

/// A binder the **user** wrote keeps its own spelling, whatever it is bound to.
/// `x0 ^= x` names the read `x0`, and a message respelling it `x` would report a
/// name the program does not use at that point.
#[test]
fn a_diagnostic_keeps_a_user_written_opaque_binder() {
    let rendered = compile_errors(indoc! {r#"
        n = 0 - 1
        x := 0
        x0 ^= x
        y: Mut({Int where _ >= 0}) := 0
        y := x0 ^+ n
        y
    "#});
    assert!(
        rendered.contains("found {Int where _ == x0 + n}"),
        "expected the user's own binder in:\n{rendered}"
    );
}

/// A function returns the value of a captured mutable variable.
#[test]
fn a_function_reads_a_captured_mut_as_a_value() {
    check_scalar(
        indoc! {r#"
        x := 7
        f = \z -> x
        f(0)
    "#},
        Value::int(7),
    );
}

/// Return reads a place through every source tail position.
#[rstest]
#[case::a_lambda(indoc! {r#"
    x := 0
    f = \z -> x
    f(1)
"#}, 0)]
#[case::through_a_binding(indoc! {r#"
    def f(c: Mut(Int)):
        y = 1
        c
    x := 0
    f(&x)
"#}, 0)]
#[case::through_a_statement(indoc! {r#"
    def f(c: Mut(Int)):
        c += 1
        c
    x := 0
    f(&x)
"#}, 1)]
#[case::through_a_mut_var_introduction(indoc! {r#"
    def f(c: Mut(Int)):
        z := 1
        c
    x := 0
    f(&x)
"#}, 0)]
// A mutable variable does not escape its own introduction either: returning one declared
// *inside* the function is the same escape as returning a parameter.
#[case::its_own_mut_var(indoc! {r#"
    def g(n):
        z := n
        z
    g(5)
"#}, 5)]
#[case::its_own_mut_var_through_a_binding(indoc! {r#"
    def g(n):
        z := n
        y = 2
        z
    g(5)
"#}, 5)]
#[case::an_accumulator_after_its_loop(indoc! {r#"
    def total(xs):
        s := 0
        for x in xs:
            s += x
        s
    total([1, 2, 3])
"#}, 6)]
fn a_function_tail_reads_a_place_value(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// The complement, and why the rule cannot simply refuse to deref a tail: a program
/// whose own tail reads its accumulator yields that accumulator's **value**. Nothing
/// escapes — there is no function boundary — so the deref is what makes the ordinary
/// case work, and the check above is what keeps it from covering for an escape.
#[test]
fn a_programs_tail_read_of_its_accumulator_is_a_value() {
    check_scalar(
        indoc! {r#"
            x := 0
            for i in [1, 2, 3]:
                x += i
            y = 1
            x
        "#},
        Value::int(6),
    );
}

/// Rule 1: a borrow lends a place, so a *conditional* selecting between two mutable
/// variables — which one would the callee's write target? — is refused at lowering: an
/// operation yields a value, whatever its operands.
#[test]
fn rule1_selected_mut_argument_is_rejected() {
    expect_place_error(
        indoc::indoc! {r#"
            def bump(c: Mut(Int)):
                c += 1
            x := 0
            y := 1
            bump(&(x if True else y))
            x"#},
        "`&` lends a place, a place variable or a path from one",
    );
}

/// The dual of rule 2's tuple rejection: a tuple of *bare mutable reads* is a
/// tuple of their **values** (reads deref in composite positions), so its
/// type is `(int, int)` with no `Mut` nested — it compiles cleanly. (`case_09`
/// exercises the running result end-to-end; this pins that the discipline pass
/// itself does not reject it.)
#[test]
fn tuple_of_mut_reads_compiles_as_values() {
    let code = indoc::indoc! {r#"
        x := 1
        y := 0
        for i in [1, 2, 3]:
            y := y + i
            x := x * i
        (x, y)"#};
    let mut ctx = GlobalContext::default();
    let loaded = LoadedProgram::from_text("<tuple-mut-reads>", code);
    let _ = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
}

/// A top-level mutable write as the program's *final* statement — no trailing
/// read. Flat-spine normalization terminalizes the bare `MutWrite` to
/// `ExprStmt(MutWrite, unit)`, so the program is `Unit`-valued (the mutable variable's
/// final state is simply unobserved) and compiles rather than tripping the
/// strict-typecheck wall the raw bare-final write used to hit.
#[test]
fn final_mutable_write_with_no_read_compiles_as_unit() {
    let code = indoc::indoc! {r#"
        cnt := 0
        cnt += 1"#};
    let mut ctx = GlobalContext::default();
    let loaded = LoadedProgram::from_text("<final-mutable-write>", code);
    let _ = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
}

/// I1(a): a `Mut(…)` accumulator loop as the program's *final* statement, with
/// no trailing read, is a valid mutation loop — `lower_final_stmt` now mirrors
/// `lower_middle_stmt`'s mutation-loop dispatch (continuation `Unit`) instead
/// of routing to the generator-for fallback, whose "must end in a yield/feed"
/// rejection produced a confusing error here. The loop's final value is simply
/// unobserved (`Unit`), so the program compiles.
#[test]
fn final_mutation_loop_with_no_read_compiles_as_unit() {
    let code = indoc::indoc! {r#"
        total := 0
        for i in [1, 2, 3]:
            total += i"#};
    let mut ctx = GlobalContext::default();
    let loaded = LoadedProgram::from_text("<final-mutation-loop>", code);
    let _ = compile_program(&mut ctx, &loaded, Box::new(|| {})).unwrap_or_render(&loaded);
}

// ===== Bottom-PR review regressions: Mut scoping / guards =====
#[test]
fn mut_registry_does_not_leak_into_a_shadowing_param() {
    check_scalar(
        indoc::indoc! {r#"
            n: Mut(Int) := 0
            def h(n: Int):
                n = n + 1
                n
            h(10)"#},
        Value::int(11),
    );
}
#[test]
fn mut_collection_as_for_source_derefs() {
    check_scalar(
        indoc::indoc! {r#"
            xs := [1, 2, 3]
            total := 0
            for i in xs:
                total := total + i
            total"#},
        Value::int(6),
    );
}
// Multi-parameter borrowing call: a `Mut` parameter alongside a plain one is
// curried into a chain of named lambdas (a `Mut` param must stay a named binder
// so inlining renames its `MutWrite` target to the caller's mutable variable) and inlined
// at the call site. The plain parameter rides the same call.
#[test]
fn multi_param_borrow_assign_works() {
    check_scalar(
        indoc::indoc! {r#"
            def add_to(c: Mut(Int), amt: Int):
                c := c + amt
            cnt: Mut(Int) := 0
            add_to(&cnt, 5)
            cnt"#},
        Value::int(5),
    );
}
#[test]
fn multi_param_borrow_augassign_works() {
    check_scalar(
        indoc::indoc! {r#"
            def f(c: Mut(Int), d: Int):
                c += d
            cnt: Mut(Int) := 0
            f(&cnt, 7)
            cnt"#},
        Value::int(7),
    );
}
#[test]
fn mut_arg_must_be_a_mutable_not_a_plain_value() {
    expect_place_error(
        indoc::indoc! {r#"
            x = 7
            def bump(c: Mut(Int)):
                c := c + 1
            bump(&x)
            x"#},
        "cannot borrow `x`: it is a value",
    );
}
// A mutable variable passed to a *non*-`Mut` parameter is read by value (its
// current value is copied in) — the callee cannot write it back. The parameter
// annotation is a plain checking-mode declaration here, so the mutable variable's value
// type must match it.
#[test]
fn nonmut_param_reads_mut_arg_current_value() {
    check_scalar(
        indoc::indoc! {r#"
            cnt: Mut(Int) := 5
            def g(a: Int):
                a + 1
            g(cnt)"#},
        Value::int(6),
    );
}
// The enforced annotation has force even when the argument is a mutable
// variable: a `String` parameter rejects an `Int` mutable variable's value. Before
// parameter annotations were carried through lowering this compiled — the
// annotation was silently dropped and `a` inferred `Int` from the argument.
#[test]
fn nonmut_param_annotation_enforced_against_mut_arg() {
    expect_compile_error(
        indoc::indoc! {r#"
            cnt: Mut(Int) := 0
            def g(a: String):
                a
            g(cnt)"#},
        "mismatch",
    );
}
// Borrowing sibling of the above: a `Mut(Int)` mutable variable cannot bind a
// `Mut(String)` parameter — the value types must agree across the `(Mut, Mut)`
// edge. (This path is unchanged by parameter-annotation enforcement; the `Mut`
// annotation always seeded the binder type. Pinned here because nothing else
// covers a `Mut` value-type clash at a call site.)
#[test]
fn mut_param_value_type_must_match_mut_arg() {
    expect_compile_error(
        indoc::indoc! {r#"
            cnt: Mut(Int) := 0
            def g(c: Mut(String)):
                c := "x"
            g(&cnt)
            cnt"#},
        "mismatch",
    );
}
#[test]
fn single_param_borrow_still_works() {
    check_scalar(
        indoc::indoc! {r#"
            cnt: Mut(Int) := 0
            def bump(c: Mut(Int)):
                c := c + 1
            bump(&cnt)
            cnt"#},
        Value::int(1),
    );
}
// Regression: a writer that borrows its parameter and computes an *intermediate* binding
// before its mutable write (`tmp = c + 1; c := tmp`). Inlining splices the body as
// a `Let`-headed chain; `flatten_spine`'s hoist must lift the intermediate onto
// the statement spine alongside the write. Before the fix the write stayed
// trapped in the bound expression — silently returning `0` in value position and
// panicking ("marker survived") inside a loop.
#[test]
fn borrowing_writer_with_intermediate_value_position() {
    check_scalar(
        indoc::indoc! {r#"
            def f(c: Mut(Int)):
                tmp = c + 1
                c := tmp
            cnt: Mut(Int) := 0
            y = f(&cnt)
            cnt"#},
        Value::int(1),
    );
}
#[test]
fn borrowing_writer_with_intermediate_in_loop() {
    check_scalar(
        indoc::indoc! {r#"
            def f(c: Mut(Int)):
                tmp = c + 1
                c := tmp
            cnt: Mut(Int) := 0
            for i in [1, 2, 3]:
                y = f(&cnt)
            cnt"#},
        Value::int(3),
    );
}
// The writer applied as a *bare statement* (not `y = …`) with several
// intermediates: the body splices as a `Let`-chain in *effect* position, which
// `flatten_spine` must lift out of the `ExprStmt` effect too. 0 → +11 per iter.
#[test]
fn borrowing_writer_with_intermediates_bare_statement_loop() {
    check_scalar(
        indoc::indoc! {r#"
            def f(c: Mut(Int)):
                a = c + 1
                b = a + 10
                c := b
            cnt: Mut(Int) := 0
            for i in [1, 2, 3]:
                f(&cnt)
            cnt"#},
        Value::int(33),
    );
}
/// A bare `_` declares nothing, so `b: _ = a` is exactly `b = a`: a value read,
/// and writing through it is rejected the same way. This needed a special case
/// while the deref-copy was keyed on the annotation; now an initializer that is a mutable variable
/// reads through before any annotation is consulted, so `_` needs none.
#[test]
fn wildcard_annotated_copy_of_a_mutable_is_a_value_read() {
    check_scalar(
        indoc! {r#"
            a: Mut(Int) := 0
            a += 5
            b: _ = a
            b
        "#},
        Value::int(5),
    );
    expect_place_error(
        indoc! {r#"
            a: Mut(Int) := 0
            b: _ = a
            b += 1
            b
        "#},
        "not a mutable variable",
    );
}
#[test]
fn typed_deref_copy_of_mut_still_works() {
    check_scalar(
        indoc::indoc! {r#"
            a: Mut(Int) := 5
            b: Int = a
            b"#},
        Value::int(5),
    );
}

/// A deref-copy is a **snapshot at its position**, not an alias of the mutable variable: a
/// later write must not change the copied value. `x := 1; y: Int = x; x += 4; y`
/// is `1` (the value when `y` is bound), not `5`. Regression for the alias
/// inliner substituting `y → x` past a `MutWrite` — which reads the mutable variable's
/// post-write value — because the write is a `MutWrite`, not a `let` shadow the
/// rebind guard recognized. (The single-write `typed_deref_copy` above passes
/// even aliased, since the mutable variable never changes; this is the case that exposes
/// it.)
#[test]
fn deref_copy_snapshots_the_value_at_its_position() {
    check_scalar(
        indoc::indoc! {r#"
            x: Mut(Int) := 1
            y: Int = x
            x += 4
            y"#},
        Value::int(1),
    );
}

/// The complements pinning positional semantics: the mutable read *after* the
/// write is the post-write value, and a trailing read of the mutable variable itself is its
/// final value.
#[test]
fn mutable_reads_are_positional() {
    check_scalar(
        indoc::indoc! {r#"
            x: Mut(Int) := 1
            x += 4
            y: Int = x
            y"#},
        Value::int(5),
    );
    check_scalar(
        indoc::indoc! {r#"
            x: Mut(Int) := 1
            y: Int = x
            x += 4
            x"#},
        Value::int(5),
    );
}

/// A deref-copy is a plain value, so copying it again is fine: `z = y` where
/// `y: Int = x` must compile (not trip the rule-3 "unannotated `Mut` alias"
/// error). Regression for the deref-copy being bound at the mutable type, which
/// made `y` a `Mut` alias in the type system and misfired the discipline on a
/// binding the user declared `Int`.
#[test]
fn deref_copy_is_a_value_not_a_mutable_alias() {
    check_scalar(
        indoc::indoc! {r#"
            x: Mut(Int) := 1
            y: Int = x
            z = y
            z"#},
        Value::int(1),
    );
}

/// A mutable variable passed to a **value** parameter reads, and the read carries the mutable variable's
/// value type all the way through inlining.
///
/// The mutable variable is unwritten, so its value type is still its seed's singleton
/// (`Mut({Int | __elem == 5}, ?d)`), and a parameter whose type is left to inference takes
/// that refinement, because the call site is typed against the dereferenced value.
/// Beta-reduction then has to discharge a refinement demanded of the value against an
/// argument node still stamped with the place type: the `Mut` survives on the bare `Var` for
/// the phase to find the read. Reading through the place is what makes the two
/// comparable; comparing the stamp directly asks a place type to entail a fact about a value
/// and trips `inline`'s entailment assert.
///
/// The last two cases are the surrounding ones that reach the same parameter *without* a
/// refinement, so a future narrowing of the read shows up as a difference between the
/// cases rather than as silence. Each is a distinct reason for the singleton not to
/// arrive: an exact annotation is a specialization boundary that fixes the domain at
/// `Int`, and a use demanding `Int` widens an inferred parameter. A **bounded**
/// annotation is not one of them — it constrains without fixing, so it lands on the
/// singleton exactly as no annotation does.
#[rstest]
#[case::unannotated(indoc! {r#"
    def id(v):
        v
    x := 5
    id(x)
"#})]
#[case::bounded(indoc! {r#"
    def id(v <: Int):
        v
    x := 5
    id(x)
"#})]
#[case::exact(indoc! {r#"
    def id(v: Int):
        v
    x := 5
    id(x)
"#})]
#[case::widened_by_use(indoc! {r#"
    def inc(v):
        v + 1
    x := 4
    inc(x)
"#})]
fn a_mut_var_passed_to_a_value_parameter_reads_its_value(#[case] code: &str) {
    check_scalar(code, Value::int(5));
}

/// The same read from *inside* the loop that writes the mutable variable — the combination the
/// cases above leave out. The value type is the join over seed and writes, so no
/// singleton survives and it is not the refinement branch that carries this one; what it
/// pins is that a mutable variable still reaches a UDF as a per-iteration read.
#[test]
fn a_mut_var_read_through_a_udf_inside_its_own_loop() {
    check_scalar(
        indoc! {r#"
            def id(v):
                v
            x := 5
            for i in [1, 2, 3]:
                x += id(x)
            x
        "#},
        Value::int(40),
    );
}

/// Writing a deref-copy is rejected — `y: Int = x` is immutable, so `y += 1` is
/// the "not a mutable variable" error, never a silent mutable write. Regression for a
/// write-site demand coalescing the `Int`-declared `y`'s `.ty` to `Mut` and the
/// write-target check trusting `.ty` over the annotation.
#[test]
fn write_to_deref_copy_rejected() {
    expect_place_error(
        indoc::indoc! {r#"
            x: Mut(Int) := 1
            y: Int = x
            y += 1
            y"#},
        "not a mutable variable",
    );
}

#[test]
fn genuine_mutable_still_accumulates() {
    check_scalar(
        indoc::indoc! {r#"
            x: Mut(Int) := 0
            for i in [1, 2, 3]:
                x += i
            x"#},
        Value::int(6),
    );
}

// ---------------------------------------------------------------------------
// Explicit borrows select the call shape independently of callee names.
// ---------------------------------------------------------------------------

/// Regression: a non-`Mut` `def` that redefines an earlier `Mut`-param `def` of
/// the same name in one block must lower its calls *tupled* (last definition
/// wins). Before the fix the earlier `Mut` registration stuck, so `f(10, 20)`
/// lowered curried (`20 ▷ (10 ▷ f)`) against a 2-tuple lambda — a miscompile.
#[test]
fn non_mut_redef_shadows_mut_param_fn_lowers_tupled() {
    check_scalar(
        indoc::indoc! {r#"
            def f(c: Mut(Int)):
                c += 1
            def f(a, b):
                a + b
            f(10, 20)"#},
        Value::int(30),
    );
}

/// Regression: a `Mut`-param `def` local to a nested scope (here a function
/// body) must not leak its curried call shape to a same-named top-level `def`.
/// Statement blocks lower right-to-left, so the top-level `bump(3, 4)` call is
/// lowered *after* `outer`'s body registers a nested `Mut`-param `bump`; without
/// block-scoping the leak made that call lower curried against the 2-tuple
/// top-level `bump`. `r = bump(3,4) = 7`; `outer(100)` bumps `y` once then adds
/// 100 → 101; total 108.
#[test]
fn nested_mut_param_fn_does_not_leak_to_outer_same_named_call() {
    check_scalar(
        indoc::indoc! {r#"
            def bump(a, b):
                a + b
            r = bump(3, 4)
            def outer(z):
                def bump(c: Mut(Int)):
                    c += 1
                y: Mut(Int) := 0
                bump(&y)
                y + z
            r + outer(100)"#},
        Value::int(108),
    );
}

/// Regression: a borrowing writer loop as the program's *final*
/// statement (its mutable-variable value unobserved) must lower — mirroring the same loop
/// in middle position. Before the fix `lower_final_stmt` lacked the hidden-writer
/// fallback and rejected it with "must end in a yield/feed".
#[test]
fn trailing_hidden_writer_loop_compiles() {
    let code = indoc::indoc! {r#"
        def bump(c: Mut(Int)):
            c += 1
        cnt: Mut(Int) := 0
        for x in [1, 2, 3]:
            bump(&cnt)"#};
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn Consumer> = Box::new(|| {});
    let loaded = LoadedProgram::test(code);
    let result = compile_program(&mut ctx, &loaded, consumer);
    assert!(
        result.is_ok(),
        "expected a trailing hidden-writer loop to compile, got:\n{}",
        result
            .err()
            .map(|e| render_errors(&e, loaded.sources()))
            .unwrap_or_default()
    );
}

// ---------------------------------------------------------------------------
// Compound (tuple / record) mutable variables
//
// A mutable variable holds one `Value`, so a tuple/record accumulator is a materialized
// `Scalar(Record)` in the changelog, while a tuple/record literal compiles to
// a struct-of-arrays `Record` tiling. The two representations are reconciled at
// the mutable variable boundaries (`seed_value` seeding, `flat_merge` decision
// values, `ExtractFinal` extent-match) via `materialize_collections` /
// `column_value_to_tile`. These pin that a compound induction accumulator folds,
// reads-its-own-writes, and carries correctly.
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
// Unconditional: the whole tuple is overwritten each step → final write (3, 3).
#[case(indoc::indoc! {r#"

    acc := (0, 0)
    for i in [1, 2, 3]:
        acc := (i, i)
    acc"#}, make_tuple(&[Value::int(3), Value::int(3)]))]
// Read-your-writes across both fields: acc.0 = 0+1+2+3 = 6, acc.1 = 10+1+2+3 = 16.
#[case(indoc::indoc! {r#"

    acc := (0, 10)
    for i in [1, 2, 3]:
        acc := (acc.0 + i, acc.1 + i)
    acc"#}, make_tuple(&[Value::int(6), Value::int(16)]))]
// Single-arm conditional write to a tuple: fires at i>1 → final (3, 3).
#[case(indoc::indoc! {r#"

    acc := (0, 0)
    for i in [1, 2, 3]:
        if i > 1:
            acc := (i, i)
    acc"#}, make_tuple(&[Value::int(3), Value::int(3)]))]
// if/else both arms write different tuples: i=3 → i>2 arm → (3, 30).
#[case(indoc::indoc! {r#"

    acc := (0, 0)
    for i in [1, 2, 3]:
        if i > 2:
            acc := (i, i * 10)
        else:
            acc := (i, i)
    acc"#}, make_tuple(&[Value::int(3), Value::int(30)]))]
// Trailing carries: writes at i<3 (1,2), carries at 3,4,5 → final (2, 2).
#[case(indoc::indoc! {r#"

    acc := (0, 0)
    for i in [1, 2, 3, 4, 5]:
        if i < 3:
            acc := (i, i)
    acc"#}, make_tuple(&[Value::int(2), Value::int(2)]))]
// Heterogeneous tuple (Int, String).
#[case(indoc::indoc! {r#"

    acc := (0, "a")
    for i in [1, 2]:
        acc := (i, "b")
    acc"#}, make_tuple(&[Value::int(2), Value::String("b".into())]))]
// Three-tuple.
#[case(indoc::indoc! {r#"

    acc := (0, 0, 0)
    for i in [1, 2, 3]:
        acc := (i, i * 2, i * 3)
    acc"#}, make_tuple(&[Value::int(3), Value::int(6), Value::int(9)]))]
// Named record mutable variable.
#[case(indoc::indoc! {r#"

    acc := (x=0, y=0)
    for i in [1, 2, 3]:
        acc := (x=i, y=i + i)
    acc"#}, make_record(&[("x", Value::int(3)), ("y", Value::int(6))]))]
fn test_compound_mut_var(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Projecting a field off the final tuple accumulator: `acc.0` after the loop.
#[test]
fn test_compound_mut_var_field_read() {
    check_scalar(
        indoc::indoc! {r#"

            acc := (0, 0)
            for i in [1, 2, 3]:
                acc := (acc.0 + i, acc.1)
            acc.0"#},
        Value::int(6),
    );
}

/// A nested tuple `((i, i), i)` — `scalar_tile_to_column_value` /
/// `column_value_to_tile` recurse through the nested record.
#[test]
fn test_compound_mut_var_nested() {
    check_scalar(
        indoc::indoc! {r#"

            acc := ((0, 0), 0)
            for i in [1, 2]:
                acc := ((i, i), i)
            acc"#},
        make_tuple(&[make_tuple(&[Value::int(2), Value::int(2)]), Value::int(2)]),
    );
}

// A nested `for` compiles to a nested recurrence — one inner `Transact` per position of the
// loop around it — and `tests/it/compilation_pipeline/nested_loops.rs` is where that lives.
// A `:=` *between* the loops is the case this file's sequential-mutable-variable
// reasoning turns on, and it is pinned there as
// `a_mutable_variable_may_be_introduced_between_the_loops`.

/// A `mut` loop over a **product** domain runs its positions in pair order, at every
/// spelling: let-bound, inline, and joined. Its positions are records, and the drive and its
/// readers release what they have consumed as a staircase over the fields
/// (`Predicate::at_or_below`). A loop over a **map** is the one-field case: its positions are
/// keys, released as bounds like any other ([`a_mut_loop_over_a_map_carries_its_accumulator`]).
#[rstest]
#[case::let_bound(
    indoc! {r#"
        xs = [1, 2]
        ys = [10, 20]
        prod = [x + y for x in xs for y in ys]
        n := 0
        for l in prod:
            n := n + l
        n
    "#},
    66
)]
#[case::inline(
    indoc! {r#"
        xs = [1, 2]
        ys = [10, 20]
        n := 0
        for l in [x + y for x in xs for y in ys]:
            n := n + l
        n
    "#},
    66
)]
// The join spelling, whose domain is refined as well as a product.
#[case::joined(
    indoc! {r#"
        xs = [1, 2, 3]
        ys = [2, 3, 4]
        n := 0
        for l in [x for x in xs for y in ys if x == y]:
            n := n + l
        n
    "#},
    5
)]
// Order-dependent: the drive runs `(1, 3) (1, 4) (2, 3) (2, 4)`.
#[case::in_pair_order(
    indoc! {r#"
        acc := 0
        for d in [x * 10 + y for x in [1, 2] for y in [3, 4]]:
            acc := acc * 100 + d
        acc
    "#},
    13142324
)]
fn a_mut_loop_over_a_product_domain_runs_in_pair_order(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A `Lambda` param may still bind a mutable variable — that is a borrowed parameter, where
/// the mutable variable genuinely crosses a function boundary. Pinned because `emit_let`
/// now reads through an initializer that is a mutable variable, and widening that to argument
/// positions would silently turn every `Mut` parameter into a value copy: the
/// callee would write a snapshot and the caller would observe nothing.
#[test]
fn a_mut_param_still_binds_a_mut_var() {
    check_scalar(
        indoc! {r#"
            def bump(c: Mut(Int)):
                c += 1
            x := 0
            bump(&x)
            x
        "#},
        Value::int(1),
    );
}

#[test]
fn a_non_mut_parameter_annotation_is_enforced_in_a_curried_function() {
    check_compile_error(
        indoc! {r#"
            def f(a: Int, m: Mut(Int)):
                m := 1

            total: Mut(Int) := 0
            f("hello", &total)
            total
        "#},
        "Type mismatch for this call: expected Int, found String",
    );
}

#[test]
fn a_declared_curried_parameter_still_accepts_its_own_type() {
    check_scalar(
        indoc! {r#"
            def f(a: Int, m: Mut(Int)):
                m := a

            total: Mut(Int) := 0
            f(3, &total)
            total
        "#},
        Value::int(3),
    );
}

/// The curried chain is genuinely nested, so the annotation's scope holds the
/// parameters to its left — why `reject_annotation_references` skips this path.
/// The reference resolves: the call is decided against the refinement with the
/// parameter to its left discharged (`__elem >= 1`), rather than reported as an
/// unbound variable. A forward reference names a binder no enclosing scope holds,
/// so it is an ordinary unbound variable and nothing needs to reject it.
#[test]
fn a_curried_parameter_annotation_may_name_a_parameter_to_its_left() {
    check_scalar(
        indoc! {r#"
            def f(a: Int, c: {Int where _ >= a}, m: Mut(Int)):
                m := c

            total: Mut(Int) := 0
            f(1, 5, &total)
            total
        "#},
        Value::int(5),
    );
    // The same call with the refinement violated. `Int@1` entails neither
    // `__elem >= 5` structurally nor semantically, and the diagnostic states the
    // refinement at the call, with `a` discharged to its argument.
    check_compile_error(
        indoc! {r#"
            def f(a: Int, c: {Int where _ >= a}, m: Mut(Int)):
                m := c

            total: Mut(Int) := 0
            f(5, 1, &total)
            total
        "#},
        "expected {Int where _ >= 5}, found {Int where _ == 1}",
    );
    check_compile_error(
        indoc! {r#"
            def f(c: {Int where _ >= b}, b: Int, m: Mut(Int)):
                m := c

            total: Mut(Int) := 0
            f(5, 1, &total)
            total
        "#},
        "Unbound variable: 'b'",
    );
}

#[test]
fn a_feed_parameter_annotation_constrains_what_is_fed() {
    check_compile_error(
        indoc! {r#"
            def fw(c: Mut(Int), o: Feed(String)):
              o << c
              c += 1
            x := 0
            out: Feed(_)
            for i in [1, 2, 3]:
              fw(&x, &out)
            out
        "#},
        "expected String, found Int",
    );
}

#[test]
fn a_feed_parameter_annotation_is_exact_and_takes_one_argument() {
    check_compile_error(
        indoc! {r#"
            def fw(c: Mut(Int), o <: Feed(Int)):
              o << c
              c += 1
            x := 0
            out: Feed(_)
            for i in [1, 2, 3]:
              fw(&x, &out)
            out
        "#},
        "bounds a feed by its own type",
    );
    check_compile_error(
        indoc! {r#"
            def fw(c: Mut(Int), o: Feed(Int, Int)):
              o << c
              c += 1
            x := 0
            out: Feed(_)
            for i in [1, 2, 3]:
              fw(&x, &out)
            out
        "#},
        "`Feed` takes one type argument: `Feed(T)`",
    );
}

// A write inside a block right-hand side is a write like any other: the
// mutability phases put it back on the statement spine by pushing the binding
// into the branches, so the block right-hand side and the statement `if`
// spelling of the same conditional agree. The cases cover the two write
// operators, `if` and `match`, and the three positions a block right-hand side
// sits in: a for-loop body, the top level, and a `with begin():` block.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc += i
                0
            else:
                0
        yield t
    acc"}, Value::int(5))]
// The branch's value reads the write, so the two must be ordered: the write is
// lifted onto the branch's spine ahead of the value it binds.
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc += i
                acc
            else:
                0
        yield t
    acc"}, Value::int(5))]
// Both arms write, so neither is the carry: the writer decision commits at
// every position and the values differ per path.
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc += i
                0
            else:
                acc += 100
                0
        yield t
    acc"}, Value::int(105))]
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc := i
                0
            else:
                0
        yield t
    acc"}, Value::int(3))]
#[case(indoc! {"
    acc := 0
    t = if True:
            acc += 1
            0
        else:
            0
    acc"}, Value::int(1))]
#[case(indoc! {"
    acc := 0
    t = match `some(3):
            case `some(n):
                acc += n
                0
            case `none:
                0
    acc"}, Value::int(3))]
fn test_block_right_hand_side_write_accumulates(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A transactional write inside a block right-hand side commits with the rest
/// of its block. `transact_phase` runs before the letrec phase and walks the
/// block itself, so the same normalization runs ahead of it.
///
/// `r = 10` does not pass the guard, so nothing is written that round;
/// `r = 20` writes `80` then reads it back for the `- 1`; `r = 30` writes `49`
/// and then `48`.
#[rstest]
#[timeout(Duration::from_secs(30))]
fn test_transactional_write_inside_a_block_right_hand_side() {
    check_scalar(
        indoc! {"
            pool: Cell(Int) := 100
            for r in [10, 20, 30]:
                with begin():
                    step = if r > 15:
                            pool := pool - r
                            1
                        else:
                            0
                    pool := pool - step
            await_final(pool)"},
        Value::int(48),
    );
}

/// The statement `if` spelling of the first case above, which the block
/// right-hand side agrees with.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn test_statement_if_accumulates() {
    check_scalar(
        indoc! {"
            acc := 0
            for i in [1, 2, 3]:
                if i > 1:
                    acc += i
                yield 0
            acc"},
        Value::int(5),
    );
}

/// A mutable variable the block itself declares is written normally: the
/// declaration and every write share the block's scope, so the advance reaches
/// every read of it. The block's value is the accumulator's.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    t = if True:
            s := 0
            for i in [1, 2]:
                s += i
            s
        else:
            0
    t"})]
#[case(indoc! {"
    acc := 0
    for j in [1]:
        t = if True:
                s := 0
                for i in [1, 2]:
                    s += i
                s
            else:
                0
        yield t
    3"})]
fn test_block_right_hand_side_writes_its_own_mutable(#[case] code: &str) {
    check_scalar(code, Value::int(3));
}

// A write inside a statement `if` outside a for-loop body carries past the
// conditional. There is no recurrence to hold it there, so the continuation is
// pushed into the branches instead and each write's advance scopes over it.
// Inside a loop body the same shape is the recurrence's, and is left alone —
// the last case is that one, unchanged.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    if True:
        acc += 1
    else:
        acc += 0
    acc"}, Value::int(1))]
#[case(indoc! {"
    acc := 0
    if False:
        acc += 1
    else:
        acc += 7
    acc"}, Value::int(7))]
#[case(indoc! {"
    def f(c: Bool) => Int:
        acc := 0
        if c:
            acc += 4
        else:
            acc += 9
        acc
    f(True)"}, Value::int(4))]
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        if i > 1:
            acc += i
        yield 0
    acc"}, Value::int(5))]
fn test_statement_if_write_carries_past_the_conditional(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

// A conditional nested inside a block right-hand side's branch. The inner one
// normalizes first, which leaves its writes on the branches of a `Case` standing
// where a statement stood, so the enclosing binding pushes only if
// `spine_writes_mut` follows a `Case`'s branches as well as a spine. Every path
// through the outer branch writes, and the continuation lands on each of them.
#[rstest]
#[timeout(Duration::from_secs(10))]
// A statement `if` inside the branch.
#[case(indoc! {"
    acc := 0
    x = if True:
            if True:
                acc += 2
            else:
                acc += 0
            1
        else:
            0
    acc + x"}, Value::int(3))]
// A block right-hand side inside the branch.
#[case(indoc! {"
    acc := 0
    x = if True:
            y = if True:
                    acc += 2
                    1
                else:
                    0
            y
        else:
            0
    acc + x"}, Value::int(3))]
// The nested block right-hand side's value is computed with, so its terminal is
// not the branch's.
#[case(indoc! {"
    acc := 0
    x = if True:
            y = if True:
                    acc += 2
                    1
                else:
                    0
            y + 10
        else:
            0
    acc + x"}, Value::int(13))]
// The branch the scrutinee does not take is the nesting one.
#[case(indoc! {"
    acc := 1
    x = if False:
            0
        else:
            y = if True:
                    acc += 5
                    2
                else:
                    0
            y
    acc + x"}, Value::int(8))]
fn test_nested_conditional_write_carries_out_of_a_block_right_hand_side(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

// A branch's value reads what that branch wrote — the write is sequenced ahead
// of the terminal on the branch's own spine, so the read-your-writes
// environment `WriterWalk` threads already carries it
// (`docs/chl-spec.md`, "4.3 Assignment forms").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc += i
                acc
            else:
                0
        yield t
    acc"}, Value::int(5))]
#[case(indoc! {"
    acc := 10
    t = if True:
            acc += 5
            acc
        else:
            0
    t"}, Value::int(15))]
fn test_a_branch_value_reads_what_the_branch_wrote(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// The value of an `if` or `match` whose branches write merges as a written variable does:
// `Case[𝑔ᵢ → 𝑣ᵢ]` over the values the branches end in, read where it is bound.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::read_twice(indoc! {"
    out = test_sink()
    acc := 0
    for i in [1, 2, 3]:
        t = if i > 1:
                acc += 1
                i * 3
            else:
                i
        acc += t + t
        out << acc
"}, "[2, 15, 34]")]
#[case::elif(indoc! {"
    out = test_sink()
    acc := 0
    for i in [1, 2, 3, 4]:
        t = if i == 1:
                acc += 10
                acc
            elif i == 2:
                acc += 1
                acc * 2
            else:
                0
        out << t + acc
"}, "[20, 33, 11, 11]")]
#[case::match_arms(indoc! {"
    out = test_sink()
    acc := 0
    for i in [1, 2, 3]:
        o = Option::some(i) if i > 1 else Option::none
        t = match o:
                case Option::some(v):
                    acc += v
                    v * 10
                case Option::none:
                    0
        out << t + acc
"}, "[0, 22, 35]")]
#[case::match_with_a_default_arm(indoc! {"
    out = test_sink()
    acc := 0
    for i in [1, 2, 3]:
        o = Option::some(i) if i > 1 else Option::none
        t = match o:
                case Option::some(v):
                    acc += v
                    ()
                case _:
                    ()
        out << acc
"}, "[0, 2, 5]")]
#[case::nested(indoc! {"
    out = test_sink()
    acc := 0
    for i in [1, 2, 3, 4]:
        t = if i > 1:
                u = if i > 2:
                        acc += 100
                        1
                    else:
                        acc += 10
                        2
                u + acc
            else:
                0
        out << t
"}, "[0, 12, 111, 211]")]
fn a_writing_branch_value_merges_as_a_variable(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

// Outside a loop, a writing `if` or `match` merges into one value: its branches end in what
// it binds and what each variable they write holds, and the statements after it read that.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::statement_ifs(indoc! {"
    x := 1
    y := 0
    i = 3
    if i > 1:
        x := x + x
        y += 1
    else:
        y += 2
    if i > 5:
        x := x * 100
    else:
        y += 10
    if x > 1:
        x := x + y
    else:
        x := x - 1
    x * 1000 + y
"}, Value::int(13011))]
#[case::value_if(indoc! {"
    acc := 0
    i = 2
    t = if i > 1:
            acc += 5
            acc * 3
        else:
            0
    t + acc
"}, Value::int(20))]
#[case::value_match(indoc! {"
    acc := 0
    o = Option::some(4)
    t = match o:
            case Option::some(v):
                acc += v
                v * 10
            case Option::none:
                0
    t + acc
"}, Value::int(44))]
#[case::nested(indoc! {"
    acc := 0
    i = 3
    t = if i > 1:
            u = if i > 2:
                    acc += 100
                    1
                else:
                    acc += 10
                    2
            u + acc
        else:
            0
    t
"}, Value::int(101))]
#[case::declaration_in_a_branch(indoc! {"
    x := 1
    i = 3
    if i > 1:
        z := 5
        z += 1
        x := x + z
    else:
        x := 0
    x
"}, Value::int(7))]
#[case::function_writing_in_an_if(indoc! {"
    def bump(c: Mut(Int), i):
        if i > 1:
            c += i
        else:
            c += 100
    acc := 5
    bump(&acc, 3)
    bump(&acc, 0)
    acc
"}, Value::int(108))]
// A written map is a sum, so this `if` keeps taking the statements after it into each branch.
#[case::writing_a_map(indoc! {"
    m: Mut(Map(Int, Int)) := box(map([(1, 10)]))
    i = 3
    if i > 1:
        m := box(map([(2, 20), (3, 30)]))
    else:
        m := box(map([(4, 40)]))
    sum(m)
"}, Value::int(50))]
#[case::writing_a_map_beside_an_int(indoc! {"
    m: Mut(Map(Int, Int)) := box(map([(1, 10)]))
    n := 0
    i = 3
    if i > 1:
        m := box(map([(2, 20), (3, 30)]))
        n := 1
    else:
        m := box(map([(4, 40)]))
        n := 2
    sum(m) + n
"}, Value::int(51))]
#[case::a_map_as_its_value(indoc! {"
    m: Mut(Map(Int, Int)) := box(map([(1, 10)]))
    i = 3
    t = if i > 1:
            m := box(map([(2, 20), (3, 30)]))
            m
        else:
            m
    sum(t)
"}, Value::int(50))]
fn a_top_level_writing_if_merges_into_one_value(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A write in a `match` arm reaches the same normalization an `if` branch's
// does. Lifting the write onto the arm's spine leaves the arm computing over a
// name bound outside the `match`, which is point-free by the `const` lift in
// `elim_lambda` — see `test_const_lifted_arm_is_point_free` in `variants.rs`
// for the write-free shape that bounds it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(indoc! {"
    acc := 0
    match `some(3):
        case `some(n):
            acc += n
        case `none:
            acc += 0
    acc"}, Value::int(3))]
#[case(indoc! {"
    acc := 0
    t = match `some(3):
            case `some(n):
                acc += n
                0
            case `none:
                acc += 0
                0
    acc"}, Value::int(3))]
// The arm the scrutinee does not take is the one that writes.
#[case(indoc! {"
    acc := 1
    match `none:
        case `some(n):
            acc += n
        case `none:
            acc += 6
    acc"}, Value::int(7))]
fn test_match_arm_write_carries(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A comprehension over a boxed collection is a plain collection over the witness the value
/// carries (`docs/chl-spec.md`, "7.4 `box`"), so it does not initialize a variable annotated
/// with a sum until it is boxed. The report names the two kinds and the remedy.
#[test]
fn a_plain_collection_initializing_a_sum_is_told_to_box() {
    check_compile_error(
        indoc! {r#"
            held = box(map([("btc", 2), ("eth", 1)]))
            qty: Cell(Map(String, Int)) := [q * 10000 for q in held]
            await_final(qty)
        "#},
        "a plain collection reached a sum",
    )
}

/// `test(x)` passes the mutable variable itself, and the declared output
/// `{Int | __elem == a + a}` discharges its binder to the argument's term — so
/// `x` lands in a refinement, which no binding form can keep it out of. The
/// program compiles until the unified phase, which has no history to rewrite a
/// mutable reference inside a type into.
///
/// What the pin holds is an internal error, not a diagnostic: the panic reads
/// as a compiler bug for a program that is simply ill-typed. Pinned until the
/// case reports a user error, so the day it does the pin says so.
#[test]
fn dependent_codomain_discharges_mut_var_argument_into_refinement() {
    check_compile_error(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            def test(a: {Int where _ >= 0}) => {Int where _ >= 0}:
                a ^+ a
            test(x)
        "#},
        "mutable place type survived the unified phase",
    )
}

/// `^=` binds `x1` without a definiens, so the body's type is lifted with `x1`
/// in it rather than with `x` discharged into it: the body types as
/// `{Int | __elem == a + x1}`, and `x1`'s own refinement is what admits that
/// against the declared output. The call is still `test(x)`, so the program
/// stops where its sibling above stops — at the same internal error, pinned
/// for the same reason.
#[test]
fn dependent_codomain_via_snapshot_binder_reaches_the_boundary() {
    check_compile_error(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            def test(a: {Int where _ >= 0}) => {Int where _ >= 0}:
                x1 ^= x
                a ^+ x1
            test(x)
        "#},
        "mutable place type survived the unified phase",
    )
}

/// This test passes type inference because the body of the `x0 = x`
/// let binding is a function with an explicitly annotated type that
/// does not mention `x`. The call `test(x)` is what carries the mutable
/// variable into a refinement, so the program stops at the same internal
/// error as the two above, pinned for the same reason.
#[test]
fn call_site_argument_carries_mut_var_into_refinement() {
    check_compile_error(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            x0 = x
            def test(a: {Int where _ >= 0}) => {Int where _ >= 0}:
                a ^+ x0
            test(x)
        "#},
        "mutable place type survived the unified phase",
    )
}

/// The same binder at the top level, with the function's output annotation
/// removed so the inferred output stands: `{Int | __elem == a + x0}`, naming
/// the opaque binder and not the mutable variable.
///
/// The call supplies `x0`, so nothing carries the mutable variable into a
/// refinement and the program runs. Written `test(x)` it fails instead, because
/// a dependent codomain discharges its binder to the *argument's* term — the
/// case the three above pin.
#[test]
fn passing_a_snapshot_instead_of_the_mut_var_avoids_the_refinement_leak() {
    check_scalar(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            x0 ^= x
            def test(a: {Int where _ >= 0}):
                a ^+ x0
            test(x0)
        "#},
        Value::int(0),
    )
}

/// The declared restriction is what each write answers to: `{Int | __elem ==
/// x0 ^+ 1}` entails `__elem >= 0` given `x0 >= 0`, which is the type the read
/// binds at. Decided by the solver, in the scope the walk builds from the
/// program (`src/ccl/design/type-inference.md`, "The scope a query runs in").
#[test]
fn write_typechecks_against_the_solver_scope_built_from_the_program() {
    check_scalar(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            for p in [1,2,3]:
                x0 ^= x
                x1 = x0 ^+ 1
                x := x1
            x
        "#},
        Value::int(3),
    )
}

/// The transactional sibling of the case above: each write answers to the declared
/// restriction of a cell.
#[test]
fn transactional_write_answers_to_the_declared_restriction() {
    check_scalar(
        indoc! {r#"
            x: Cell({Int where _ >= 0}) := 0
            for p in [1,2,3]:
                with begin():
                    x0 ^= x
                    x1 = x0 ^+ 1
                    x := x1
            await_final(x)
        "#},
        Value::int(3),
    )
}

/// The transparent copy `x0 = x` does not carry the mutable variable into the
/// refinement: `crate::ccl::mut_read` names the read with an opaque binder, so
/// the discharge of `x0` stops at that binder. `x0 >= 0` is the binder's own
/// refinement, kept past its scope, and what admits the sum against the
/// declaration.
#[test]
fn opaque_binder_copy_does_not_carry_the_mut_var_into_a_refinement() {
    check_scalar(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            x0 = x
            x1 = x0 ^+ x0
            x1
        "#},
        Value::int(0),
    )
}

#[test]
fn bare_snapshot_of_a_refined_mut_var_reads_its_value() {
    check_scalar(
        indoc! {r#"
            x: Mut({Int where _ >= 0}) := 0
            x1 = x
            x1
        "#},
        Value::int(0),
    )
}

#[test]
fn let_in_for_list() {
    check_scalar(
        indoc! {r#"
x := 0
a = 1
for p in [a,2,3]:
    x += p
x
"#},
        Value::int(6),
    )
}

/// A computed element reaches the loop source as the literal planning folded it to
/// (`src/ccl/planning/const_fold.rs`), so the source is a constant list and the loop
/// runs over it.
#[test]
fn expr_in_for_list() {
    check_scalar(
        indoc! {r#"
x := 0
for p in [2 - 1,2,3]:
    x += p
x
"#},
        Value::int(6),
    )
}

/// The same fold through a `let`: the binding's literal is substituted into the
/// element position before the element is asked for a value.
#[test]
fn let_expr_in_for_list() {
    check_scalar(
        indoc! {r#"
x := 0
a = 2 - 1
for p in [a,2,3]:
    x += p
x
"#},
        Value::int(6),
    )
}

#[test]
fn refined_mut_var_with_two_snapshot_writes_per_iteration() {
    check_scalar(
        indoc! {r#"
x: Mut({Int where _ >= 0}) := 0
for p in [1,2,3]:
    x := x ^+ 1
    x := x ^+ 2
x
"#},
        Value::int(9),
    )
}

/// A snapshot write to a mutable variable with no annotation. The contribution
/// `{Int | __elem == __read + 1}` names the read binder, and the value variable
/// it lands on was minted at the declaration, outside that binder. The binder is
/// opaque, which puts it in every telescope of the walk. The join over the seed
/// and the write establishes neither predicate, so the variable types as `Int`.
#[test]
fn snapshot_write_to_an_unannotated_mut_var() {
    check_scalar(
        indoc! {r#"
x := 0
x := x ^+ 1
x
"#},
        Value::int(1),
    )
}

/// Each use of a definition inlines its own copy of the definition's mutable variable, under
/// the declaration's one name and at the type of that use's specialization. Each write reads the
/// declaration in scope (`mut_elim::Declared`), so the tuple copy and the `Int` copy keep their
/// own types.
#[test]
fn copies_of_one_definition_keep_their_mutable_variables_apart() {
    check_scalar(
        indoc! {r#"
def lastof(c, d):
    last := d
    for v in c:
        last := v
    last
lastof([(1, 2)], (0, 0)).0 + lastof([1, 5, 2], 0)
"#},
        Value::int(3),
    )
}

/// BUG: a value `if` whose condition calls a function with a loop fails to compile. Inlining
/// copies the loop into the condition, and `lambda_elim` makes the condition a refinement
/// predicate, which holds no statement shape. The debug build rejects the predicate there; the
/// release build fails later, comparing the predicate's `letrec`. Binding the call to a name
/// before the `if` compiles. The expected result is `1`. Remove `should_panic` when fixed; the
/// assertion then checks the language result.
#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "a refinement predicate holds a `LetRec`")
)]
#[cfg_attr(
    not(debug_assertions),
    should_panic(expected = "which no term this walk compares holds")
)]
fn bug_a_value_if_condition_calling_a_loop() {
    check_scalar(
        indoc! {r#"
def lastof(c, d):
    last := d
    for v in c:
        last := v
    last
1 if lastof(["a", "b"], "z") == "b" else 0
"#},
        Value::int(1),
    )
}

/// BUG: a comprehension filter that calls a function with a loop fails to compile. The filter is
/// a refinement of the source's domain, and inlining copies the loop into that predicate, which
/// holds no statement shape. The debug build rejects the predicate there; the release build
/// fails after inlining, at the mutable variable the predicate declares. The filter reads the
/// element, so no binding outside the comprehension can stand for the call. The expected result
/// is `6`. Remove `should_panic` when fixed; the assertion then checks the language result.
#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "a refinement predicate holds a `MutDecl`")
)]
#[cfg_attr(
    not(debug_assertions),
    should_panic(expected = "mutable place type survived the unified phase")
)]
fn bug_a_comprehension_filter_calling_a_loop() {
    check_scalar(
        indoc! {r#"
def lastof(c, d):
    last := d
    for v in c:
        last := v
    last
sum([x for x in [1, 2, 3] if lastof([x, 7], 0) > 5])
"#},
        Value::int(6),
    )
}

/// The same shape with the opaque binder written by hand rather than minted by
/// `mut_read`: one rule covers both, since what admits the contribution is the
/// binder's opacity and not which pass introduced it.
#[test]
fn snapshot_write_through_a_user_written_opaque_binder() {
    check_scalar(
        indoc! {r#"
x := 0
x0 ^= 5
x := x0 ^+ 1
x
"#},
        Value::int(6),
    )
}

/// A seed that reads another mutable variable, and no write to join it with. The
/// seed's refinement is the value variable's only contribution, so it survives —
/// naming the read binder outside the scope that bound it.
#[test]
fn a_seed_reading_another_mut_var_keeps_its_refinement() {
    check_scalar(
        indoc! {r#"
y := 3
x := y ^+ 1
x
"#},
        Value::int(4),
    )
}

#[test]
fn snapshot_operator_works_on_an_immutable_binding() {
    check_scalar(
        indoc! {r#"
x = 0
y ^= x
z = y ^+ 1
z
"#},
        Value::int(1),
    )
}

/// An induction variable over an unrefined list carries no refinement, so a write that
/// needs `p >= 0` is rejected. The exact annotation `Array(3, Int)` drops the elements'
/// refinement.
#[test]
fn unrefined_induction_variable_write_rejected() {
    check_compile_error(
        indoc! {r#"
x: Mut({Int where _ >= 0}) := 0
ps: Array(3, Int) = [1,2,3]
for p in ps:
    x := x ^+ p
    x := x ^+ p
x
"#},
        "Type mismatch for write to mutable variable `x`",
    )
}

/// An induction variable over a list literal has the join of its elements' types,
/// `{Int where _ == 1 or _ == 2 or _ == 3}`, which shows `x ^+ p >= 0`.
#[test]
fn an_induction_variable_over_a_list_literal_is_refined_by_its_elements() {
    check_scalar(
        indoc! {r#"
x: Mut({Int where _ >= 0}) := 0
for p in [1,2,3]:
    x := x ^+ p
    x := x ^+ p
x
"#},
        Value::int(12),
    )
}

#[test]
fn refined_induction_variable_via_annotated_array_write_succeeds() {
    check_scalar(
        indoc! {r#"
x: Mut({Int where _ >= 0}) := 0
ps: Array(3, {Int where _ >= 1}) = [1,2,3]
for p in ps:
    x := x ^+ p
    x := x ^+ p
x
"#},
        Value::int(12),
    )
}

/// A write inside a loop crosses the loop's target binder, so the edge into the mutable
/// variable joins over every value of `p` (`src/ccl/design/type-inference.md`, "A
/// contribution crosses the binders after its target"): the refinement
/// `{Int | __elem == __read + p}` states a value per `p`, and the join drops it.
#[test]
fn a_write_in_a_loop_joins_over_the_loop_binder() {
    check_scalar(
        indoc! {r#"
x := 0
for p in [1,2,3]:
    x := x ^+ p
x
"#},
        Value::int(6),
    )
}

/// A collection written to a mutable variable inside a loop, whose keys depend on the loop
/// variable: the variable's type is the join of every value written to it, and collections
/// over different keys have no join. `sum` compares the written keys with the seed's before
/// the variable's type is materialized, and the report is still the keys naming `r`.
#[test]
fn a_write_of_rows_whose_keys_vary_with_the_loop_has_no_join() {
    check_compile_error(
        indoc! {r#"
m := [1, 2, 3]
for r in [1, 2]:
    m := [v for v in [1, 2, 3] if v > r]
sum(m)
"#},
        "depend on `r`",
    )
}

/// The same, in a function nothing calls: inference drops the definition, and the report
/// still names the mutable variable whose read the keys depend on, not the binder that
/// named the read.
#[test]
fn a_write_whose_keys_read_a_variable_in_an_uncalled_function_names_the_variable() {
    check_compile_error(
        indoc! {r#"
def f(u):
    o: Feed(_)
    t := 0
    for r in [1, 2]:
        t += r
        o << [v for v in [1, 2, 3] if v > t]
    values = o
    values
1
"#},
        "depend on `t`, read between",
    )
}

/// The boxed version joins, as a sum over every subtype of the row's domain. The seed keeps
/// its `box`, and planning iterates the collection the standing `box` holds, which is the
/// identity at runtime.
#[test]
fn a_boxed_write_whose_keys_vary_with_the_loop_joins_as_a_sum() {
    check_scalar(
        indoc! {r#"
m := box([1, 2, 3])
for r in [1, 2]:
    m := box([v for v in [1, 2, 3] if v > r])
sum(m)
"#},
        Value::int(3),
    )
}

/// A value-position `match`'s scrutinee is the one read A-normalization leaves
/// in place, so `mut_read` is what names this one (`src/ccl/mut_read.rs`, "A
/// read A-normalization already named").
#[test]
fn read_in_a_value_position_match_scrutinee() {
    check_scalar(
        indoc! {r#"
m: Mut({`ping{Int} | `close}) := `ping(3)
n = (match m: case `ping(s): s case `close: 0)
n
"#},
        Value::int(3),
    )
}

#[test]
fn fun_arg_mut_ref_plus() {
    check_scalar(
        indoc! {r#"
def g(c: Mut(Int)):
    c += 100
    c + 0
x := 1
t = g(&x)
t
"#},
        Value::int(101),
    )
}

#[test]
fn checking_writes_only_assumes_annotation_refinement() {
    check_compile_error(
        indoc! {r#"
x : Mut({Int where _ <= 5}) := 0;
x := x ^+ 1
"#},
        "Type mismatch for write to mutable variable `x`: expected {Int where _ <= 5}, found Int",
    )
}

/// The write crosses `m`'s `let`, so the edge into `x` discharges `m ↦ 0 - 1`
/// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its
/// target"), and the solver decides `x ^+ (0 - 1) <= 5` from the annotation's `x <= 5`.
#[test]
fn a_write_discharges_a_let_it_crosses() {
    check_scalar(
        indoc! {r#"
x : Mut({Int where _ <= 5}) := 0;
m = 0 - 1
x := x ^+ m
x
"#},
        Value::int(-1),
    )
}

#[test]
fn split_write() {
    check_scalar(
        indoc! {r#"
cnt := 0
for i in [1,2,3]:
  c0 = cnt
  cnt := c0 + 1
cnt
"#},
        Value::int(3),
    )
}

// ---------------------------------------------------------------------------
// A loop's iteration domain
// ---------------------------------------------------------------------------
//
// A `mut` loop runs at its source's own keys, so a map or a `groupby` drives one as a list
// does, for a `groupby` loop with no `:=` loop inside or around it. Each case names the
// comprehension over the same collection, which compiles.

/// A `mut` loop over a **map**, whose keys are its positions. The store records the
/// positions it was driven at — `"a"` then `"b"` — and folds the accumulator over them,
/// so a domain that cannot be enumerated from its type is a loop like any other.
/// `sum([v for v in m])` over the same map answers 3 as well.
#[test]
fn a_mut_loop_over_a_map_carries_its_accumulator() {
    check_scalar(
        indoc! {r#"
            m = map([("a", 1), ("b", 2)])
            total := 0
            for v in m:
                total += v
            total
        "#},
        Value::int(3),
    );
}

/// A `mut` loop over a collection whose **rows are collections**, rectangular and jagged. Each
/// row is one position, so the loop runs once per row rather than once per element: a count
/// answers the number of rows, and `max(r)` reads each row at its own domain.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::rectangular(
    indoc! {r"
        total := 0
        for r in [[1], [2]]:
            total += 1
        total
    "},
    2
)]
#[case::jagged(
    indoc! {r"
        total := 0
        for r in [box([1]), box([2, 3])]:
            total += 1
        total
    "},
    2
)]
#[case::jagged_rows_read_at_their_own_domain(
    indoc! {r"
        total := 0
        for r in [box([1]), box([2, 3])]:
            total += max(r)
        total
    "},
    4
)]
fn a_mut_loop_over_nested_collections_runs_once_per_row(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A `mut` loop over a **`groupby`**, whose positions are the group keys. Each group's
/// domain reads its key, which the loop binds as its position.
/// `sum([sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)])` answers 150
/// as well.
#[test]
fn a_mut_loop_over_a_groupby_carries_its_accumulator() {
    check_scalar(
        indoc! {r#"
            sales = [(region="west", amount=100), (region="east", amount=50)]
            total := 0
            for g in groupby(sales, \r -> r.region):
                total += sum([s.amount for s in g])
            total
        "#},
        Value::int(150),
    );
}

/// A `:=` loop **inside** a `groupby` `:=` loop: the inner recurrence runs once per group.
#[test]
fn a_mut_loop_inside_a_groupby_loop() {
    check_scalar(
        indoc! {r#"
            n := 0
            for g in groupby([1, 2, 3, 4, 5], \e -> e // 2):
                for i in [1, 2]:
                    n += i
            n
        "#},
        Value::int(9),
    );
}

/// A `groupby` `:=` loop **inside** a `:=` loop: each group is looked up beneath the outer
/// loop's key.
#[test]
fn a_groupby_loop_inside_a_mut_loop() {
    check_scalar(
        indoc! {r#"
            n := 0
            for i in [1, 2]:
                for g in groupby([1, 2, 3, 4, 5], \e -> e // 2):
                    n += sum(g)
            n
        "#},
        Value::int(30),
    );
}

/// A second loop's accumulator seeded from the first loop's result, over a source long
/// enough that the seed takes many pulls to settle.
///
/// A seed is ordinary dataflow: it settles over as many pulls as the loop feeding it takes
/// positions, and the pull it settles on is the one that opens the store. Reading it at
/// subscribe would bound a program by how much its seed's input can deliver before the
/// runtime has started; the cases straddle eight positions to catch a read bounded there.
#[rstest]
#[case::seven(7, 28 + 100)]
#[case::eight(8, 36 + 100)]
#[case::twenty(20, 210 + 100)]
fn a_later_accumulator_seeds_from_a_long_loops_result(#[case] n: i64, #[case] expected: i64) {
    let items = (1..=n)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    check_scalar(
        &format!(
            indoc! {r#"
                a := 0
                for x in [{items}]:
                    a += x
                b := a
                for y in [100]:
                    b += y
                b
            "#},
            items = items,
        ),
        Value::int(expected),
    );
}

/// A loop that runs no position answers with its seed, however many pulls the seed takes
/// to settle: the body is done on the first pull, and the store still has to read the seed
/// it answers with.
#[rstest]
#[case::filtered_empty("[z for z in [1, 2] if z > 5]")]
#[case::contradictory_filters("[z for z in [1, 2] if z > 5 if z < 0]")]
fn a_loop_that_runs_no_position_answers_with_a_late_seed(#[case] source: &str) {
    check_scalar(
        &format!(
            indoc! {r#"
                a := 0
                for x in [1, 2, 3]:
                    a += x
                b := a
                for y in {source}:
                    b += y
                b
            "#},
            source = source,
        ),
        Value::int(6),
    );
}

/// Two accumulators in one loop whose seeds settle on different pulls.
///
/// `b` seeds from a loop that takes many pulls to reach its final; `c` seeds from a
/// literal, which is there on the first. A store holds one value per key before any
/// position, so it cannot open until every key has one — opening on the first seed to
/// arrive leaves the slow one with no value at all, and nothing asks again.
#[test]
fn a_store_waits_for_every_accumulators_seed() {
    check_scalar(
        indoc! {r#"
            a := 0
            for x in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]:
                a += x
            b := a
            c := 100
            for y in [1, 2]:
                b += y
                c += y
            b + c
        "#},
        Value::int(58 + 103),
    );
}

/// An inner loop whose only statement is a call that writes nothing is dropped, as a flat
/// one is, leaving the enclosing loop on its own. The call is of a parameter, which only each use
/// knows to be pure: a call the definition knows does nothing is refused (`docs/chl-spec.md`,
/// "4.9 Expression statement").
#[test]
fn an_inner_loop_calling_a_pure_function_is_dropped() {
    check_scalar(
        indoc! {r#"
            def each(g):
                t := 0
                for i in [1, 2]:
                    t += i
                    for k in [10, 20]:
                        g(k)
                t
            each(\k -> k + 1)
        "#},
        Value::int(3),
    );
}

/// An inner source that builds a list literal from the enclosing loop's binder is refused by
/// name, a list literal's elements being constants. Reading the enclosing binder is otherwise
/// what a dependent inner source does, as a nest over a collection of collections iterates
/// each row (`for x in xs` beneath `for xs in xss`).
#[test]
fn an_inner_list_literal_reading_the_enclosing_binder_is_refused() {
    expect_compile_error(
        indoc! {r#"
            s := 0
            for i in [1, 2]:
                for j in [i, i + 1]:
                    s += j
            s
        "#},
        "a list element must be a constant",
    );
}

/// A variable that leaves an `if` with either branch's value types as a `Case` of the values: a
/// refinement holds of a component of the merge where every incoming value carries it at that
/// component, a record keeps the fields every value has, and a variant takes every value's tags
/// (`joined_ty` in `src/ccl/mut_elim.rs`). `shared_binding` merges through `merge_as_tuple`,
/// because the inner loop's recurrence is a binding of the branch both `x` and `y` read: each
/// variable reads its slot of the merge at the slot's joined type, which drops the refinement
/// `x := i ^+ 1` carries.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::scalar(
    indoc! {r#"
        x := 0
        for i in [1, 2, 3]:
            x := i ^+ 1
            if i > 1:
                x := i ^+ 2
        x
    "#},
    5
)]
#[case::tuple(
    indoc! {r#"
        x := (0, 0)
        for i in [1, 2, 3]:
            x := (i ^+ 1, 0)
            if i > 1:
                x := (i ^+ 2, 0)
        x.0 + x.1
    "#},
    5
)]
#[case::record(
    indoc! {r#"
        x := (a=0, b=0)
        for i in [1, 2, 3]:
            x := (a=i ^+ 1, b=0)
            if i > 1:
                x := (a=i ^+ 2, b=0)
        x.a + x.b
    "#},
    5
)]
#[case::nested(
    indoc! {r#"
        x := ((0, 0), (b=0))
        for i in [1, 2, 3]:
            x := ((i ^+ 1, i ^+ 3), (b=i ^+ 1))
            if i > 1:
                x := ((i ^+ 2, i ^+ 3), (b=i ^+ 2))
        x.0.0 + x.0.1 + x.1.b
    "#},
    16
)]
#[case::record_width(
    indoc! {r#"
        x := (a=0)
        for i in [1, 2, 3]:
            if i > 5:
                x := (a=i, b=10)
        x.a
    "#},
    0
)]
#[case::variant_tag(
    indoc! {r#"
        x := `some(0)
        for i in [1, 2, 3]:
            if i > 1:
                x := `none
        match x:
            case `some(v):
                v
            case `none:
                42
    "#},
    42
)]
#[case::shared_binding(
    indoc! {r#"
        x := 0
        y := 0
        for i in [1, 2, 3]:
            x := i ^+ 1
            if i > 1:
                for j in [10, 20]:
                    x += j
                    y += j
        x + y
    "#},
    94
)]
fn a_variable_leaving_an_if_types_as_the_join_of_its_values(
    #[case] code: &str,
    #[case] value: i64,
) {
    check_scalar(code, Value::int(value));
}

/// A `Mut(V)` parameter's writes reach the caller wherever the call stands and whatever the
/// function's body holds. A call stands bound whole, with an annotated `=> T` result, which is read
/// through the same binder as an unannotated one, or a unit one; as a statement in a loop body,
/// which discards the value the body ends in; or inside an expression, a declaration's or a
/// write's value, a condition or a loop's source. A body may call another writer, declare a
/// mutable variable of its own, write in an `if` or write in a loop.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_annotated_result(
    indoc! {"
        def add(c: Mut(Int), n: Int) => Int:
            c += n
            n
        t := 0
        x = add(&t, 4)
        t + x
    "},
    8
)]
#[case::a_unit_result(
    indoc! {"
        def add(c: Mut(Int), n: Int) => {}:
            c += n
        t := 0
        add(&t, 4)
        t
    "},
    4
)]
#[case::a_statement_in_a_loop(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        for x in [1, 2, 3]:
            add(&t, x)
        t
    "},
    6
)]
#[case::an_annotated_statement_in_a_loop(
    indoc! {"
        def add(c: Mut(Int), n: Int) => Int:
            c += n
            n
        t := 0
        for x in [1, 2, 3]:
            add(&t, x)
        t
    "},
    6
)]
#[case::a_computed_result_in_a_loop(
    indoc! {"
        def add(c: Mut(Int), n: Int) => Int:
            c += n
            n * 2
        t := 0
        for x in [1, 2, 3]:
            add(&t, x)
        t
    "},
    6
)]
#[case::a_statement_in_a_nested_loop(
    indoc! {"
        def add(c: Mut(Int), n: Int) => Int:
            c += n
            n
        t := 0
        for x in [1, 2]:
            for y in [10, 20]:
                add(&t, y)
        t
    "},
    60
)]
#[case::call_in_an_expression(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        x = add(&t, 4) + 1
        t + x
    "},
    9
)]
#[case::nested_writers(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        def add2(c: Mut(Int), n: Int):
            a = add(&c, n)
            b = add(&c, n)
            a + b
        t := 0
        x = add2(&t, 4)
        t + x
    "},
    16
)]
#[case::a_local_mutable(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            k := n
            k += 1
            c += k
            k
        t := 0
        x = add(&t, 4)
        t + x
    "},
    10
)]
#[case::a_writing_if(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            if n > 2:
                c += n
            else:
                c += 0
            n
        t := 0
        x = add(&t, 4)
        y = add(&t, 1)
        t + x + y
    "},
    9
)]
#[case::a_loop_in_the_body(
    indoc! {"
        def add(c: Mut(Int), xs):
            for x in xs:
                c += x
            0
        t := 0
        x = add(&t, [1, 2, 3])
        t + x
    "},
    6
)]
#[case::a_declaration_value(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        k := add(&t, 4)
        k += 1
        t + k
    "},
    9
)]
#[case::a_write_value(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        s := 0
        s := add(&t, 4)
        t + s
    "},
    8
)]
#[case::a_condition(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        y := 0
        if add(&t, 4) > 2:
            y := 1
        else:
            y := 2
        t + y
    "},
    5
)]
#[case::a_loop_source(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        s := 0
        for x in [add(&t, 4), 1]:
            s += x
        t + s
    "},
    9
)]
#[case::both_operands(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 0
        s := 0
        x = add(&t, 4) + add(&s, 1)
        t + s + x
    "},
    10
)]
#[case::a_result_of_writes(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        def both(c: Mut(Int)):
            a = add(&c, 1)
            a + add(&c, 2)
        t := 0
        x = both(&t)
        t + x
    "},
    6
)]
#[case::a_read_before_the_write(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            c += n
            n
        t := 1
        x = add(&t, t + 4)
        t + x
    "},
    11
)]
#[case::an_expression_in_a_loop_body(
    indoc! {"
        def add(c: Mut(Int), n: Int):
            k := n
            k += 1
            c += k
            k
        t := 0
        s := 0
        for x in [1, 2]:
            y = add(&t, x) + 1
            s += y
        t + s
    "},
    12
)]
fn a_mut_parameter_writes_whatever_the_result(#[case] code: &str, #[case] value: i64) {
    check_scalar(code, Value::int(value));
}

/// A compound write reads the entry it replaces, so a partial map needs its key present, as a
/// path continuing past the index does; a loop over such a map used to panic the compiler.
#[rstest]
#[case::in_a_loop(
    "counts: Mut(Map(String, Int)) := empty_map()\nfor w in [\"a\", \"b\"]:\n    counts[w]! += 1\nlen(counts)"
)]
#[case::at_top_level("m: Mut(Map(Int, Int)) := empty_map()\nm[0]! += 7\nlen(m)")]
fn a_compound_write_to_a_partial_map_entry_needs_its_key_present(#[case] program: &str) {
    expect_compile_error(program, "needs a proof that the key is present in this map");
}

/// `await_final` names a root cell, so a parameter lent a projected place of one is refused.
#[test]
fn await_final_of_a_projected_loan_reads_the_final_root() {
    expect_compile_error(
        indoc! {r#"
            def fin(x: Mut(Int)) => Int:
                await_final(x)
            r: Cell({a: Int, b: Int}) := (a=2, b=5)
            with begin():
                r.a := 7
            fin(&r.a)
        "#},
        "is not declared as a root cell",
    );
}

/// A feed is lent whole, and two loans of one place whose indices are not shown to differ say
/// so, rather than that the place is merely reached twice.
#[rstest]
#[case::projected_feed_loan(
    "def f(x: Feed(Int)):\n    x << 1\no: Feed({a: Int})\nf(&o.a)\n1",
    "a feed is lent whole"
)]
fn a_refused_loan_names_what_to_change(#[case] program: &str, #[case] needle: &str) {
    expect_compile_error(program, needle);
}

/// The functions that write or feed, which the cases of
/// `a_write_or_feed_in_a_condition_happens_only_where_the_condition_is_evaluated` call.
const CONDITION_CALLEES: &str = indoc! {"
    def bump(c: Mut(Int)) => Int:
        c += 1
        c

    def pop(c: Mut(Int)):
        c += 1
        `some(c) if c > 3 else `none

    def note(out: Feed(Int), v: Int) => Bool:
        out << v
        v > 1

"};

// A call writing through `&x` or feeding `&out` in a condition takes effect exactly where the
// condition is evaluated: a guard after the first only where every earlier guard failed, and the
// right operand of `and` or `or` only where the left operand leaves the result open. A case whose
// condition is evaluated on only some paths runs a path that evaluates it and one that does not.
#[rstest]
#[case::guard_of_an_if_a_block_ends_in(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            if bump(&x) > 3:
                x
            else:
                x * 10

        f(3) + f(1) * 100"},
    2004
)]
#[case::guard_of_a_conditional_a_block_ends_in(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            1 if bump(&x) > 3 else 0

        f(3) * 10 + f(1)"},
    10
)]
#[case::elif_guard_of_a_statement(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            t := 0
            if n > 100:
                t := 1
            elif bump(&x) > 3:
                t := 2
            x * 10 + t

        f(3) + f(1) * 100 + f(200) * 10000"},
    20012042
)]
#[case::elif_guard_of_a_value(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            if n > 100:
                0
            elif bump(&x) > 3:
                x
            else:
                x * 10

        f(3) + f(1) * 100 + f(200) * 10000"},
    2004
)]
#[case::two_writing_guards(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            if bump(&x) > 5:
                x * 100
            elif bump(&x) > 4:
                x
            else:
                x * 10

        f(3) + f(1) * 100 + f(5) * 10000"},
    6003005
)]
#[case::and_right_operand(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            y = n > 2 and bump(&x) > 3
            x * 10 + (1 if y else 0)

        f(3) + f(1) * 100"},
    1041
)]
#[case::or_right_operand(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            y = n > 2 or bump(&x) > 1
            x * 10 + (1 if y else 0)

        f(3) + f(1) * 100"},
    2131
)]
#[case::and_in_a_guard(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            if n > 2 and bump(&x) > 3:
                x
            else:
                x * 10

        f(3) + f(1) * 100"},
    1004
)]
#[case::and_in_an_elif_guard(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            if n > 100:
                0
            elif n > 2 and bump(&x) > 3:
                x
            else:
                x * 10

        f(3) + f(1) * 100"},
    1004
)]
#[case::elif_guard_in_a_loop(
    indoc! {"
        x := 0
        t := 0
        for i in [1, 2, 3]:
            if i == 2:
                t += 10
            elif bump(&x) > 1:
                t += i
        x * 100 + t"},
    213
)]
#[case::elif_guard_of_a_value_in_a_loop(
    indoc! {"
        x := 0
        t := 0
        for i in [1, 2, 3]:
            y = if i == 2:
                    0
                elif bump(&x) > 1:
                    i
                else:
                    100
            t += y
        x * 1000 + t"},
    2103
)]
#[case::or_in_a_loop(
    indoc! {"
        x := 0
        t := 0
        for i in [1, 2, 3]:
            if i == 2 or bump(&x) > 1:
                t += i
        x * 100 + t"},
    205
)]
#[case::elif_guard_and_its_branch_write(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            t := 0
            if n > 100:
                t := 1
            elif bump(&x) > 3:
                t := bump(&x)
            x * 10 + t

        f(3) + f(1) * 100 + f(200) * 10000"},
    20012055
)]
#[case::and_in_a_loop(
    indoc! {"
        x := 0
        t := 0
        for i in [1, 2, 3]:
            if i != 2 and bump(&x) > 1:
                t += i
        x * 100 + t"},
    203
)]
#[case::guard_of_an_if_a_branch_ends_in(
    indoc! {"
        def f(n: Int, c: Bool) => Int:
            x := n
            y = (1 if bump(&x) > 3 else 0) if c else bump(&x)
            x * 10 + y

        f(3, True) + f(3, False) * 100"},
    4441
)]
#[case::guard_of_an_if_a_branch_ends_in_holding_a_sum(
    indoc! {"
        def f(n: Int, c: Bool) => Int:
            x := n
            o = (`some(1) if bump(&x) > 3 else `none) if c else `some(bump(&x))
            match o:
                case `some(v):
                    x * 10 + v
                case `none:
                    x * 10

        f(3, True) + f(1, True) * 100 + f(3, False) * 10000"},
    442041
)]
#[case::guard_of_an_if_a_branch_ends_in_holding_a_sum_read_twice(
    indoc! {"
        def f(n: Int, c: Bool) => Int:
            x := n
            o = (`some(1) if bump(&x) > 3 else `none) if c else `some(bump(&x))
            a = match o:
                case `some(v):
                    v
                case `none:
                    0
            b = match o:
                case `some(v):
                    v * 10
                case `none:
                    0
            x * 100 + a + b

        f(3, True) + f(3, False) * 1000"},
    444411
)]
#[case::guard_of_an_if_a_branch_ends_in_holding_a_sum_never_read(
    indoc! {"
        def f(n: Int, c: Bool) => Int:
            x := n
            o = (`some(1) if bump(&x) > 3 else `none) if c else `some(bump(&x))
            x

        f(3, True) + f(3, False) * 10"},
    44
)]
#[case::scrutinee_of_a_match_a_block_ends_in(
    indoc! {"
        def f(n: Int) => Int:
            x := n
            match pop(&x):
                case `some(v):
                    v + x
                case `none:
                    x

        f(3) + f(1) * 100"},
    208
)]
#[case::feed_in_an_elif_guard(
    indoc! {"
        def g(out: Feed(Int), n: Int) => Int:
            t := 0
            if n > 100:
                t := 1
            elif note(&out, n):
                t := 2
            t

        out: Feed(Int)
        a = g(&out, 3)
        b = g(&out, 200)
        sum(out) * 100 + a * 10 + b"},
    321
)]
#[case::feed_in_an_elif_guard_of_a_value(
    indoc! {"
        def g(out: Feed(Int), n: Int) => Int:
            if n > 100:
                0
            elif note(&out, n):
                1
            else:
                2

        out: Feed(Int)
        a = g(&out, 1)
        b = g(&out, 3)
        c = g(&out, 200)
        sum(out) * 1000 + a * 100 + b * 10 + c"},
    4210
)]
#[case::feed_in_an_and_right_operand(
    indoc! {"
        out: Feed(Int)
        b = 1 == 2 and note(&out, 3)
        c = 1 == 1 and note(&out, 5)
        sum(out) * 100 + (1 if b else 0) + (10 if c else 0)"},
    510
)]
#[case::feed_in_an_or_right_operand(
    indoc! {"
        out: Feed(Int)
        b = 1 == 1 or note(&out, 3)
        c = 1 == 2 or note(&out, 5)
        sum(out) * 100 + (1 if b else 0) + (10 if c else 0)"},
    511
)]
#[case::feed_in_a_guard(
    indoc! {"
        out: Feed(Int)
        t := 0
        if note(&out, 3):
            t += 3
        sum(out) * 100 + t"},
    303
)]
#[case::feed_in_a_scrutinee(
    indoc! {"
        def pick(out: Feed(Int), v: Int):
            out << v
            `some(v) if v > 1 else `none

        out: Feed(Int)
        r = match pick(&out, 3):
            case `some(v):
                v
            case `none:
                0
        sum(out) * 100 + r"},
    303
)]
#[case::feed_in_an_elif_guard_in_a_loop(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            if i == 2:
                t += 10
            elif note(&out, i):
                t += i
        sum(out) * 100 + t"},
    413
)]
#[case::feed_in_an_elif_guard_of_a_value_in_a_loop(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            y = if i == 2:
                    0
                elif note(&out, i):
                    i
                else:
                    100
            t += y
        sum(out) * 1000 + t"},
    4103
)]
#[case::feed_in_an_and_in_a_loop(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            if i != 2 and note(&out, i):
                t += i
        sum(out) * 100 + t"},
    403
)]
#[case::feed_in_an_or_right_operand_in_a_loop(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            b = i == 2 or note(&out, i)
            if b:
                t += i
        sum(out) * 100 + t"},
    405
)]
fn a_write_or_feed_in_a_condition_happens_only_where_the_condition_is_evaluated(
    #[case] code: &str,
    #[case] value: i64,
) {
    check_scalar(&format!("{CONDITION_CALLEES}{code}"), Value::int(value));
}

// A call that feeds and returns a value, inlined into an operand inside a loop body, feeds on the
// body's spine: inlining keeps the call bound ahead of the operand.
#[rstest]
#[case::operand_of_a_write(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            t += 1 + tens(&out, i)
        sum(out) * 1000 + t"},
    6063
)]
#[case::operand_of_a_binding(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            y = 1 + tens(&out, i)
            t += y
        sum(out) * 1000 + t"},
    6063
)]
#[case::both_operands(
    indoc! {"
        out: Feed(Int)
        t := 0
        for i in [1, 2, 3]:
            t += tens(&out, i) + tens(&out, 100)
        sum(out) * 10000 + t"},
    3063060
)]
fn a_feeding_call_in_an_operand_in_a_loop_feeds_on_each_iteration(
    #[case] code: &str,
    #[case] value: i64,
) {
    let tens = indoc! {"
        def tens(out: Feed(Int), v: Int) => Int:
            out << v
            v * 10

    "};
    check_scalar(&format!("{tens}{code}"), Value::int(value));
}
