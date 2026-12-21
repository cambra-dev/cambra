//! Materialized views (`@Materialize`, `docs/chl-spec.md`, "8.11 Views"): a view's value is
//! kept in hidden cells that every write of a cell it reads maintains in the writing
//! transaction (`src/ccl/design/mutability.md`, "Maintaining an in-transaction view").
//!
//! Each program feeds `out` the view's value after the writes of every transaction. The
//! differential cases run the program twice, once with the view materialized and once with the
//! `@Materialize` line removed, so the view is the plain function the definition states, and
//! check that both feed the same values, which are also the values computed by hand.

use std::time::Duration;

use cambra::ccl::context::{Phase, compile_to};
use cambra::ccl::load::LoadedProgram;
use cambra::ccl::symbolic::symbolic;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;
use super::transactions::{
    planned_entry_accesses, planned_map_entries, planned_observations, planned_point_reads,
};

/// `code` feeds `out` the values `expected`, materialized and recomputed alike.
fn check_view(code: &str, expected: &str) {
    assert!(code.contains("@Materialize\n"), "a view program");
    check_sink(code, expected);
    check_sink(&code.replace("@Materialize\n", ""), expected);
}

/// The `reserved` workload: the units ordered, over a map of orders. Each transaction inserts or
/// overwrites one order, as a literal entry write or through a helper that borrows the map, and
/// the third replaces the first order.
#[rstest]
#[timeout(Duration::from_secs(60))]
#[case::comprehension("sum([o.qty for o in values(orders)])")]
#[case::nested("sum([q for q in [o.qty for o in values(orders)]])")]
fn reserved_follows_inserts_and_overwrites(#[case] definition: &str) {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def reserved() => Int requires Transaction:
            DEFINITION

        def place(m: Mut(Map(String, {sku: String, qty: Int, price: Int})), k: String, q: Int):
            m[k] := (sku=k, qty=q, price=2)
            ()

        steps := 0
        for r in [(k="a", q=2), (k="b", q=3), (k="a", q=5), (k="c", q=1)]:
            steps += 1
            with begin():
                if r.q > 2:
                    place(&orders, r.k, r.q)
                else:
                    orders[r.k] := (sku=r.k, qty=r.q, price=1)
                out << reserved()
    "#}
    .replace("DEFINITION", definition);
    check_view(&code, "[2, 5, 8, 9]");
}

/// `revenue` sums a product over the orders a guard keeps, and an order that falls out of the
/// guard when overwritten takes its old contribution away.
#[test]
fn revenue_follows_a_guard() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def revenue() => Int requires Transaction:
            sum([o.qty * o.price for o in values(orders) if o.qty > 0])

        steps := 0
        for r in [(k="a", q=2, p=3), (k="b", q=4, p=5), (k="a", q=0, p=7), (k="a", q=1, p=7)]:
            steps += 1
            with begin():
                orders[r.k] := (sku=r.k, qty=r.q, price=r.p)
                out << revenue()
    "#};
    check_view(code, "[6, 26, 20, 27]");
}

/// A view whose residual combines several sums: a local comprehension summed, a count of keys,
/// a nested comprehension over a second cell, a constant, and another materialized view.
#[test]
fn a_residual_combines_sums_over_two_cells_and_another_view() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
        stock: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        limit = 0

        @Materialize
        def reserved() => Int requires Transaction:
            sum([o.qty for o in values(orders)])

        @Materialize
        def summary() => {r: Int, n: Int, s: Int} requires Transaction:
            xs = [o.qty * o.price for o in values(orders) if o.qty > limit]
            (
                r=sum(xs) * 2,
                n=sum([1 for k in keys(orders)]),
                s=sum([q + 1 for q in [s for s in values(stock)] if q > 1]) + reserved(),
            )

        def restock(k: String, n: Int):
            stock[k] := n
            ()

        steps := 0
        for r in [(k="a", q=2), (k="b", q=3), (k="a", q=5), (k="c", q=0)]:
            steps += 1
            with begin():
                orders[r.k] := (sku=r.k, qty=r.q, price=2)
                restock(r.k, r.q)
                out << summary()
    "#};
    check_view(
        code,
        "[(n: 1, r: 8, s: 5), (n: 2, r: 20, s: 12), (n: 2, r: 32, s: 18), \
         (n: 3, r: 32, s: 18)]",
    );
}

/// A guarded nested comprehension and a second function read the two writes together.
#[test]
fn a_def_summing_a_guarded_nested_comprehension_beside_another_def() {
    check_sink(
        indoc! {r#"
        orders: Cell(Map(String, Int)) := empty_map()
        stock: Cell(Map(String, Int)) := empty_map()
        out = test_sink()
        def reserved() => Int requires Transaction:
            sum([o for o in values(orders)])
        def summary() => Int requires Transaction:
            sum([q for q in [s for s in values(stock)] if q > 1]) + reserved()
        for r in [(k="a", q=2)]:
            with begin():
                orders[r.k] := r.q
                stock[r.k] := r.q
                out << summary()
    "#},
        "[4]",
    );
}

// PIN: a transaction that writes a map cell as a whole from another cell's value and then reads
// it. The read after the write keeps the written value's `Mut` type where the call expects the
// value.
#[test]
#[should_panic(expected = "post-transact produced an invalid tree")]
fn pin_a_whole_write_from_another_cell_read_back() {
    check_sink(
        indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        backup: Cell(Map(String, Int)) := box(map([("x", 30)]))
        out = test_sink()
        with begin():
            stock := backup
            out << sum([q for q in values(stock)])
    "#},
        "[30]",
    );
}

/// A view chaining many operators: local bindings, filters, maps to records, a projection, a
/// local function applied per element, and sums combined with other sums. Each operator's rule
/// composes with the next by the derivative's recursion; no rule names the chain.
#[test]
fn a_long_chain_of_operators() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
        out = test_sink()
        cap = 100

        @Materialize
        def score() => Int requires Transaction:
            live = [o for o in values(orders) if o.qty > 0]
            priced = [(q=o.qty, p=o.price) for o in live]
            weighted = [x.q * x.p for x in priced if x.p < cap]
            bump = \w -> w + 1
            kept = [bump(w) for w in weighted if w > 2]
            sum(kept) * 2 + sum([1 for k in keys(orders)]) - sum([o.qty for o in live])

        steps := 0
        for r in [(k="a", q=2, p=3), (k="b", q=1, p=2), (k="a", q=0, p=3), (k="c", q=4, p=500), (k="b", q=5, p=2)]:
            steps += 1
            with begin():
                orders[r.k] := (sku=r.k, qty=r.q, price=r.p)
                out << score()
    "#};
    // Without `@Materialize`, planning refuses the program: it cannot materialize the filter
    // `w > 2` over the inner collection. The values are worked by hand.
    check_sink(code, "[13, 13, 1, -2, 16]");
}

/// Two views over one cell are each maintained by every write of it.
#[test]
fn two_views_over_one_cell() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        out = test_sink()

        @Materialize
        def units() => Int requires Transaction:
            sum(values(stock))

        @Materialize
        def large() => Int requires Transaction:
            sum([1 for q in values(stock) if q >= 10])

        steps := 0
        for r in [(k="a", q=10), (k="b", q=3), (k="a", q=4)]:
            steps += 1
            with begin():
                stock[r.k] := r.q
                out << (units(), large())
    "#};
    check_view(code, "[(_0: 10, _1: 1), (_0: 13, _1: 1), (_0: 7, _1: 0)]");
}

/// A transaction that writes a cell several times maintains the view at each write, and reads
/// it after them.
#[test]
fn several_writes_in_one_transaction() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("a", 1)]))
        out = test_sink()

        @Materialize
        def units() => Int requires Transaction:
            sum([q for q in values(stock)])

        steps := 0
        for r in [1, 2]:
            steps += 1
            with begin():
                before = units()
                stock["a"] := r * 10
                stock["b"] := r
                stock["a"] := r * 100
                out << (before, units())
    "#};
    check_view(code, "[(_0: 1, _1: 101), (_0: 101, _1: 202)]");
}

/// A removal `c.remove(k)` is the entry change `⟨old ↦ ⊥⟩`: the removed entry's element leaves
/// each view, and a removal of an absent key changes nothing.
#[test]
fn removals_leave_the_view() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def reserved() => Int requires Transaction:
            sum([o.qty for o in values(orders) if o.qty > 1])

        @Materialize
        def count() => Int requires Transaction:
            sum([1 for k in keys(orders)])

        steps := 0
        for step in [0, 1]:
            steps += 1
            with begin():
                if step == 0:
                    orders["a"] := (sku="x", qty=2)
                    orders["b"] := (sku="x", qty=3)
                    orders["c"] := (sku="y", qty=1)
                if step == 1:
                    orders.remove("a")
                    orders.remove("zz")
                    out << (reserved(), count())
                    orders.remove("c")
                    orders["a"] := (sku="y", qty=7)
                out << (reserved(), count())
    "#};
    check_view(
        code,
        "[`out<<(1): (_0: 3, _1: 2), `out<<#1(0): (_0: 5, _1: 3), `out<<#1(1): (_0: 10, _1: 2)]",
    );
}

/// A binding whose definition writes a source cell through a helper stays ahead of a later read
/// of the view: inlining does not move the write to the binding's use.
#[test]
fn a_write_bound_to_a_name_precedes_a_later_read() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        out = test_sink()

        @Materialize
        def units() => Int requires Transaction:
            sum([q for q in values(stock)])

        def put(m: Mut(Map(String, Int)), k: String, q: Int) => Int:
            m[k] := q
            q

        steps := 0
        for r in [(k="a", q=2), (k="b", q=3)]:
            steps += 1
            with begin():
                written = put(&stock, r.k, r.q)
                after = units()
                out << (after, written)
    "#};
    check_view(code, "[(_0: 2, _1: 2), (_0: 5, _1: 3)]");
}

/// A view starts from its definition over the cell's initial value, and a write of the whole
/// cell computes it again from the map written.
#[test]
fn a_whole_write_recomputes_the_view() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        out = test_sink()

        @Materialize
        def total() => Int requires Transaction:
            sum([q for q in values(stock)])

        steps := 0
        for r in [1, 2, 3]:
            steps += 1
            with begin():
                if r == 2:
                    stock := empty_map()
                else:
                    stock["btc"] := r * 100
                out << total()
    "#};
    check_view(code, "[101, 0, 300]");
}

/// A whole write of another cell's value recomputes the view from that value. Without
/// `@Materialize` the program fails to compile (`pin_a_whole_write_from_another_cell_read_back`),
/// so the values are checked against these alone.
#[test]
fn a_whole_write_from_another_cell() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("btc", 1)]))
        backup: Cell(Map(String, Int)) := box(map([("x", 30)]))
        out = test_sink()

        @Materialize
        def total() => Int requires Transaction:
            sum([q for q in values(stock)])

        steps := 0
        for r in [1, 2, 3]:
            steps += 1
            with begin():
                if r == 2:
                    stock := backup
                else:
                    stock["btc"] := r * 100
                out << total()
    "#};
    check_sink(code, "[100, 30, 330]");
}

/// The materialized view and the maintenance a programmer writes by hand feed the same values.
#[test]
fn equals_hand_written_maintenance() {
    let view = indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        out = test_sink()

        @Materialize
        def total() => Int requires Transaction:
            sum([q for q in values(stock) if q > 1])

        steps := 0
        for r in [(k="a", q=5), (k="b", q=1), (k="a", q=2)]:
            steps += 1
            with begin():
                stock[r.k] := r.q
                out << total()
    "#};
    let by_hand = indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        total: Cell(Int) := 0
        out = test_sink()

        def contribution(q: Int) => Int:
            q if q > 1 else 0

        def old(o: Option(Int)) => Int:
            match o:
                case Option::some(q): contribution(q)
                case Option::none: 0

        steps := 0
        for r in [(k="a", q=5), (k="b", q=1), (k="a", q=2)]:
            steps += 1
            with begin():
                total := total + contribution(r.q) - old(stock[r.k])
                stock[r.k] := r.q
                out << total
    "#};
    check_view(view, "[5, 5, 2]");
    check_sink(by_hand, "[5, 5, 2]");
}

/// What the rewrite makes of `reserved` once inlining has run: the hidden cell starts from the
/// definition over the initial value, the entry write is preceded by the maintenance, which
/// reads the replaced entry by its key, and the view's call reads the hidden cell. The seed's
/// guard `o.qty > 0` rides the domain type of `__iter_record`, which the rendering leaves out.
#[test]
fn the_rewritten_program() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()

        @Materialize
        def reserved() => Int requires Transaction:
            sum([o.qty for o in values(orders) if o.qty > 0])

        x = with begin():
            orders["a"] := (sku="a", qty=2, price=3)
            reserved()
        x
    "#};
    let inlined = compile_to(&LoadedProgram::test(code), Phase::Inline).expect("compiles");
    assert_eq!(
        symbolic(&inlined),
        indoc! {r#"
        orders : Cell(Σ (σ : LosslessSubtypesOf(String)). (σ ⤇ {price: Int, qty: Int, sku: String})) := empty_map
        in reserved'0 : Cell(Int) := let __anf : Σ (σ : LosslessSubtypesOf(String)). (σ ⤇ {price: Int, qty: Int, sku: String}) = empty_map
        in let __output : Int = Sum(cast(λ __iter_record : σ₁(__anf) → __iter_record ▷ (__anf ▷ unbox) ▷ (λ o : {price: Int, qty: Int, sku: String} → o.qty)))
        in __output
        in let x : Int = begin { let __view_key : String@"a" = "a"
        in let __view_written : {price: Int@3, qty: Int@2, sku: String@"a"} = (sku: "a", qty: 2, price: 3)
        in match (orders, __view_key) ▷ lookup? { Option::some(__view_removed) → let __view_d : Bool = __view_removed.qty > 0
        in let __view_d : Int = 0 - ({ __view_d → __view_removed.qty; true → 0 })
        in reserved'0 := reserved'0 + __view_d; unit; Option::none(__match_payload) → unit }; let __view_d : Bool = __view_written.qty > 0
        in let __view_d : Int = { __view_d → __view_written.qty; true → 0 }
        in reserved'0 := reserved'0 + __view_d; unit; orders[__view_key] := __view_written; reserved'0 }
        in x"#}
    );
}

/// A transaction that writes an entry of the source map reads and writes that entry alone: the
/// maintenance looks the replaced entry up by its key rather than reading the map.
#[test]
fn a_maintaining_transaction_accesses_one_entry() {
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 10)]))

        @Materialize
        def units() => Int requires Transaction:
            sum([q for q in values(stock)])

        with begin():
            stock[1] := 11
            _ = units()
        await_final(stock)
    "#};
    let plans = planned_entry_accesses(code);
    assert_eq!(plans.len(), 1);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "reads", "stock"),
        Some(1)
    );
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "stock"),
        Some(1)
    );
}

/// What `@Materialize` refuses: a declaration that is not a view, a deferred view, and a
/// definition outside the supported subset. Each message names the construct.
#[rstest]
#[case::parameter(
    indoc! {"
        def v(k: String) => Int requires Transaction:
            sum(values(stock))
    "},
    "takes a parameter"
)]
#[case::no_result_type(
    indoc! {"
        def v() requires Transaction:
            sum(values(stock))
    "},
    "writes no result type"
)]
#[case::no_transaction(indoc! {"
        def v() => Int:
            sum(values(stock))
    "}, "does not require `Transaction`")]
#[case::max(
    indoc! {"
        def v() => Int requires Transaction:
            max([q for q in values(stock)])
    "},
    "computes `max` over one group, which a removal of the extreme value reads whole, again from \
     every entry of `stock` at each write"
)]
#[case::join(
    indoc! {"
        def v() => Int requires Transaction:
            sum([p * q for p in values(stock) for q in values(stock)])
    "},
    "whose element or guard reads `stock`"
)]
#[case::cell_in_element(
    indoc! {"
        def v() => Int requires Transaction:
            sum([q + sum(values(stock)) for q in values(stock)])
    "},
    "whose element or guard reads `stock`"
)]
#[case::distinct_count_of_a_filtered_group(
    indoc! {"
        def v() => Map(Int, Int) requires Transaction:
            box([sum([1 for c in set([q for q in g if q > 1])]) for g in groupby(values(stock), \\q -> q * 2)])
    "},
    "computes a comprehension over keys that reads `stock` other than in the groups of its own \
     entries"
)]
#[case::no_sum(indoc! {"
        def v() => Int requires Transaction:
            3
    "}, "reads no cell, so there is nothing to maintain")]
fn refuses(#[case] def: &str, #[case] message: &str) {
    let code = formatdoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()

        @Materialize
        {def}
        with begin():
            stock["a"] := 1
            _ = v()
    "#};
    check_compile_error(&code, message);
}

#[rstest]
#[case::realm("@Materialize(realm=R)", "a deferred view requires `delay=`")]
#[case::delay(
    "@Materialize(delay=-5)",
    "a deferred delay must be a known nonnegative duration"
)]
#[case::dynamic_delay(
    "@Materialize(delay=stock[1]!)",
    "a deferred delay must be a known nonnegative duration"
)]
#[case::overflow(
    "@Materialize(delay=18446744073709551616)",
    "a deferred delay must be a known nonnegative duration"
)]
#[case::unknown("@Materialize(every=5)", "takes `realm=` and `delay=`, not `every=`")]
fn refuses_arguments(#[case] decorator: &str, #[case] message: &str) {
    let code = formatdoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()

        {decorator}
        def v() => Int requires Transaction:
            sum(values(stock))
        await_final(stock)
    "#};
    check_compile_error(&code, message);
}

/// A view is declared at a module's top level.
#[test]
fn refuses_a_view_in_a_block() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        def f() => Int:
            @Materialize
            def v() => Int requires Transaction:
                sum(values(stock))
            1
        f()
    "#};
    check_compile_error(code, "declared at a module's top level");
}

/// The writes a view's maintenance cannot precede yet: a write of part of an entry, and a write
/// above the name the view's sums read last, where the hidden cells are not yet declared.
#[rstest]
#[case::part_of_an_entry(
    indoc! {r#"
        orders: Cell(Map(String, {qty: Int})) := box(map([("a", (qty=1))]))
        limit = 0
        @Materialize
        def v() => Int requires Transaction:
            sum([o.qty for o in values(orders) if o.qty > limit])
        with begin():
            match orders["a"]:
                case Option::some(o):
                    orders["a"]!.qty := 3
                case Option::none:
                    orders["a"] := (qty=3)
            _ = v()
        await_final(orders)
    "#},
    "replaces part of an entry"
)]
#[case::above_the_view(
    indoc! {r#"
        stock: Cell(Map(String, Int)) := empty_map()
        with begin():
            stock["a"] := 1
        limit = 0
        @Materialize
        def v() => Int requires Transaction:
            sum([q for q in values(stock) if q > limit])
        with begin():
            stock["b"] := v()
    "#},
    "comes before the view's cells are declared"
)]
fn refuses_a_write(#[case] code: &str, #[case] message: &str) {
    check_compile_error(code, message);
}

// ---------------------------------------------------------------------------
// Acceptance programs of `src/ccl/design/incremental.md`
// ---------------------------------------------------------------------------
//
// Each program defines a view as a plain function and feeds `out` its value after every
// transaction. The values pin what materializing it must reproduce, and each view is a
// differential case (`acceptance_views_are_maintained`).

/// The sources and helpers of the acceptance programs: orders of SKUs, products with prices, and
/// carts of item lines. A missing product prices at 0.
const ACCEPTANCE_SOURCES: &str = indoc! {r#"
    orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
    products: Cell(Map(String, {price: Int})) := empty_map()
    out = test_sink()

    def price_of(sku: String) => Int requires Transaction:
        match products[sku]:
            case Option::some(p):
                p.price
            case Option::none:
                0
"#};

/// Inserts, an update that moves an order to another SKU and lowers its price, removals of a
/// present and an absent key, several writes in one transaction, and writes to both sources.
const ACCEPTANCE_SCRIPT: &str = indoc! {r#"
    steps := 0
    for step in [0, 1, 2]:
        steps += 1
        with begin():
            if step == 0:
                products["p"] := (price=3)
                orders["o1"] := (sku="p", qty=2, price=5)
                orders["o2"] := (sku="p", qty=1, price=7)
                orders["o3"] := (sku="q", qty=4, price=2)
            if step == 1:
                products["p"] := (price=4)
                orders["o2"] := (sku="q", qty=1, price=1)
            if step == 2:
                orders.remove("o3")
                orders.remove("absent")
                products["q"] := (price=10)
            out << view()
"#};

/// The plain value of each acceptance view after every transaction of [`ACCEPTANCE_SCRIPT`].
#[rstest]
#[case::filtered_sum(
    "sum([o.qty for o in values(orders) if o.qty > 1])",
    "Int",
    "[6, 6, 2]"
)]
#[case::per_key_sum(
    "box([sum([o.qty for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "Map(String, Int)",
    "[[\"p\": 3, \"q\": 4], [\"p\": 2, \"q\": 5], [\"p\": 2, \"q\": 1]]"
)]
#[case::join_with_a_lookup(
    "sum([o.qty * price_of(o.sku) for o in values(orders)])",
    "Int",
    "[9, 8, 18]"
)]
#[case::per_group_max(
    "box([max([o.price for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "Map(String, Int)",
    "[[\"p\": 7, \"q\": 2], [\"p\": 5, \"q\": 2], [\"p\": 5, \"q\": 1]]"
)]
fn acceptance_views_as_plain_functions(
    #[case] definition: &str,
    #[case] ty: &str,
    #[case] expected: &str,
) {
    let code = formatdoc! {"
        {ACCEPTANCE_SOURCES}
        def view() => {ty} requires Transaction:
            {definition}

        {ACCEPTANCE_SCRIPT}"};
    check_sink(&code, expected);
}

/// Each acceptance view under `@Materialize` answers as the plain function does.
#[rstest]
#[case::filtered_sum(
    "sum([o.qty for o in values(orders) if o.qty > 1])",
    "Int",
    "[6, 6, 2]"
)]
#[case::per_key_sum(
    "box([sum([o.qty for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "Map(String, Int)",
    "[[\"p\": 3, \"q\": 4], [\"p\": 2, \"q\": 5], [\"p\": 2, \"q\": 1]]"
)]
#[case::join_with_a_lookup(
    "sum([o.qty * price_of(o.sku) for o in values(orders)])",
    "Int",
    "[9, 8, 18]"
)]
#[case::per_group_max(
    "box([max([o.price for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "Map(String, Int)",
    "[[\"p\": 7, \"q\": 2], [\"p\": 5, \"q\": 2], [\"p\": 5, \"q\": 1]]"
)]
fn acceptance_views_are_maintained(
    #[case] definition: &str,
    #[case] ty: &str,
    #[case] expected: &str,
) {
    let code = formatdoc! {"
        {ACCEPTANCE_SOURCES}
        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        {ACCEPTANCE_SCRIPT}"};
    check_view(&code, expected);
}

/// Views no rule was written for, which combine the group, filter and aggregate rules
/// differently from the acceptance views.
#[rstest]
#[case::per_key_count(
    "box([sum([1 for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "[[\"p\": 2, \"q\": 1], [\"p\": 1, \"q\": 2], [\"p\": 1, \"q\": 1]]"
)]
#[case::per_key_filtered_sum(
    "box([sum([o.qty * o.price for o in g if o.price > 2]) for g in groupby(values(orders), \\o -> o.sku)])",
    "[[\"p\": 17, \"q\": 0], [\"p\": 10, \"q\": 0], [\"p\": 10, \"q\": 0]]"
)]
fn combinations_without_their_own_rule(#[case] definition: &str, #[case] expected: &str) {
    let code = formatdoc! {"
        {ACCEPTANCE_SOURCES}
        @Materialize
        def view() => Map(String, Int) requires Transaction:
            {definition}

        {ACCEPTANCE_SCRIPT}"};
    check_view(&code, expected);
}

/// The script of [`groups_of_a_filtered_source`]: an order filtered out, one moved to another
/// group, a removal that empties a group, and an overwrite that filters an order out.
const FILTERED_GROUPS_SCRIPT: &str = indoc! {r#"
    steps := 0
    for step in [0, 1, 2]:
        steps += 1
        with begin():
            if step == 0:
                orders["o1"] := (sku="p", qty=2, price=5)
                orders["o2"] := (sku="p", qty=1, price=7)
                orders["o3"] := (sku="q", qty=4, price=2)
            if step == 1:
                orders["o2"] := (sku="q", qty=3, price=1)
            if step == 2:
                orders.remove("o3")
                orders.remove("absent")
                orders["o1"] := (sku="p", qty=1, price=5)
            out << view()
"#};

/// A group-by over a filtered source: the groups' domain is refined by the filter and by the
/// key, and the key reads the filter's comprehension at the written position.
#[test]
fn groups_of_a_filtered_source() {
    let code = formatdoc! {"
        {ACCEPTANCE_SOURCES}
        @Materialize
        def view() => Map(String, Int) requires Transaction:
            box([sum([o.qty for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> o.sku)])

        {FILTERED_GROUPS_SCRIPT}"};
    check_view(&code, r#"[["p": 2, "q": 4], ["p": 2, "q": 7], ["q": 3]]"#);
}

/// The filter excludes the second order, and the key separates the two survivors.
#[test]
fn a_group_by_over_a_filtered_cell_separates_the_surviving_orders() {
    check_sink(
        indoc! {r#"
        xs: Cell(Map(String, {sku: String, qty: Int})) := box(map([("a", (sku="p", qty=2)), ("b", (sku="p", qty=1)), ("c", (sku="q", qty=4))]))
        out = test_sink()
        def view() => Map(String, Int) requires Transaction:
            box([sum([o.qty for o in g]) for g in groupby([o for o in values(xs) if o.qty > 1], \o -> o.sku)])
        with begin():
            out << view()
    "#},
        r#"[["p": 2, "q": 4]]"#,
    );
}

// PIN: the same group-by written in the transaction rather than in a function fails scoping:
// the sink's element type reads the comprehension's `__anf` binder outside its `let`.
#[test]
// A debug build refuses at the scope check; a build without debug assertions fails later.
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "is read by a type that nothing around it binds")
)]
#[cfg_attr(
    not(debug_assertions),
    should_panic(expected = "post-transact produced an invalid tree")
)]
fn pin_a_group_by_over_a_filtered_cell_fed_to_a_sink() {
    check_sink(
        indoc! {r#"
        xs: Cell(Map(String, {sku: String, qty: Int})) := box(map([("a", (sku="p", qty=2)), ("b", (sku="p", qty=1)), ("c", (sku="q", qty=4))]))
        out = test_sink()
        with begin():
            out << box([sum([o.qty for o in g]) for g in groupby([o for o in values(xs) if o.qty > 1], \o -> o.sku)])
    "#},
        r#"[["p": 2, "q": 4]]"#,
    );
}

/// A product removed and reinserted in one transaction reaches both the old order and the
/// order inserted while the product was absent.
#[test]
fn a_reinserted_product_reaches_both_orders() {
    check_view(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, qty: Int})) := box(map([(1, (sku=1, qty=2))]))
            products: Cell(Map(Int, Int)) := box(map([(1, 4)]))
            out = test_sink()

            def price_of(sku: Int) => Int requires Transaction:
                match products[sku]:
                    case Option::some(p):
                        p
                    case Option::none:
                        0

            @Materialize
            def view() => Int requires Transaction:
                sum([o.qty * price_of(o.sku) for o in values(orders)])

            with begin():
                products.remove(1)
                orders[2] := (sku=1, qty=3)
                products[1] := 2
                out << view()
        "#},
        "[10]",
    );
}

/// The join keeps an index of `orders` by the SKU each order looks up, so a write of a product
/// reaches the orders that read it. The script removes a product that orders read and writes it
/// again in one transaction, and inserts and moves orders onto it between the two writes.
#[test]
#[ignore = "over 60 s in debug; see a_reinserted_product_reaches_both_orders"]
fn a_join_with_a_lookup_follows_writes_of_both_cells() {
    let code = formatdoc! {r#"
        {ACCEPTANCE_SOURCES}
        @Materialize
        def view() => Int requires Transaction:
            sum([o.qty * price_of(o.sku) for o in values(orders)])

        steps := 0
        for step in [0, 1, 2, 3]:
            steps += 1
            with begin():
                if step == 0:
                    products["p"] := (price=3)
                    orders["o1"] := (sku="p", qty=2, price=5)
                    orders["o2"] := (sku="p", qty=1, price=7)
                    orders["o3"] := (sku="q", qty=4, price=2)
                if step == 1:
                    products["p"] := (price=4)
                    orders["o2"] := (sku="q", qty=1, price=1)
                if step == 2:
                    orders.remove("o3")
                    orders.remove("absent")
                    products["q"] := (price=10)
                if step == 3:
                    products.remove("p")
                    orders["o4"] := (sku="p", qty=5, price=1)
                    products["p"] := (price=2)
                    orders["o2"] := (sku="p", qty=3, price=1)
                out << view()
    "#};
    check_view(&code, "[9, 8, 18, 20]");
}

/// The state a view keeps beside its value, a group's members or an index, is a view of the
/// sources too: it starts from its definition over cells that start with entries, and follows a
/// write of the whole cell or a removal. The join's whole write is pinned
/// (`pin_a_lookup_sum_after_a_whole_write_of_an_empty_map`).
#[rstest]
#[case::members(
    "Map(String, Int)",
    "box([min([o.price for o in g]) for g in groupby(values(orders), \\o -> o.sku)])",
    "orders := empty_map()",
    r#"[["p": 4], [], ["q": 1]]"#
)]
#[case::index(
    "Int",
    "sum([o.qty * price_of(o.sku) for o in values(orders)])",
    "orders.remove(\"o0\")",
    "[30, 20, 22]"
)]
fn attached_state_starts_from_entries(
    #[case] ty: &str,
    #[case] definition: &str,
    #[case] write: &str,
    #[case] expected: &str,
) {
    let code = formatdoc! {r#"
        orders: Cell(Map(String, {{sku: String, qty: Int, price: Int}})) := box(map([("o0", (sku="p", qty=1, price=4))]))
        products: Cell(Map(String, {{price: Int}})) := box(map([("p", (price=10))]))
        out = test_sink()

        def price_of(sku: String) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        steps := 0
        for step in [0, 1, 2]:
            steps += 1
            with begin():
                if step == 0:
                    orders["o1"] := (sku="p", qty=2, price=5)
                if step == 1:
                    {write}
                if step == 2:
                    products["q"] := (price=2)
                    orders["o3"] := (sku="q", qty=1, price=1)
                out << view()
    "#};
    check_view(&code, expected);
}

// PIN: a sum that looks another cell up, over a cell written whole with `empty_map()` earlier in
// the same transaction, fails operator conversion with a `compose` left after lambda
// elimination.
#[test]
#[should_panic(expected = "unsupported Builtin(compose)")]
fn pin_a_lookup_sum_after_a_whole_write_of_an_empty_map() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(String, {sku: String, qty: Int})) := box(map([("o0", (sku="p", qty=1))]))
            products: Cell(Map(String, {price: Int})) := box(map([("p", (price=10))]))
            out = test_sink()

            def price_of(sku: String) => Int requires Transaction:
                match products[sku]:
                    case Option::some(p):
                        p.price
                    case Option::none:
                        0

            with begin():
                orders := empty_map()
                out << sum([o.qty * price_of(o.sku) for o in values(orders)])
        "#},
        "[0]",
    );
}

// PIN: a map literal passed to a function whose parameter is a `Map` and summed there fails the
// post-lambda-elim check: the sum's domain is the parameter's keys where the literal's keys are
// expected. A whole write of a cell with a map literal, which the cell's maintenance sums, fails
// the same way.
#[test]
#[should_panic(expected = "post-lambda-elim produced an invalid tree")]
fn pin_a_map_literal_summed_through_a_map_parameter() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(String, Int)) := empty_map()
            out = test_sink()

            def total(m: Map(String, Int)) => Int:
                sum([o for o in values(m)])

            with begin():
                m = box(map([("o2", 3)]))
                t = total(m)
                orders := m
                out << t
        "#},
        "[3]",
    );
}

/// Lower the maximum below the minimum and remove the old minimum in the same transaction.
#[rstest]
#[case::max("max", "[[1: 5]]")]
#[case::min("min", "[[1: 1]]")]
fn a_group_extreme_after_a_decrease_and_removal(#[case] aggregate: &str, #[case] expected: &str) {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, price: Int})) := box(map([(1, (sku=1, price=7)), (2, (sku=1, price=5)), (3, (sku=1, price=3))]))
        out = test_sink()

        @Materialize
        def view() => Map(Int, Int) requires Transaction:
            box([AGG([o.price for o in g]) for g in groupby(values(orders), \o -> o.sku)])

        with begin():
            orders[1] := (sku=1, price=1)
            orders.remove(3)
            out << view()
    "#}
    .replace("AGG", aggregate);
    check_view(&code, expected);
}

/// A per-group maximum and minimum keep each group's members, so a decrease of the maximum, its
/// removal, a move to another group, and an insertion removed in the same transaction each read
/// the group's remaining members.
#[rstest]
#[case::max(
    "max",
    r#"[["p": 7, "q": 2], ["p": 5, "q": 2], ["p": 1, "q": 5], ["p": 1]]"#
)]
#[case::min(
    "min",
    r#"[["p": 5, "q": 2], ["p": 1, "q": 2], ["p": 1, "q": 5], ["p": 1]]"#
)]
#[ignore = "over 7 GB in debug; see a_group_extreme_after_a_decrease_and_removal"]
fn a_per_group_extreme_follows_decreases_and_removals(
    #[case] aggregate: &str,
    #[case] expected: &str,
) {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int, price: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def view() => Map(String, Int) requires Transaction:
            box([AGG([o.price for o in g]) for g in groupby(values(orders), \o -> o.sku)])

        steps := 0
        for step in [0, 1, 2, 3]:
            steps += 1
            with begin():
                if step == 0:
                    orders["o1"] := (sku="p", qty=2, price=5)
                    orders["o2"] := (sku="p", qty=1, price=7)
                    orders["o3"] := (sku="q", qty=4, price=2)
                if step == 1:
                    orders["o2"] := (sku="p", qty=1, price=1)
                if step == 2:
                    orders.remove("o3")
                    orders.remove("absent")
                    orders["o1"] := (sku="q", qty=1, price=5)
                if step == 3:
                    orders.remove("o1")
                    orders["o4"] := (sku="p", qty=1, price=9)
                    orders.remove("o4")
                out << view()
    "#}
    .replace("AGG", aggregate);
    check_view(&code, expected);
}

/// A view kept as a map follows entry writes and removals: the per-SKU sum of `orders`, where a
/// removal empties one group.
#[test]
fn a_group_map_follows_writes_and_removals() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {sku: String, qty: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def per_sku() => Map(String, Int) requires Transaction:
            box([sum([o.qty for o in g]) for g in groupby(values(orders), \o -> o.sku)])

        steps := 0
        for step in [0, 1]:
            steps += 1
            with begin():
                if step == 0:
                    orders["a"] := (sku="x", qty=2)
                    orders["b"] := (sku="x", qty=3)
                    orders["c"] := (sku="y", qty=5)
                if step == 1:
                    orders.remove("c")
                out << per_sku()
    "#};
    check_view(code, r#"[["x": 5, "y": 5], ["x": 5]]"#);
}

/// A view whose result is a pointwise collection over one cell is kept whole, and an entry
/// write moves the one entry it changes.
#[test]
fn a_collection_result_follows_entry_writes() {
    let code = indoc! {r#"
        stock: Cell(Map(String, Int)) := box(map([("a", 1)]))
        out = test_sink()

        @Materialize
        def doubled() => Map(String, Int) requires Transaction:
            box([q * 2 for q in values(stock) if q > 1])

        steps := 0
        for step in [0, 1]:
            steps += 1
            with begin():
                if step == 0:
                    stock["b"] := 4
                if step == 1:
                    stock["a"] := 5
                    stock.remove("b")
                out << doubled()
    "#};
    check_view(code, r#"[["b": 8], ["a": 10]]"#);
}

/// The storefront's distinct customers per region: a count of each region's set of customers.
/// A customer's second order in a region leaves the count alone, its removal of one of two orders
/// leaves it too, and the removal of the last one lowers it; a move to another region moves the
/// customer when no other order holds it in the old one.
#[test]
fn distinct_customers_per_region() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {customer: String, region: String})) := empty_map()
        out = test_sink()

        @Materialize
        def active() => Map(String, Int) requires Transaction:
            box([sum([1 for c in set([o.customer for o in g])]) for g in groupby(values(orders), \o -> o.region)])

        steps := 0
        for t in [(k=1, c="u", r="eu", op=1), (k=2, c="u", r="eu", op=1), (k=3, c="v", r="eu", op=1), (k=1, c="u", r="eu", op=2), (k=2, c="u", r="us", op=1), (k=3, c="v", r="eu", op=2)]:
            steps += 1
            with begin():
                if t.op == 1:
                    orders[t.k] := (customer=t.c, region=t.r)
                else:
                    orders.remove(t.k)
                out << active()
    "#};
    check_view(
        code,
        r#"[["eu": 1], ["eu": 1], ["eu": 2], ["eu": 2], ["eu": 1, "us": 1], ["us": 1]]"#,
    );
}

/// A value the definition computes only where a filter holds is computed by the maintenance only
/// there: the call `share(o)` divides by `o.qty`, which the filter keeps from `0`, and an order
/// with `qty = 0` is written, overwritten and removed without a fault.
#[test]
fn a_faulting_call_under_a_filter_is_evaluated_only_where_the_filter_holds() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {qty: Int})) := empty_map()
        out = test_sink()

        def share(o: {qty: Int}) => Int:
            100 // o.qty

        @Materialize
        def total() => Int requires Transaction:
            sum([share(o) for o in values(orders) if o.qty != 0])

        steps := 0
        for t in [(k=1, q=0, op=1), (k=2, q=4, op=1), (k=1, q=5, op=1), (k=2, q=0, op=1), (k=2, q=0, op=2)]:
            steps += 1
            with begin():
                if t.op == 1:
                    orders[t.k] := (qty=t.q)
                else:
                    orders.remove(t.k)
                out << total()
    "#};
    check_view(code, "[0, 25, 45, 20, 20]");
}

/// What one compile learns about its views does not reach the next compile on the same thread:
/// after a refused view and a maintained one, a program with no view inlines `reserved` at its
/// call as any function, and reads `orders` after each write.
#[test]
fn a_compile_without_views_after_compiles_with_views_on_one_thread() {
    let program = indoc! {r#"
        orders: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()

        @Materialize
        def reserved() => Int requires Transaction:
            DEFINITION

        for k in [1, 2, 1]:
            with begin():
                orders[k] := k * 10
                out << reserved()
    "#};
    check_compile_error(
        &program
            .replace("DEFINITION", "3")
            .replace("out = test_sink()\n", "")
            .replace("out << reserved()", "_ = reserved()"),
        "reads no cell, so there is nothing to maintain",
    );
    let view = program.replace("DEFINITION", "sum(values(orders))");
    check_sink(&view, "[10, 30, 30]");
    check_sink(&view.replace("@Materialize\n", ""), "[10, 30, 30]");
}

/// `cambra check` refuses the view a run refuses, at the same span with the same message, and
/// accepts the view a run maintains. The `max` of a whole cell is refused, and its subterm is the
/// body of `max` inlined from std, so the refusal is placed at the view's definition.
#[test]
fn cambra_check_refuses_the_view_a_run_refuses() {
    let program = indoc! {r#"
        import std::io::stdout
        import std::string
        orders: Cell(Map(Int, Int)) := empty_map()

        @Materialize
        def top() => Int requires Transaction:
            AGGREGATE(values(orders))

        with begin():
            orders[1] := 5
            stdout::writeln(string::from_int(top()))
    "#};
    let dir = std::env::temp_dir().join(format!("cambra-check-views-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("creating the directory");
    let run = |subcommand: Option<&str>, aggregate: &str| {
        let file = dir.join(format!("{aggregate}.cambra"));
        std::fs::write(&file, program.replace("AGGREGATE", aggregate)).expect("writing");
        let mut command = crate::it::cli::command();
        command.args(subcommand).arg(&file);
        command.output().expect("the command line spawns")
    };
    let message = "the materialized view `top` computes `max` over one group, which a removal of \
                   the extreme value reads whole, again from every entry of `orders` at each \
                   write; materialization does not support it yet";
    for subcommand in [Some("check"), None] {
        let refused = run(subcommand, "max");
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert_eq!(refused.status.code(), Some(1), "{subcommand:?}: {stderr}");
        assert!(stderr.contains(message), "{subcommand:?}: {stderr}");
        assert!(
            stderr.contains("max.cambra:5:1"),
            "{subcommand:?}: {stderr}"
        );
    }
    let checked = run(Some("check"), "sum");
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run(None, "sum").stdout), "5\n");
}

/// A write above the hidden cells fails at the splice. Checking ends at derivation.
#[test]
fn cambra_check_stops_before_splicing_writes() {
    let program = indoc! {r#"
        import std::io::stdout
        import std::string
        stock: Cell(Map(String, Int)) := empty_map()
        with begin():
            stock["a"] := 1
        limit = 0
        @Materialize
        def v() => Int requires Transaction:
            sum([q for q in values(stock) if q > limit])
        with begin():
            stdout::writeln(string::from_int(v()))
    "#};
    let file = std::env::temp_dir().join(format!("check_splice_{}.cambra", std::process::id()));
    std::fs::write(&file, program).expect("writing the program");
    let check = crate::it::cli::command()
        .arg("check")
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let run = crate::it::cli::command().arg(&file).output().unwrap();
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("comes before the view's cells are declared")
    );
    std::fs::remove_file(file).unwrap();
}

/// A sum over the pairs of two cells matched by key equality follows a write of either cell,
/// both in one transaction, a key change that moves a row to another match, and removals. Each
/// step writes an order `(oo, ok, os, oq)` and a product `(po, pk, pc, pr)`: `oo` and `po` are
/// `0` for no write, `1` for an entry write and `2` for a removal.
#[rstest]
#[timeout(Duration::from_secs(60))]
#[case::left_only(
    "[(0,0,0,0, 1,1,1,5), (1,1,1,2, 0,0,0,0), (1,2,1,3, 0,0,0,0)]",
    "[0, 10, 25]"
)]
#[case::right_only(
    "[(1,1,1,2, 0,0,0,0), (0,0,0,0, 1,1,1,5), (0,0,0,0, 1,2,1,7)]",
    "[0, 10, 24]"
)]
#[case::both_in_one_transaction("[(1,1,1,2, 1,1,1,5), (1,2,1,3, 1,2,1,7)]", "[10, 60]")]
#[case::a_key_change_moves_a_row(
    "[(1,1,1,2, 1,1,1,5), (0,0,0,0, 1,2,2,7), (1,1,2,2, 0,0,0,0), (0,0,0,0, 1,2,1,7)]",
    "[10, 10, 14, 0]"
)]
#[case::removals(
    "[(1,1,1,2, 1,1,1,5), (1,2,1,3, 0,0,0,0), (2,1,0,0, 0,0,0,0), (0,0,0,0, 2,1,0,0)]",
    "[10, 25, 15, 0]"
)]
fn an_equi_join_follows_writes_of_either_cell(#[case] steps: &str, #[case] expected: &str) {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        products: Cell(Map(Int, {cat: Int, price: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def revenue() => Int requires Transaction:
            sum([sum([o.qty * p.price for p in values(products) if p.cat == o.sku]) for o in values(orders)])

        steps := 0
        for t in STEPS:
            steps += 1
            with begin():
                if t.0 == 1:
                    orders[t.1] := (sku=t.2, qty=t.3)
                elif t.0 == 2:
                    orders.remove(t.1)
                if t.4 == 1:
                    products[t.5] := (cat=t.6, price=t.7)
                elif t.4 == 2:
                    products.remove(t.5)
                out << revenue()
    "#}
    .replace("STEPS", steps);
    check_view(&code, expected);
}

const GUARDED_JOIN: &str = indoc! {r#"
    import std::io::stdout
    import std::string
    orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
    products: Cell(Map(Int, {cat: Int, price: Int})) := empty_map()
    @Materialize
    def revenue() => Int requires Transaction:
        sum([sum([o.qty * p.price for p in values(products) if p.cat == 12 // o.qty]) for o in values(orders) if o.qty > 0])
    with begin():
        orders[1] := (sku=1, qty=0)
        products[1] := (cat=1, price=3)
        stdout::writeln(string::from_int(revenue()))
"#};

fn run_guarded_join(code: &str, name: &str) -> String {
    let file = std::env::temp_dir().join(format!("{name}_{}.cambra", std::process::id()));
    std::fs::write(&file, code).unwrap();
    let result = crate::it::cli::command().arg(&file).output().unwrap();
    std::fs::remove_file(file).unwrap();
    String::from_utf8_lossy(&result.stderr).into_owned()
}

#[test]
fn an_index_cannot_evaluate_a_partial_key_outside_its_filter() {
    let message = run_guarded_join(GUARDED_JOIN, "guarded_join");
    assert!(
        message.contains("materialization does not support it yet"),
        "{message}"
    );
}

#[test]
#[should_panic(expected = "MapDomain expected a function tiling")]
fn pin_a_filtered_outer_generator_with_an_inner_sum() {
    let code = GUARDED_JOIN.replace("@Materialize", "");
    let error = run_guarded_join(&code, "plain_join");
    assert!(error.is_empty(), "{error}");
}

/// The plain function of an equi-join written as one comprehension with two generators and an
/// equality filter is not planned. In a transaction, no collection in the enclosing row
/// supplies the product domain. Over two maps outside one the refusal is "a join whose
/// arm's extent holds keys the arm does not". Written as a sum per order of a filtered
/// sum over products, it compiles. This is the form `an_equi_join_follows_writes_of_either_cell`
/// materializes. Materialized, the one-comprehension form derives, and its seed, the sum over
/// the cells' initial values, reaches the second refusal.
#[test]
#[should_panic(expected = "is neither a projection nor a membership reading the row")]
fn pin_a_comprehension_with_two_generators_and_an_equality_filter() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        products: Cell(Map(Int, {cat: Int, price: Int})) := empty_map()
        out = test_sink()

        def revenue() => Int requires Transaction:
            sum([o.qty * p.price for o in values(orders) for p in values(products) if p.cat == o.sku])

        steps := 0
        for t in [1, 2]:
            steps += 1
            with begin():
                orders[t] := (sku=t, qty=2)
                products[t] := (cat=t, price=5)
                out << revenue()
    "#};
    check_sink(code, "[10, 20]");
}

#[test]
fn a_group_by_with_a_tuple_key_in_a_transaction() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(Int, Int)) := empty_map()
            out = test_sink()
            with begin():
                orders[1] := 2
                totals = [sum(g) for g in groupby(values(orders), \q -> (q, q))]
                out << sum(totals)
        "#},
        "[2]",
    );
}

/// Equal pairs share a group. Sharing only one field leaves two groups, so the squared
/// totals distinguish all three groups from a single sum and from four singletons.
#[rstest]
#[case::tuple("(l.0, l.1)")]
#[case::record("(region=l.0, category=l.1)")]
fn a_group_by_in_a_transaction_uses_the_whole_key(#[case] key: &str) {
    check_sink(
        &formatdoc! {r#"
            lines: Cell(Map(Int, {{String, String, Int}})) := empty_map()
            out = test_sink()
            with begin():
                lines[0] := ("eu", "toys", 3)
                lines[1] := ("eu", "books", 5)
                lines[2] := ("eu", "toys", 7)
                lines[3] := ("us", "toys", 2)
                rows = [(max([l.0 for l in g]), sum([l.2 for l in g])) for g in groupby(values(lines), \l -> {key})]
                out << sum([r.1 * r.1 for r in rows])
        "#},
        "[129]",
    );
}

/// Orders in the same region contribute to the same category across customers. The
/// cancelled order contributes neither its sale nor its customer.
const STOREFRONT: &str = indoc! {r#"
    orders: Cell(Map(String, {customer: String, items: List({sku: String, qty: Int}), status: String})) := empty_map()
    products: Cell(Map(String, {price: Int, category: String})) := empty_map()
    customers: Cell(Map(String, {region: String, tier: String})) := empty_map()
    out = test_sink()

    def price_of(sku: String) => Int requires Transaction:
        match products[sku]:
            case Option::some(p):
                p.price
            case Option::none:
                0

    def category_of(sku: String) => String requires Transaction:
        match products[sku]:
            case Option::some(p):
                p.category
            case Option::none:
                ""

    def region_of(customer: String) => String requires Transaction:
        match customers[customer]:
            case Option::some(c):
                c.region
            case Option::none:
                ""

    def storefront() => {top: Map(String, Int), active: Map(String, Int)} requires Transaction:
        live = [o for o in values(orders) if o.status != "cancelled"]
        lines = [(region_of(o.customer), category_of(it.sku), it.qty * price_of(it.sku)) for o in live for it in o.items]
        rows = [(max([l.0 for l in g]), sum([l.2 for l in g])) for g in groupby(lines, \l -> (l.0, l.1))]
        top = [max([r.1 for r in g]) for g in groupby(rows, \r -> r.0)]
        pairs = [(region_of(o.customer), o.customer) for o in live]
        active = [sum([1 for c in set([p.1 for p in g])]) for g in groupby(pairs, \p -> p.0)]
        (top=box(top), active=box(active))

    with begin():
        customers["u1"] := (region="eu", tier="a")
        customers["u2"] := (region="eu", tier="b")
        customers["u3"] := (region="us", tier="a")
        products["p1"] := (price=3, category="toys")
        products["p2"] := (price=5, category="books")
        products["p3"] := (price=2, category="toys")
        orders["o1"] := (customer="u1", items=box([(sku="p1", qty=2), (sku="p2", qty=1)]), status="paid")
        orders["o2"] := (customer="u2", items=box([(sku="p3", qty=4)]), status="paid")
        orders["o3"] := (customer="u3", items=box([(sku="p2", qty=3)]), status="paid")
        orders["o4"] := (customer="u3", items=box([(sku="p1", qty=10)]), status="cancelled")
        out << storefront()
"#};

/// The European toy sales total 6 + 8, above the 5 for books. The US sale is 15 for books.
const STOREFRONT_RESULT: &str = r#"[(active: ["eu": 2, "us": 1], top: ["eu": 14, "us": 15])]"#;

/// The full report counts distinct customers beside the two successive groupings.
#[test]
#[ignore = "over 60 s; see each_region_takes_the_maximum_of_its_own_category_totals"]
fn the_plain_storefront() {
    check_sink(STOREFRONT, STOREFRONT_RESULT);
}

/// The carts of the inverted-index pins: each cart's lines, read through a helper's lookup.
const CART_LINES: &str = indoc! {r#"
    carts: Cell(Map(String, List(String))) := box(map([("c1", box(["x", "y"])), ("c2", box(["y"]))]))
    out = test_sink()

    def lines_of(c: String) => List(String) requires Transaction:
        match carts[c]:
            case Option::some(cart):
                cart
            case Option::none:
                box([])
"#};

// PIN: a group-by over a generator whose inner source is a helper's lookup of a cell, the
// inverted index of `src/ccl/design/incremental.md`, fails in lambda elimination in a function:
// the group-by's curried morphism has a type that reads the generator's collection `__anf`
// in a domain its input does not determine. The materialized inverted index needs this plain
// function first.
#[test]
#[should_panic(expected = "reads a binder no term binder around it binds")]
fn pin_a_group_by_over_a_generator_through_a_cell_lookup_in_a_function() {
    let code = formatdoc! {r#"
        {CART_LINES}
        def view() => Map(String, Int) requires Transaction:
            box([sum([1 for p in g]) for g in groupby([(i, c) for c in keys(carts) for i in lines_of(c)], \p -> p.0)])

        with begin():
            out << view()
    "#};
    check_sink(&code, r#"[["x": 1, "y": 2]]"#);
}

// PIN: the group-by of `pin_a_group_by_over_a_generator_through_a_cell_lookup_in_a_function`
// written in the transaction fails in planning. The row carries the carts, but no
// collection indexed by the dependent pair of a cart key and a line position.
#[test]
#[should_panic(expected = "is neither a projection nor a membership reading the row")]
fn pin_a_group_by_over_a_generator_through_a_cell_lookup_in_a_transaction() {
    let code = formatdoc! {r#"
        {CART_LINES}
        with begin():
            out << sum([sum([1 for p in g]) for g in groupby([i for c in keys(carts) for i in lines_of(c)], \p -> p)])
    "#};
    check_sink(&code, "[3]");
}

// PIN: a generator over a boxed map's checked lookup at each of its keys panics in inference:
// a variable resolves to the domain of an `__anf` binder outside the telescope it is solved in.
#[test]
// A debug build refuses at the scope check; a build without debug assertions fails later.
#[cfg_attr(debug_assertions, should_panic(expected = "outside its telescope"))]
#[cfg_attr(
    not(debug_assertions),
    should_panic(expected = "pinning an unreachable payload variable cannot fail")
)]
fn pin_a_generator_over_a_boxed_maps_lookup_at_its_keys() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            xss = box(map([("c1", box(["x", "y"])), ("c2", box(["y"]))]))
            out << sum([1 for c in keys(xss) for i in xss[c]!])
        "#},
        "[(): 3]",
    );
}

// PIN: a guard on a generator over a cell's values, followed by a generator over a field of its
// element, fails inference in a function with a scope violation. The storefront's `lines`
// filters the orders this way. Without the guard the same comprehension compiles.
#[test]
#[should_panic(expected = "Scope violation (compiler bug")]
fn pin_a_guarded_generator_over_a_cell_before_a_dependent_generator() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(String, {items: List(Int), status: String})) := empty_map()
            out = test_sink()

            def view() => Int requires Transaction:
                sum([it for o in values(orders) if o.status != "cancelled" for it in o.items])

            with begin():
                orders["o1"] := (items=box([2, 3]), status="paid")
                out << view()
        "#},
        "[5]",
    );
}

/// With no outer rows there are no inner groups, but both levels still have a domain.
#[test]
fn a_generator_over_the_lists_of_an_empty_map() {
    check_sink(
        indoc! {r#"
            def flat(m: Map(String, List(Int))) => Int:
                sum([it for o in values(m) for it in o])
            out = test_sink()
            out << flat(empty_map())
        "#},
        "[(): 0]",
    );
}

const ORDER_POSITIONS: &str = indoc! {r#"
    orders: Cell(Map(Int, {customer: Int, items: List({sku: Int, qty: Int}), status: Int})) := empty_map()
    lines: Cell(Map({Int, Int}, Int)) := empty_map()
    out = test_sink()
    with begin():
        orders[1] := (customer=7, items=box([(sku=2, qty=1), (sku=3, qty=4)]), status=1)
        match orders[1]:
            case Option::some(o):
                for j in keys(o.items):
                    lines[(1, j)] := o.customer + j
            case Option::none:
                _ = ()
        out << lines
"#};

/// The list and the loop body read one order. The index supplied by the
/// loop belongs to that order's list even after the writer has been lifted.
#[test]
fn a_plain_dependent_generator_updates_a_pair_key() {
    check_sink(ORDER_POSITIONS, "[[(_0: 1, _1: 0): 7, (_0: 1, _1: 1): 8]]");
}

#[test]
#[should_panic(expected = "found {_ where _ in keys(o.items)}")]
fn pin_a_loop_index_retrieves_its_own_item() {
    check_sink(
        &ORDER_POSITIONS.replace("+ j", "+ o.items[j]!.qty"),
        "[[(_0: 1, _1: 0): 8, (_0: 1, _1: 1): 11]]",
    );
}

/// An entry write can supply an open list inside a record even when the map it updates
/// is still a column. A subsequent read of that record sees the written list.
#[test]
fn a_helper_sums_a_looked_up_records_list() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(String, {items: List(Int)})) := empty_map()
            out = test_sink()
            def total(k: String) => Int requires Transaction:
                match orders[k]:
                    case Option::some(o):
                        sum(o.items)
                    case Option::none:
                        0
            with begin():
                orders["o1"] := (items=box([2, 3]))
                out << total("o1")
        "#},
        "[5]",
    );
}

/// A sum over a comprehension with two generators, the second over a list in the first's
/// element, is the sum of each outer entry's sum, so a write moves it by the written entry's
/// sums. The writes share one transaction, which fixes their order: root transactions are
/// ordered only by commit order (`docs/chl-spec.md`, "8.5 Ordering and concurrency"). The cell
/// may start empty even when its values hold lists of records.
#[rstest]
#[case::empty_orders(
    "{customer: String, items: List({sku: String, qty: Int}), status: String}",
    "sum([it.qty for o in values(orders) for it in o.items])",
    "empty_map()",
    indoc! {r#"
        orders["o1"] := (customer="u1", items=box([(sku="p", qty=2), (sku="q", qty=3)]), status="paid")
        out << view()
        orders.remove("o1")
        out << view()
    "#},
    "[`out<<(0): 0, `out<<#1(0): 5, `out<<#2(0): 0]"
)]
#[case::lists(
    "List(Int)",
    "sum([it for o in values(orders) for it in o])",
    r#"box(map([("o0", box([7])), ("o1", box([2, 3]))]))"#,
    indoc! {r#"
        orders["o1"] := box([1])
        out << view()
        orders["o2"] := box([4])
        orders.remove("o0")
        orders.remove("absent")
        out << view()
        orders["o3"] := box([])
        orders["o2"] := box([5, 6])
        out << view()
    "#},
    "[`out<<(0): 12, `out<<#1(0): 8, `out<<#2(0): 5, `out<<#3(0): 12]"
)]
#[case::a_field_of_records(
    "{items: List({sku: String, qty: Int})}",
    "sum([it.qty for o in values(orders) for it in o.items])",
    r#"box(map([("o0", (items=box([(sku="p", qty=7)])))]))"#,
    indoc! {r#"
        orders["o1"] := (items=box([(sku="p", qty=2), (sku="q", qty=3)]))
        out << view()
        orders.remove("o0")
        orders["o1"] := (items=box([(sku="q", qty=1)]))
        out << view()
    "#},
    "[`out<<(0): 7, `out<<#1(0): 12, `out<<#2(0): 1]"
)]
fn a_sum_over_two_generators_follows_entry_writes(
    #[case] value: &str,
    #[case] definition: &str,
    #[case] init: &str,
    #[case] writes: &str,
    #[case] expected: &str,
) {
    let writes = writes.replace('\n', "\n    ");
    let code = formatdoc! {"
        orders: Cell(Map(String, {value})) := {init}
        out = test_sink()

        @Materialize
        def view() => Int requires Transaction:
            {definition}

        with begin():
            out << view()
            {writes}
    "};
    check_view(&code, expected);
}

/// An overwrite that excludes the cheapest order leaves the other order as the minimum.
#[test]
fn a_filtered_minimum_loses_its_cheapest_order() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, qty: Int, price: Int})) := box(map([(1, (sku=1, qty=2, price=1)), (2, (sku=1, qty=2, price=5))]))
            out = test_sink()

            @Materialize
            def view() => Map(Int, Int) requires Transaction:
                box([min([o.price for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \o -> o.sku)])

            with begin():
                orders[1] := (sku=1, qty=1, price=1)
                out << view()
        "#},
        "[[1: 5]]",
    );
}

/// A per-group minimum over a filtered source, through [`FILTERED_GROUPS_SCRIPT`].
#[test]
#[ignore = "over 5 GB in debug; see a_filtered_minimum_loses_its_cheapest_order"]
fn a_per_group_minimum_of_a_filtered_source() {
    let code = formatdoc! {"
        {ACCEPTANCE_SOURCES}
        @Materialize
        def view() => Map(String, Int) requires Transaction:
            box([min([o.price for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> o.sku)])

        {FILTERED_GROUPS_SCRIPT}"};
    check_view(&code, r#"[["p": 5, "q": 2], ["p": 5, "q": 1], ["q": 1]]"#);
}

/// The maintained views of the acceptance list, each over `orders` and `products` (from
/// [`ACCEPTANCE_SOURCES`]).
const MAINTAINED_VIEWS: [(&str, &str); 3] = [
    (
        "Map(String, Int)",
        "box([sum([o.qty for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> o.sku)])",
    ),
    (
        "Map(String, Int)",
        "box([min([o.price for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> o.sku)])",
    ),
    (
        "Int",
        "sum([o.qty * price_of(o.sku) for o in values(orders)])",
    ),
];

/// `MAINTAINED_VIEWS[view]` read in a transaction that writes one entry of `orders`, with no
/// sink, so that it compiles outside a test context.
fn a_single_write_of(view: usize) -> String {
    let (ty, definition) = MAINTAINED_VIEWS[view];
    let sources = ACCEPTANCE_SOURCES.replace("out = test_sink()\n", "");
    formatdoc! {r#"
        {sources}
        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        with begin():
            orders["o1"] := (sku="p", qty=2, price=5)
            _ = view()
        await_final(orders)
    "#}
}

/// The nodes of the transaction phase's output for `code`.
fn nodes_after_transact(code: &str) -> usize {
    fn count(e: &cambra::ccl::Expr) -> usize {
        let mut n = 1;
        e.walk_children(|c| n += count(c));
        n
    }
    count(&compile_to(&LoadedProgram::test(code), Phase::Transact).expect("the program compiles"))
}

/// The plain transaction includes the inlined view and the source write. Each phase of an
/// overwrite contributes a bounded number of nodes per input node. Transaction lowering copies
/// the bindings read by each branch, so its bound allows a further factor for those copies.
fn maintenance_budget(view: usize) -> usize {
    let plain = a_single_write_of(view).replace("@Materialize", "");
    let input = nodes_in_transactions_after_inline(&plain);
    2 * 4 * input
}

#[rstest]
#[case::group_sum(0)]
#[case::group_min(1)]
#[case::lookup_join(2)]
fn a_single_write_compiles_within_a_node_budget(#[case] view: usize) {
    let budget = 7 * maintenance_budget(view);
    let nodes = nodes_after_transact(&a_single_write_of(view));
    assert!(
        nodes <= budget,
        "a single maintained write compiles to {nodes} nodes after the transaction phase, over \
         its budget of {budget}"
    );
}

/// The observations of a hidden map in the transaction that overwrites one order.
fn hidden_observations(view: usize, cell: &str) -> Option<(usize, usize)> {
    let plans = planned_entry_accesses(&a_single_write_of(view));
    let plan = plans
        .iter()
        .find_map(|plan| plan.as_ref())
        .expect("the maintaining transaction has an entry plan");
    planned_observations(Some(plan), "reads", cell)
}

/// Removal and insertion each feed the observed count. The minimum is computed from members
/// and written without reading the old minimum, so its result map has no keys to validate.
#[rstest]
#[case::sum_count(0, "view'count", 2)]
#[case::minimum_count(1, "view'count", 2)]
#[case::minimum_result(1, "view'0", 0)]
fn a_grouped_write_plans_its_hidden_entries(
    #[case] view: usize,
    #[case] cell: &str,
    #[case] fed: usize,
) {
    assert_eq!(hidden_observations(view, cell), Some((0, fed)));
}

/// A lookup can read an entry from a shared root independently of whether the store can
/// validate that entry alone. Check both properties on each map in the maintaining writer.
#[rstest]
#[case::group_sum(0, "view'0", (0, 2))]
#[case::group_min(1, "view'members", (0, 2))]
#[case::lookup_index(2, "view'index_orders", (1, 1))]
#[case::lookup_count(2, "view'index_orders_count", (1, 1))]
fn a_maintenance_transaction_reads_each_hidden_map_by_entry(
    #[case] view: usize,
    #[case] cell: &str,
    #[case] expected: (usize, usize),
) {
    let points = planned_point_reads(&a_single_write_of(view));
    assert!(
        points
            .iter()
            .any(|writer| writer.iter().any(|key| key == cell)),
        "{cell} in {points:?}"
    );
    assert_eq!(hidden_observations(view, cell), Some(expected));
}

/// The members of each group, seeded from a cell that starts with entries, hold the group's own
/// positions: after a write into group 1, its minimum is read back from members that do not hold
/// the entry of group 2. Each group of an attached state is a cast of the source's positions
/// onto the group, as lowering builds a group (`crate::ccl::typed::groupby`).
#[test]
fn the_members_of_a_seeded_group_hold_their_own_positions() {
    check_view(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, price: Int})) := box(map([(1, (sku=1, price=5)), (2, (sku=2, price=1))]))
            out = test_sink()

            @Materialize
            def view() => Map(Int, Int) requires Transaction:
                box([min([o.price for o in g]) for g in groupby(values(orders), \o -> o.sku)])

            with begin():
                orders[3] := (sku=1, price=7)
            with begin():
                out << view()
            out
        "#},
        r#"[[1: 5, 2: 1]]"#,
    );
}

// ---------------------------------------------------------------------------
// The differential harness
// ---------------------------------------------------------------------------
//
// Each maintained view runs a deterministic pseudo-random script of transactions over `orders`
// and `products`, and feeds `out` its value after every transaction. The materialized view must
// feed what the plain function feeds (`src/ccl/design/incremental.md`, "Obligations for a
// primitive": a whole view is tested against recomputation after every write of random
// transactions). Each transaction has three write slots, an order, a product and an order, in
// that order; a slot inserts or overwrites an entry, removes one (present or absent), or does
// nothing. Keys, SKUs and products range over small sets, so writes collide, move orders between
// groups, empty groups and remove what other entries look up.

/// A deterministic generator: SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A value in `lo..=hi`.
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % (hi - lo + 1) as u64) as i64
    }
}

/// An order `(sku, qty, price)`.
type Order = (i64, i64, i64);
/// A product `(price, category)`.
type Product = (i64, i64);

/// One write slot: an entry write of `value` at `key`, its removal, or nothing.
#[derive(Clone, Copy)]
enum Slot<V> {
    Nothing,
    Put(i64, V),
    Remove(i64),
}

impl<V> Slot<V> {
    fn apply(self, entries: &mut std::collections::BTreeMap<i64, V>) {
        match self {
            Slot::Nothing => {}
            Slot::Put(k, v) => {
                entries.insert(k, v);
            }
            Slot::Remove(k) => {
                entries.remove(&k);
            }
        }
    }
}

/// One transaction: an order slot, a product slot and an order slot, in that order.
struct Txn {
    o1: Slot<Order>,
    p: Slot<Product>,
    o2: Slot<Order>,
}

/// A script: the cells' initial entries and the transactions.
struct Script {
    orders: Vec<(i64, Order)>,
    products: Vec<(i64, Product)>,
    txns: Vec<Txn>,
}

impl Script {
    /// The script of `seed`: `txns` transactions, over cells that start with a few entries where
    /// `with_entries`. A fifth of slots do nothing and a fifth remove an entry.
    fn new(seed: u64, with_entries: bool, txns: usize) -> Script {
        let mut rng = Rng(seed);
        let order = |rng: &mut Rng| (rng.range(1, 3), rng.range(0, 4), rng.range(1, 9));
        let product = |rng: &mut Rng| (rng.range(1, 9), rng.range(1, 2));
        fn slot<V>(rng: &mut Rng, keys: i64, value: impl Fn(&mut Rng) -> V) -> Slot<V> {
            let (op, k) = (rng.range(0, 9), rng.range(1, keys));
            let v = value(rng);
            match op {
                0 | 1 => Slot::Nothing,
                2 | 3 => Slot::Remove(k),
                _ => Slot::Put(k, v),
            }
        }
        let (orders, products) = if with_entries {
            (
                (1..=3).map(|k| (k, order(&mut rng))).collect(),
                (1..=2).map(|k| (k, product(&mut rng))).collect(),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        let txns = (0..txns)
            .map(|_| Txn {
                o1: slot(&mut rng, 5, order),
                p: slot(&mut rng, 3, product),
                o2: slot(&mut rng, 5, order),
            })
            .collect();
        Script {
            orders,
            products,
            txns,
        }
    }

    /// The transactions as a CHL list of records, each slot `(op, k, v)` with `op` `0` for
    /// nothing, `1` for a write and `2` for a removal.
    fn transactions(&self) -> String {
        fn slot<V: Copy>(s: &Slot<V>, zero: V, render: impl Fn(V) -> String) -> String {
            let (op, k, v) = match *s {
                Slot::Nothing => (0, 1, zero),
                Slot::Put(k, v) => (1, k, v),
                Slot::Remove(k) => (2, k, zero),
            };
            format!("(op={op}, k={k}, v={})", render(v))
        }
        let rows: Vec<String> = self
            .txns
            .iter()
            .map(|t| {
                format!(
                    "(o1={}, p={}, o2={})",
                    slot(&t.o1, (1, 0, 1), render_order),
                    slot(&t.p, (1, 1), render_product),
                    slot(&t.o2, (1, 0, 1), render_order)
                )
            })
            .collect();
        format!("[{}]", rows.join(", "))
    }

    /// A cell's initial value of `entries`.
    fn initial<V: Copy>(entries: &[(i64, V)], render: impl Fn(V) -> String) -> String {
        if entries.is_empty() {
            return "empty_map()".into();
        }
        let entries: Vec<String> = entries
            .iter()
            .map(|(k, v)| format!("({k}, {})", render(*v)))
            .collect();
        format!("box(map([{}]))", entries.join(", "))
    }

    /// `orders` after each transaction.
    fn orders_after_each(&self) -> Vec<std::collections::BTreeMap<i64, Order>> {
        let mut orders: std::collections::BTreeMap<i64, Order> =
            self.orders.iter().copied().collect();
        let mut out = Vec::new();
        for t in &self.txns {
            t.o1.apply(&mut orders);
            t.o2.apply(&mut orders);
            out.push(orders.clone());
        }
        out
    }
}

fn render_order((sku, qty, price): Order) -> String {
    format!("(sku={sku}, qty={qty}, price={price})")
}

fn render_product((price, category): Product) -> String {
    format!("(price={price}, category={category})")
}

/// A list of maps from `Int` to `Int` as a sink renders it.
fn render_maps(maps: &[std::collections::BTreeMap<i64, i64>]) -> String {
    let maps: Vec<String> = maps
        .iter()
        .map(|m| {
            // The sink omits keys precisely when they form the range 0..n.
            let entries: Vec<String> = if m.keys().copied().eq(0..m.len() as i64) {
                m.values().map(ToString::to_string).collect()
            } else {
                m.iter().map(|(k, v)| format!("{k}: {v}")).collect()
            };
            format!("[{}]", entries.join(", "))
        })
        .collect();
    format!("[{}]", maps.join(", "))
}

/// Only a map with keys 0..n omits them. Rendering keeps the values in key order.
#[test]
fn the_map_oracle_renders_empty_dense_and_sparse_maps_as_the_sink_does() {
    use std::collections::BTreeMap;
    let expected = render_maps(&[
        BTreeMap::new(),
        BTreeMap::from([(1, 1), (0, 4)]),
        BTreeMap::from([(2, 1), (0, 4)]),
    ]);
    assert_eq!(expected, "[[], [4, 1], [0: 4, 2: 1]]");
    check_sink(
        indoc! {r#"
            m: Cell(Map(Int, Int)) := empty_map()
            out = test_sink()
            for step in [0, 1, 2]:
                with begin():
                    if step == 1:
                        m[1] := 1
                        m[0] := 4
                    if step == 2:
                        m.remove(1)
                        m[2] := 1
                    out << m
        "#},
        &expected,
    );
}

/// The harness program for the view `definition` of type `ty`, with the script of `seed`.
fn harness_program(ty: &str, definition: &str, script: &Script) -> String {
    let orders = Script::initial(&script.orders, render_order);
    let products = Script::initial(&script.products, render_product);
    let transactions = script.transactions();
    let definition = definition.replace('\n', "\n    ");
    formatdoc! {r#"
        orders: Cell(Map(Int, {{sku: Int, qty: Int, price: Int}})) := {orders}
        products: Cell(Map(Int, {{price: Int, category: Int}})) := {products}
        out = test_sink()

        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        def category_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    0

        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        steps := 0
        for t in {transactions}:
            steps += 1
            with begin():
                if t.o1.op == 1:
                    orders[t.o1.k] := t.o1.v
                if t.o1.op == 2:
                    orders.remove(t.o1.k)
                if t.p.op == 1:
                    products[t.p.k] := t.p.v
                if t.p.op == 2:
                    products.remove(t.p.k)
                if t.o2.op == 1:
                    orders[t.o2.k] := t.o2.v
                if t.o2.op == 2:
                    orders.remove(t.o2.k)
                out << view()
    "#}
}

/// What `code` feeds `out`, rendered.
fn fed(code: &str) -> String {
    match crate::it::differential::run_compiled(code) {
        crate::it::differential::Compiled::Value(v) => v.to_string(),
        other => panic!("the program produced no value: {other}\n  program:\n{code}"),
    }
}

/// The script of the harness's `seed`: eight transactions, over cells that start empty for an
/// odd seed and with entries for an even one.
fn harness_script(seed: u64) -> Script {
    Script::new(seed, seed.is_multiple_of(2), 8)
}

/// The view `definition` materialized feeds what the plain function feeds, over the script of
/// `seed`.
fn check_harness(ty: &str, definition: &str, seed: u64) {
    let script = harness_script(seed);
    let code = harness_program(ty, definition, &script);
    let plain = fed(&code.replace("@Materialize\n", ""));
    let materialized = fed(&code);
    assert_eq!(materialized, plain, "program:\n{code}");
}

/// One case per rule, and three views that each compose at least three rules: a case whose view
/// composes only rules another case covers adds run time and no coverage. `min` stands for `max`,
/// a sum per key for a count per key, and a set of a source for a set of a filtered source.
#[rstest]
#[timeout(Duration::from_secs(240))]
#[case::filtered_sum("Int", "sum([o.qty for o in values(orders) if o.qty > 1])")]
#[case::per_key_sum(
    "Map(Int, Int)",
    "box([sum([o.qty for o in g]) for g in groupby(values(orders), \\o -> o.sku)])"
)]
#[case::per_key_filtered_sum(
    "Map(Int, Int)",
    "box([sum([o.qty * o.price for o in g if o.price > 2]) for g in groupby(values(orders), \\o -> o.sku)])"
)]
#[case::lookup_join("Int", "sum([o.qty * price_of(o.sku) for o in values(orders)])")]
#[case::per_group_min(
    "Map(Int, Int)",
    "box([min([o.price for o in g]) for g in groupby(values(orders), \\o -> o.sku)])"
)]
#[case::pointwise_collection(
    "Map(Int, Int)",
    "box([o.qty * 2 for o in values(orders) if o.qty > 1])"
)]
#[case::set_of_skus("Set(Int)", "box(set([o.sku for o in values(orders)]))")]
#[case::distinct_count("Int", "sum([1 for s in set([o.sku for o in values(orders)])])")]
#[case::distinct_count_per_group(
    "Map(Int, Int)",
    "box([sum([1 for c in set([o.price for o in g])]) for g in groupby(values(orders), \\o -> o.sku)])"
)]
#[case::equi_join_of_filtered_sides(
    "Int",
    "sum([sum([o.qty * p.price for p in values(products) if p.category == o.sku and p.price > 1]) for o in values(orders) if o.qty > 1])"
)]
#[case::groups_of_a_distinct_count_and_a_filtered_sum(
    "Map(Int, Int)",
    "box([sum([1 for c in set([o.price for o in g])]) + sum([o.qty for o in g if o.qty > 1]) for g in groupby(values(orders), \\o -> o.sku)])"
)]
#[case::distinct_count_of_a_filter_and_a_lookup_sum(
    "Int",
    "sum([1 for s in set([o.sku for o in values(orders) if o.qty > 1])]) + sum([o.qty * price_of(o.sku) for o in values(orders)])"
)]
fn harness(#[case] ty: &str, #[case] definition: &str, #[values(1, 2, 3, 4)] seed: u64) {
    check_harness(ty, definition, seed);
}

/// The script supplies an independent answer for both the plain and the maintained
/// group-by: for each SKU of an order with `qty > 1`, aggregate those orders' `field`.
#[rstest]
#[timeout(Duration::from_secs(240))]
#[case::sum("sum", "qty")]
#[case::min("min", "price")]
fn harness_groups_of_a_filtered_source(
    #[case] aggregate: &str,
    #[case] field: &str,
    #[values(1, 2, 3, 4)] seed: u64,
) {
    let script = harness_script(seed);
    let definition = format!(
        "box([{aggregate}([o.{field} for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> o.sku)])"
    );
    let code = harness_program("Map(Int, Int)", &definition, &script);
    let expected: Vec<_> = script
        .orders_after_each()
        .iter()
        .map(|orders| {
            let mut groups = std::collections::BTreeMap::<i64, i64>::new();
            for &(sku, qty, price) in orders.values().filter(|o| o.1 > 1) {
                let v = if field == "qty" { qty } else { price };
                groups
                    .entry(sku)
                    .and_modify(|g| {
                        *g = match aggregate {
                            "sum" => *g + v,
                            "min" => (*g).min(v),
                            _ => (*g).max(v),
                        }
                    })
                    .or_insert(v);
            }
            groups
        })
        .collect();
    check_view(&code, &render_maps(&expected));
}

// ---------------------------------------------------------------------------
// Compiler defects met by views, pinned on the smallest program that shows each
// ---------------------------------------------------------------------------

/// `n` order records as a CHL list literal.
fn order_records(n: usize) -> String {
    let records: Vec<String> = (0..n)
        .map(|i| format!("(sku={}, qty={}, price={})", i % 50, i % 7, i % 11))
        .collect();
    format!("[{}]", records.join(", "))
}

// PIN: a cell initialised with a list of 1,000 record literals takes about 107 s to compile in a
// release build, with or without a view.
#[test]
#[ignore = "compiles for about 107 s in a release build: a list literal of 1,000 records"]
fn pin_a_cell_of_a_thousand_record_literals_compiles_quickly() {
    let code = formatdoc! {"
        orders: Cell(List({{sku: Int, qty: Int, price: Int}})) := box({records})
        out = test_sink()
        with begin():
            out << sum([o.qty for o in values(orders)])
    ", records = order_records(1_000)};
    let start = std::time::Instant::now();
    fed(&code);
    assert!(
        start.elapsed() < Duration::from_secs(10),
        "compiled in {:?}",
        start.elapsed()
    );
}

// PIN: a `map([...])` literal of 1,000 pairs takes about 23 s to compile in a release build.
#[test]
#[ignore = "compiles for about 23 s in a release build, 76 s in a test build: a map literal of 1,000 pairs"]
fn pin_a_map_literal_of_a_thousand_pairs_compiles_quickly() {
    let pairs: Vec<String> = (0..1_000).map(|i| format!("({i}, {})", i % 7)).collect();
    let code = formatdoc! {"
        orders: Cell(Map(Int, Int)) := box(map([{pairs}]))
        out = test_sink()
        with begin():
            out << sum([q for q in values(orders)])
    ", pairs = pairs.join(", ")};
    let start = std::time::Instant::now();
    fed(&code);
    assert!(
        start.elapsed() < Duration::from_secs(10),
        "compiled in {:?}",
        start.elapsed()
    );
}

// PIN: a materialized lookup join whose looked-up cell is initialised from a comprehension fails
// operator conversion: the seed of the index is a list literal reaching op-conversion with no
// input.
#[test]
#[should_panic(expected = "list literal reached op-conversion without an input")]
fn pin_a_join_over_a_cell_initialised_from_a_comprehension() {
    check_view(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, qty: Int})) := box(map([(1, (sku=1, qty=2))]))
            products: Cell(Map(Int, {price: Int})) := box(map([(s, (price=s * 2)) for s in [1, 2]]))
            out = test_sink()

            def price_of(sku: Int) => Int requires Transaction:
                match products[sku]:
                    case Option::some(p):
                        p.price
                    case Option::none:
                        0

            @Materialize
            def view() => Int requires Transaction:
                sum([o.qty * price_of(o.sku) for o in values(orders)])

            with begin():
                products[1] := (price=5)
                out << view()
        "#},
        "[10]",
    );
}

/// A transaction that writes only `products` maintains a lookup sum by reading `orders` at
/// each position the index holds, inside the sum over the index group. That read is in the
/// transaction's footprint, so the transaction shares a store with `orders`. Separate top-level
/// transactions commit in an order the engine decides (`docs/chl-spec.md`, "8.5 Ordering and
/// concurrency"), so the view read is `0` or `10`.
#[test]
fn a_lookup_sum_written_by_separate_top_level_transactions() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        products: Cell(Map(Int, {price: Int})) := empty_map()
        out = test_sink()

        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        @Materialize
        def view() => Int requires Transaction:
            sum([o.qty * price_of(o.sku) for o in values(orders)])

        with begin():
            products[1] := (price=5)
        with begin():
            orders[1] := (sku=1, qty=2)
        with begin():
            out << view()
    "#};
    let fed = fed(code);
    assert!(fed == "[0]" || fed == "[10]", "{fed}");
}

/// Each group sees only the keys that survived the filter on the boxed source.
#[test]
fn a_group_by_over_a_boxed_filtered_cell() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, qty: Int})) := box(map([(1, (sku=1, qty=2)), (2, (sku=1, qty=1))]))
            out = test_sink()
            def view() => Map(Int, Int) requires Transaction:
                kept = box([o for o in values(orders) if o.qty > 1])
                box([sum([o.qty for o in g]) for g in groupby(values(kept), \o -> o.sku)])
            with begin():
                out << view()
        "#},
        "[[1: 2]]",
    );
}

// PIN: a cell initialised with a group-by over a map literal fails the post-lambda-elim check: the
// literal's copies in the group-by's types disagree. Over a `let`-bound literal it compiles.
#[test]
#[should_panic(expected = "post-lambda-elim produced an invalid tree")]
fn pin_a_cell_initialised_with_a_group_by_over_a_map_literal() {
    check_sink(
        indoc! {r#"
            m: Cell(Map(Int, Int)) := box([sum([o.price for o in g]) for g in groupby(values(box(map([(1, (sku=1, price=5)), (2, (sku=2, price=1))]))), \o -> o.sku)])
            out = test_sink()
            with begin():
                out << sum([g for g in values(m)])
        "#},
        "[6]",
    );
}

/// The nodes inside the transactions of `code` after inlining, where the splice has placed each
/// write's maintenance.
fn nodes_in_transactions_after_inline(code: &str) -> usize {
    fn count(e: &cambra::ccl::Expr) -> usize {
        let mut n = 1;
        e.walk_children(|c| n += count(c));
        n
    }
    fn go(e: &cambra::ccl::Expr) -> usize {
        if let cambra::ccl::TypedExprNode::Begin { body, .. } = &e.node {
            return count(body);
        }
        let mut n = 0;
        e.walk_children(|c| n += go(c));
        n
    }
    go(&compile_to(&LoadedProgram::test(code), Phase::Inline).expect("the program compiles"))
}

#[rstest]
#[case::group_sum(0)]
#[case::group_min(1)]
#[case::lookup_join(2)]
fn a_single_write_inlines_within_a_node_budget(#[case] view: usize) {
    let budget = maintenance_budget(view);
    let nodes = nodes_in_transactions_after_inline(&a_single_write_of(view));
    assert!(
        nodes <= budget,
        "a single maintained write inlines to {nodes} nodes, over its budget of {budget}"
    );
}

// PIN: a function that writes a cell cannot be bound inside a transaction, so the maintenance of
// several writes of one source in a transaction is copied at each write rather than bound once
// in the transaction and called. Lowering refuses the declaration in the block; a top-level
// function that writes is inlined at each call before the splice runs.
#[test]
#[should_panic(expected = "A declaration goes above the block")]
fn pin_a_function_bound_in_a_transaction_writes_a_cell() {
    check_sink(
        indoc! {r#"
            total: Cell(Int) := 0
            out = test_sink()
            with begin():
                def bump(n: Int):
                    total := total + n
                bump(1)
                bump(2)
                out << total
        "#},
        "[3]",
    );
}

/// A program over `orders` and `products` that declares `definition` as a view of type `ty` and
/// reads it in a transaction that writes both cells.
fn view_program(ty: &str, definition: &str) -> String {
    formatdoc! {r#"
        orders: Cell(Map(Int, {{sku: Int, qty: Int}})) := empty_map()
        products: Cell(Map(Int, {{price: Int, category: Int}})) := empty_map()

        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        def category_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    0

        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        with begin():
            orders[1] := (sku=1, qty=2)
            products[1] := (price=3, category=4)
            _ = view()
    "#}
}

/// The refusal of `definition` as a view of type `ty` over `orders` and `products`: its message
/// and the source text its span covers.
fn view_refusal(ty: &str, definition: &str) -> (String, String) {
    program_refusal(&view_program(ty, definition))
}

/// The one refusal of `code`: its message and the source text its span covers.
fn program_refusal(code: &str) -> (String, String) {
    use cambra::ccl::context::{CompileError, GlobalContext, compile_program};
    let mut ctx = GlobalContext::default();
    let program = LoadedProgram::test(code);
    let Err(errs) = compile_program(&mut ctx, &program) else {
        panic!("expected the view to be refused, but the program compiled");
    };
    let [CompileError::Unsupported { message, span, .. }] = errs.as_slice() else {
        panic!("expected one unsupported-program error, got {errs:?}");
    };
    assert_eq!(
        span.file,
        program.sources().root(),
        "{message}: the span is outside the program"
    );
    (message.clone(), code[span.start..span.end].to_string())
}

/// A refusal for a whole-cell scan names the read and points to the subterm that reads.
#[rstest]
#[case::max_over_a_whole_cell(
    "Int",
    "max([o.qty for o in values(orders)])",
    "computes `max` over one group, which a removal of the extreme value reads whole, again from \
     every entry of `orders` at each write",
    "[o.qty for o in values(orders)]"
)]
#[case::a_join(
    "Int",
    "sum([o.qty * p.price for o in values(orders) for p in values(products)])",
    "computes a value that each changed position evaluates over all of `products`, again from \
     every entry of `products` at each write",
    "[o.qty * p.price for o in values(orders) for p in values(products)]"
)]
#[case::a_partial_key_behind_a_filter(
    "Map(Int, Int)",
    "box([price_of(10 // o.qty) for o in values(orders) if o.qty > 0])",
    "a comprehension whose reads of `products` are not covered by indexes on total keys",
    "[price_of(10 // o.qty) for o in values(orders) if o.qty > 0]"
)]
fn a_refusal_names_the_subterm_and_its_read(
    #[case] ty: &str,
    #[case] definition: &str,
    #[case] message: &str,
    #[case] subterm: &str,
) {
    let (refusal, span) = view_refusal(ty, definition);
    assert!(refusal.contains(message), "{refusal}");
    assert_eq!(span, subterm);
}

/// A write of `orders` changes the view by `qty` times a sum over `rates`, which no write
/// changes. The maintenance evaluates that sum at each write, over every entry of `rates`, so the
/// view is refused although the change itself is additive.
#[test]
fn a_change_that_evaluates_an_aggregate_over_an_unwritten_cell_is_refused() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        rates: Cell(Map(Int, Int)) := empty_map()

        @Materialize
        def view() => Int requires Transaction:
            sum([o.qty * sum([r for r in values(rates)]) for o in values(orders)])

        with begin():
            orders[1] := (sku=1, qty=2)
            rates[1] := 2
            _ = view()
    "#};
    let (refusal, span) = program_refusal(code);
    assert!(
        refusal.contains(
            "computes a value that each changed position evaluates over all of `rates`, again \
             from every entry of `rates` at each write"
        ),
        "{refusal}"
    );
    assert_eq!(
        span,
        "[o.qty * sum([r for r in values(rates)]) for o in values(orders)]"
    );
}

// ---------------------------------------------------------------------------
// Re-entry: maintenance through a loop over an index group
// ---------------------------------------------------------------------------

/// The views a write of `products` reaches through lookups whose consumer is not linear: their
/// maintenance re-enters the removal and the insertion of each order an index holds for the
/// written product (`src/ccl/design/incremental.md`, "Re-entry").
const REENTERED_VIEWS: [(&str, &str); 4] = [
    (
        "Map(Int, Int)",
        "box([max([price_of(o.sku) for o in g]) for g in groupby(values(orders), \\o -> o.qty)])",
    ),
    (
        "Map(Int, Int)",
        "box([sum([o.qty * price_of(o.sku) for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \\o -> category_of(o.sku))])",
    ),
    (
        "Map(Int, Int)",
        "box([sum([o.qty for o in g]) for g in groupby(values(orders), \\o -> category_of(o.sku))])",
    ),
    (
        "Map(Int, Int)",
        "box([price_of(o.sku) for o in values(orders)])",
    ),
];

/// A program that reads the view `definition` of type `ty` after each of three transactions. Each
/// transaction writes one order and the product the order names. The third writes the first
/// transaction's product again, which re-enters the orders an index holds for that product.
fn reentry_program(ty: &str, definition: &str) -> String {
    formatdoc! {r#"
        orders: Cell(Map(Int, {{sku: Int, qty: Int}})) := empty_map()
        products: Cell(Map(Int, {{price: Int, category: Int}})) := empty_map()
        out = test_sink()

        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        def category_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    0

        @Materialize
        def view() => {ty} requires Transaction:
            {definition}

        for t in [(k=1, sku=1), (k=2, sku=0), (k=3, sku=1)]:
            with begin():
                orders[t.k] := (sku=t.sku, qty=t.k)
                products[t.sku] := (price=t.k, category=t.k)
                out << view()
    "#}
}

/// The third product write updates the prices of the first and third orders.
/// The three sums of prices are 1, 3 and 8.
#[test]
fn cambra_check_and_run_accept_a_map_of_lookups() {
    let (ty, definition) = REENTERED_VIEWS[3];
    let source = reentry_program(ty, definition)
        .replace("out = test_sink()", "out: Feed(Int)")
        .replace("out << view()", "out << sum(values(view()))");
    let program = formatdoc! {r#"
        import std::io::stdout
        import std::string
        {source}
        stdout::writeln(string::from_int(sum(out)))
    "#};
    let dir = std::env::temp_dir().join(format!("cambra-check-reentry-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("creating the directory");
    let file = dir.join("prices.cambra");
    std::fs::write(&file, program).expect("writing the program");
    for subcommand in [Some("check"), None] {
        let result = crate::it::cli::command()
            .args(subcommand)
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{subcommand:?}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        if subcommand.is_none() {
            assert_eq!(String::from_utf8_lossy(&result.stdout), "12\n");
        }
    }
}

/// A view whose maintenance re-enters the orders of a written product
/// follows each transaction. The expected values are computed by hand.
#[rstest]
#[case::a_filtered_join_grouped_by_a_looked_up_field(1, "[[], [2: 4], [2: 4, 3: 9]]")]
#[case::groups_keyed_through_a_lookup(2, "[[1: 1], [1: 1, 2: 2], [2: 2, 3: 4]]")]
#[case::a_stored_collection_of_lookups(3, "[[1: 1], [1: 1, 2: 2], [1: 3, 2: 2, 3: 3]]")]
fn a_reentered_view_follows_its_writes(#[case] view: usize, #[case] expected: &str) {
    let (ty, definition) = REENTERED_VIEWS[view];
    check_view(&reentry_program(ty, definition), expected);
}

/// Lowering the price of the more expensive product leaves the other order's price as the
/// maximum. Only the product changes, so the write reaches the order through the index.
#[test]
fn a_reentered_maximum_falls_to_the_next_price() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := box(map([(1, (sku=1, qty=2)), (2, (sku=2, qty=2))]))
        products: Cell(Map(Int, Int)) := box(map([(1, 9), (2, 5)]))
        out = test_sink()

        def price_of(sku: Int) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p
                case Option::none:
                    0

        @Materialize
        def view() => Map(Int, Int) requires Transaction:
            box([max([price_of(o.sku) for o in g]) for g in groupby(values(orders), \o -> o.qty)])

        with begin():
            products[1] := 3
            out << view()
    "#};
    check_view(code, "[[2: 5]]");
}

/// The maximum follows the price of an earlier order when the third write changes its product.
#[test]
#[ignore = "the grouped maximum takes over 60 s in a debug build"]
fn a_reentered_maximum_follows_its_writes() {
    let (ty, definition) = REENTERED_VIEWS[0];
    check_view(
        &reentry_program(ty, definition),
        "[[1: 1], [1: 1, 2: 2], [1: 3, 2: 2, 3: 3]]",
    );
}

/// The two keys of an order have distinct indexes. The last product write reaches the first
/// order through both indexes and the third through its SKU alone.
#[test]
fn a_reentered_sum_follows_lookups_at_two_keys() {
    check_view(
        &reentry_program(
            "Int",
            "sum([price_of(o.sku) + price_of(o.qty) for o in values(orders)])",
        ),
        "[2, 4, 11]",
    );
}

/// A write at the constant lookup key re-enters every order. A write at another key
/// re-enters none.
#[test]
fn a_view_filtered_by_a_lookup_at_a_constant_key() {
    check_view(
        &reentry_program(
            "Int",
            "sum([o.qty for o in values(orders) if o.qty > price_of(1)])",
        ),
        "[0, 2, 0]",
    );
}

/// The corresponding answer for each definition in REENTERED_VIEWS, recomputed directly
/// from the two maps after every transaction. A missing product has price and category zero.
fn reentered_answers(script: &Script, view: usize) -> String {
    use std::collections::BTreeMap;
    let mut products: BTreeMap<_, _> = script.products.iter().copied().collect();
    let mut answers = Vec::new();
    for (orders, txn) in script.orders_after_each().into_iter().zip(&script.txns) {
        txn.p.apply(&mut products);
        let mut result = BTreeMap::<i64, i64>::new();
        for (key, (sku, qty, _)) in orders {
            let (price, category) = products.get(&sku).copied().unwrap_or_default();
            match view {
                0 => {
                    let max = result.entry(qty).or_insert(price);
                    *max = (*max).max(price);
                }
                1 => {
                    if qty > 1 {
                        *result.entry(category).or_default() += qty * price;
                    }
                }
                2 => *result.entry(category).or_default() += qty,
                3 => {
                    result.insert(key, price);
                }
                _ => unreachable!(),
            }
        }
        answers.push(result);
    }
    render_maps(&answers)
}

/// Both forms of the view must agree with all eight independent answers.
/// Seeds 2 and 3 include a skipped write before a loop reads the same cell.
#[rstest]
#[case::groups_whose_members_look_up_a_written_cell(0)]
#[case::a_filtered_join_grouped_by_a_looked_up_field(1)]
#[case::groups_keyed_through_a_lookup(2)]
#[case::a_stored_collection_of_lookups(3)]
#[ignore = "debug runs can exceed 60 s and 4 GB"]
fn reentered_harness(#[case] view: usize, #[values(1, 2, 3, 4)] seed: u64) {
    let (ty, definition) = REENTERED_VIEWS[view];
    let script = harness_script(seed);
    check_view(
        &harness_program(ty, definition, &script),
        &reentered_answers(&script, view),
    );
}

/// A write of `products` inside the transaction is preceded by the loop that removes the orders
/// the index holds for the written key and followed by the loop that inserts them again.
#[test]
fn a_reentered_write_sits_between_its_removal_and_insertion_loops() {
    use cambra::ccl::TypedExprNode;
    use cambra::ccl::place::PlaceRoot;
    let (ty, definition) = REENTERED_VIEWS[3];
    let expr = compile_to(
        &LoadedProgram::test(view_program(ty, definition)),
        Phase::Inline,
    )
    .expect("the view's maintenance passes inference");
    #[derive(Debug, PartialEq)]
    enum Event {
        Loop(Vec<Event>),
        Write(String),
    }
    fn events(e: &cambra::ccl::Expr, out: &mut Vec<Event>) {
        match &e.node {
            TypedExprNode::For { .. } => {
                let mut inner = Vec::new();
                e.walk_children(|c| events(c, &mut inner));
                out.push(Event::Loop(inner));
                return;
            }
            TypedExprNode::MutWrite { place, .. } => {
                if let PlaceRoot::Binding(name) = &place.root {
                    out.push(Event::Write(name.base().to_string()));
                }
            }
            _ => {}
        }
        e.walk_children(|c| events(c, out));
    }
    let mut seen = Vec::new();
    events(&expr, &mut seen);
    let at = seen
        .iter()
        .position(|e| *e == Event::Write("products".into()))
        .expect("the transaction writes products");
    let writes_view = |e: &Event| matches!(e, Event::Loop(inner) if inner.contains(&Event::Write("view'0".into())));
    assert!(at > 0 && writes_view(&seen[at - 1]), "events: {seen:?}");
    assert!(
        seen.get(at + 1).is_some_and(writes_view),
        "events: {seen:?}"
    );
}

// PIN: The inferred type of the feed through `unwrap_or` mentions temporaries bound
// inside the grouped view.
#[test]
#[should_panic(expected = "Scope violation (compiler bug")]
fn pin_a_grouped_view_read_with_a_default() {
    check_sink(
        indoc! {r#"
            out = test_sink()
            orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
            @Materialize
            def sums() => Map(Int, Int) requires Transaction:
                box([sum([o.qty for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \o -> o.sku)])
            for q in [2, 4, 1, 3]:
                with begin():
                    orders[1] := (sku=1, qty=q)
                    out << sums()[1].unwrap_or(0)
        "#},
        "[2, 4, 0, 3]",
    );
}

/// A view read at a key inside a function that a transaction calls answers the entry after the
/// transaction's write.
#[test]
fn a_view_read_at_a_key_in_a_function() {
    check_sink(
        indoc! {r#"
            orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
            out = test_sink()

            @Materialize
            def view() => Map(Int, Int) requires Transaction:
                box([sum([o.qty for o in g]) for g in groupby(values(orders), \o -> o.sku)])

            def qty_of(sku: Int) => Int requires Transaction:
                match view()[sku]:
                    case Option::some(n):
                        n
                    case Option::none:
                        0

            for t in [(k=1, sku=1), (k=2, sku=1)]:
                with begin():
                    orders[t.k] := (sku=t.sku, qty=2)
                    out << qty_of(t.sku)
        "#},
        "[2, 4]",
    );
}

/// The distinct count per region derives. Its consumer needs the old entries of `active`,
/// which the view does not store. The refusal points to that consumer.
#[test]
fn the_storefront_names_the_consumer_of_an_unstored_group() {
    let code = indoc! {r#"
        orders: Cell(Map(String, {customer: String, items: List({sku: String, qty: Int}), status: String})) := empty_map()
        products: Cell(Map(String, {price: Int, category: String})) := empty_map()
        customers: Cell(Map(String, {region: String, tier: String})) := empty_map()

        def price_of(sku: String) => Int requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.price
                case Option::none:
                    0

        def category_of(sku: String) => String requires Transaction:
            match products[sku]:
                case Option::some(p):
                    p.category
                case Option::none:
                    ""

        def region_of(customer: String) => String requires Transaction:
            match customers[customer]:
                case Option::some(c):
                    c.region
                case Option::none:
                    ""

        @Materialize
        def storefront() => Map(String, {top: Int, active: Int}) requires Transaction:
            live = [o for o in values(orders) if o.status != "cancelled"]
            lines = [(region_of(o.customer), category_of(it.sku), it.qty * price_of(it.sku)) for o in live for it in o.items]
            rev = [sum([l.2 for l in g]) for g in groupby(lines, \l -> (l.0, l.1))]
            top = [max([t for t in g]) for g in groupby(rev, \t -> 0)]
            pairs = [(region_of(o.customer), o.customer) for o in live]
            active = [sum([1 for c in set([p.1 for p in g])]) for g in groupby(pairs, \p -> p.0)]
            box([(top=0, active=n) for n in active])

        with begin():
            customers["u1"] := (region="eu", tier="a")
            products["p"] := (price=3, category="toys")
            orders["o1"] := (customer="u1", items=box([(sku="p", qty=2)]), status="paid")
            _ = storefront()
    "#};
    let (refusal, span) = program_refusal(code);
    assert!(
        refusal.contains(
            "computes a comprehension over `active`, whose entries change in place, which reads \
             each changed entry's old value, and no hidden cell keeps `active`"
        ),
        "{refusal}"
    );
    assert_eq!(span, "[(top=0, active=n) for n in active]");
}

#[test]
#[should_panic(expected = "MapDomain expected a function tiling")]
fn pin_a_correlated_count_over_a_map_after_two_writes() {
    check_sink(
        indoc! {r#"
        orders: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        with begin():
            orders[3] := 8
            orders[7] := 9
            out << sum([sum([1 for _ in values(orders) if k == 1]) for k in [1, 2]])
    "#},
        "[2]",
    );
}

#[test]
#[should_panic(expected = "Product's inner side holds one collection per row")]
fn pin_a_correlated_sum_over_a_map_argument_in_a_transaction() {
    check_sink(
        indoc! {r#"
        orders: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        def groups(xs: Map(Int, Int)) => Int:
            sum([sum([k for _ in values(xs)]) for k in [1, 2]])
        for t in [3, 7]:
            with begin():
                orders[t] := t
                out << groups(orders)
    "#},
        "[3, 6]",
    );
}

#[test]
#[ignore = "over 60 s in debug; see the_storefront_definition_derives"]
fn the_materialized_storefront() {
    let code = STOREFRONT.replace("def storefront()", "@Materialize\ndef storefront()");
    check_sink(&code, STOREFRONT_RESULT);
}

fn regrouping_sales(query: &str, expected: &str) {
    let code = indoc! {r#"
        import std::string
        sales: Cell(Map(String, {region: String, category: String, amount: Int})) := empty_map()
        out = test_sink()
        def top() => Map(String, Int) requires Transaction:
            lines = [(o.region, o.category, o.amount) for o in values(sales)]
            rows = [(max([l.0 for l in g]), sum([l.2 for l in g])) for g in groupby(lines, \l -> (l.0, l.1))]
            box([max([r.1 for r in g]) for g in groupby(rows, \r -> r.0)])
        for id in ["p", "q"]:
            with begin():
                sales[id] := (region="eu", category="books", amount=5)
                out << QUERY
    "#};
    check_sink(&code.replace("QUERY", query), expected);
}

// PIN: the sink's inferred type contains a transaction-local read.
#[test]
#[should_panic(expected = "Scope violation (compiler bug")]
fn pin_regrouping_sales_in_a_stream_of_writes() {
    regrouping_sales(r#"top()["eu"].unwrap_or(0)"#, "[5, 10]");
}

// PIN: with a string sink the same projection reaches planning, where
// the new group domain reads the transaction pair out of scope.
#[test]
#[should_panic(expected = "reads a binder no term binder around it binds")]
fn pin_regrouping_sales_with_a_string_sink() {
    regrouping_sales(
        r#"string::from_int(top()["eu"].unwrap_or(0))"#,
        r#"["5", "10"]"#,
    );
}

fn two_line_orders(query: &str, expected: &str) {
    let code = indoc! {r#"
        sales: Cell(Map(String, {region: String, category: String, amount: Int, category2: String, amount2: Int})) := empty_map()
        out = test_sink()

        @Materialize
        def joined() => Map(String, {region: String, category: String, amount: Int, category2: String, amount2: Int}) requires Transaction:
            box([o for o in values(sales) if o.amount > 0])

        def report(region: String) => Int requires Transaction:
            live = [o for o in values(joined()) if o.region == region]
            items = [(o.category, o.amount) if i == 0 else (o.category2, o.amount2) for o in live for i in [0, 1] if i == 0 or o.category2 != ""]
            totals = [sum([it.1 for it in g]) for g in groupby(items, \it -> it.0)]
            n = sum([1 for o in live])
            0 if n == 0 else max(totals)

        for id in ["o", "p"]:
            with begin():
                sales[id] := (region="eu", category="books", amount=5, category2="toys", amount2=4)
                out << QUERY
    "#};
    check_sink(&code.replace("QUERY", query), expected);
}

// PIN: lambda elimination loses the type of the region.
#[test]
#[should_panic(expected = "Type mismatch for type of __pair.0")]
fn pin_two_line_orders_in_one_region() {
    two_line_orders(r#"report("eu")"#, "[5, 10]");
}

// PIN: with both calls, the row lacks the product of order and line positions.
#[test]
#[should_panic(expected = "no collection in the enclosing row has domain")]
fn pin_two_line_orders_in_two_regions() {
    two_line_orders(r#"(report("eu"), report("us"))"#, "[(5, 0), (10, 0)]");
}

#[test]
fn two_grouped_maps_in_one_result() {
    check_view(
        indoc! {r#"
        stock: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        @Materialize
        def report() => {totals: Map(Int, Int), counts: Map(Int, Int)} requires Transaction:
            xs = values(stock)
            totals = [sum([x for x in g]) for g in groupby(xs, \x -> x)]
            counts = [sum([1 for _ in g]) for g in groupby(xs, \x -> x)]
            (totals=box(totals), counts=box(counts))
        for t in [(k=1, q=3), (k=2, q=3), (k=1, q=2)]:
            with begin():
                stock[t.k] := t.q
                out << report()
    "#},
        "[(counts: [3: 1], totals: [3: 3]), (counts: [3: 2], totals: [3: 6]), (counts: [2: 1, 3: 1], totals: [2: 2, 3: 3])]",
    );
}

#[test]
fn moving_a_customer_reenters_their_distinct_count() {
    check_view(
        indoc! {r#"
        orders: Cell(Map(Int, {customer: Int})) := empty_map()
        customers: Cell(Map(Int, {region: Int})) := empty_map()
        out = test_sink()
        def region_of(customer: Int) => Int requires Transaction:
            match customers[customer]:
                case Option::some(c):
                    c.region
                case Option::none:
                    0
        @Materialize
        def view() => Map(Int, Int) requires Transaction:
            pairs = [(region_of(o.customer), o.customer) for o in values(orders)]
            box([sum([1 for c in set([p.1 for p in g])]) for g in groupby(pairs, \p -> p.0)])
        for t in [1, 2]:
            with begin():
                orders[t] := (customer=1)
                customers[1] := (region=t)
                out << view()
    "#},
        "[[1: 1], [2: 1]]",
    );
}

const GROUPED_SUMS: &str = indoc! {r#"
        orders: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        @Materialize
        def totals() => Map(Int, Int) requires Transaction:
            rows = [sum([x for x in g]) for g in groupby(values(orders), \x -> x)]
            box([sum([1 for _ in g]) for g in groupby(rows, \r -> r)])
        for t in [(k=1, q=1), (k=2, q=1), (k=3, q=2), (k=1, q=3)]:
            with begin():
                orders[t.k] := t.q
                out << totals()
    "#};

const GROUPED_COUNTS: &str = "[[1: 1], [2: 1], [2: 2], [1: 1, 2: 1, 3: 1]]";

#[test]
fn a_grouping_of_grouped_sums() {
    check_view(GROUPED_SUMS, GROUPED_COUNTS);
}

#[test]
fn the_folds_of_a_group_share_its_members() {
    check_view(
        indoc! {r#"
        stock: Cell(Map(Int, Int)) := empty_map()
        out = test_sink()
        @Materialize
        def report() => Map(Int, {Int, Int}) requires Transaction:
            box([(max([x for x in g]), sum([x for x in g])) for g in groupby(values(stock), \x -> x)])
        for t in [(k=1, q=3), (k=2, q=3), (k=1, q=2)]:
            with begin():
                stock[t.k] := t.q
                out << report()
    "#},
        "[[3: (_0: 3, _1: 3)], [3: (_0: 3, _1: 6)], [2: (_0: 2, _1: 2), 3: (_0: 3, _1: 3)]]",
    );
}

const MAXIMUM_OF_SUMS: &str = indoc! {r#"
        orders: Cell(Map(Int, {Int, Int, Int})) := empty_map()
        out = test_sink()
        @Materialize
        def report() => Map(Int, Int) requires Transaction:
            lines = values(orders)
            rows = [(max([l.0 for l in g]), sum([l.2 for l in g])) for g in groupby(lines, \l -> (l.0, l.1))]
            box([max([r.1 for r in g]) for g in groupby(rows, \r -> r.0)])
        with begin():
            orders[1] := (1, 1, 3)
            out << report()
    "#};

#[test]
fn a_maximum_over_sums_by_pair() {
    check_view(MAXIMUM_OF_SUMS, "[[1: 3]]");
}

#[test]
fn a_nested_grouping_writes_both_layers() {
    use cambra::ccl::TypedExprNode;
    fn count(e: &cambra::ccl::Expr) -> usize {
        let mut n = usize::from(matches!(e.node, TypedExprNode::MutDecl { .. }));
        e.walk_children(|child| n += count(child));
        n
    }
    let program = LoadedProgram::test(
        MAXIMUM_OF_SUMS
            .replace("out = test_sink()", "")
            .replace("out <<", "_ ="),
    );
    let inlined = compile_to(&program, Phase::Inline).expect("the grouping derives");
    // Besides the source, each level keeps members, a count, and its result.
    assert_eq!(count(&inlined), 7);
}
#[test]
fn a_removal_changes_each_fold_of_the_group() {
    check_view(
        indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 2), (2, 2)]))
        out = test_sink()
        @Materialize
        def report() => Map(Int, {Int, Int}) requires Transaction:
            box([(max([x for x in g]), sum([x for x in g])) for g in groupby(values(stock), \x -> x)])
        with begin():
            stock.remove(1)
            out << report()
    "#},
        "[[2: (_0: 2, _1: 2)]]",
    );
}

#[test]
fn a_dependent_generator_computes_a_grouped_sum() {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {customer: Int, items: List({sku: Int, qty: Int}), status: Int})) := empty_map()
        products: Cell(Map(Int, Int)) := box(map([(2, 3)]))
        out = test_sink()
        def price(s: Int) => Int requires Transaction:
            match products[s]:
                case Option::some(n):
                    n
                case Option::none:
                    0
        @Materialize
        def totals() => Map(Int, Int) requires Transaction:
            live = [o for o in values(orders) if o.status != 0]
            lines = [(o.customer, it.qty * price(it.sku)) for o in live for it in o.items]
            box([sum([l.1 for l in g]) for g in groupby(lines, \l -> l.0)])
        with begin():
            orders[1] := (customer=1, items=box([(sku=2, qty=2), (sku=2, qty=3)]), status=1)
            out << totals()
    "#};
    check_sink(code, "[[1: 15]]");
}

/// Each transaction changes a customer, a product and an order. The expected result
/// groups the live orders from scratch.
fn storefront_script(seed: u64) -> (String, String) {
    use std::collections::{BTreeMap, BTreeSet};
    let mut rng = Rng(seed);
    let mut orders = BTreeMap::new();
    let mut customers = BTreeMap::new();
    let mut products = BTreeMap::new();
    let (definition, _) = STOREFRONT.split_once("with begin():").unwrap();
    let mut code = definition.replace("def storefront()", "@Materialize\ndef storefront()");
    if seed.is_multiple_of(2) {
        orders.insert(1, (1, 1, 2, "paid"));
        products.insert(1, ("toys", 3));
        customers.insert(1, "eu");
        for value in [
            r#"box(map([("o1", (customer="u1", items=box([(sku="p1", qty=2)]), status="paid"))]))"#,
            r#"box(map([("p1", (price=3, category="toys"))]))"#,
            r#"box(map([("u1", (region="eu", tier="a"))]))"#,
        ] {
            code = code.replacen("empty_map()", value, 1);
        }
    }
    let mut steps = Vec::new();
    let mut expected = Vec::new();
    for step in 0..8 {
        let customer = rng.range(1, 2);
        let product = rng.range(1, 2);
        let order = rng.range(1, 3);
        let price = rng.range(1, 7);
        let qty = rng.range(1, 4);
        let category = if rng.range(0, 1) == 0 {
            "toys"
        } else {
            "books"
        };
        let region = if rng.range(0, 1) == 0 { "eu" } else { "us" };
        let status = if step == 4 { "cancelled" } else { "paid" };
        let remove = step == 6;
        customers.insert(customer, region);
        products.insert(product, (category, price));
        if remove {
            orders.remove(&order);
        } else {
            orders.insert(order, (customer, product, qty, status));
        }
        steps.push(format!(r#"(o="o{order}", c="u{customer}", p="p{product}", price={price}, qty={qty}, category="{category}", region="{region}", status="{status}", op={})"#, i32::from(remove)));
        let mut buyers = BTreeMap::new();
        let mut sales = BTreeMap::new();
        for &(c, p, q, s) in orders.values() {
            if s == "cancelled" {
                continue;
            }
            let r = customers[&c];
            buyers.entry(r).or_insert_with(BTreeSet::new).insert(c);
            let (cat, unit) = products[&p];
            *sales.entry((r, cat)).or_insert(0) += unit * q;
        }
        let mut top = BTreeMap::new();
        for ((r, _), amount) in sales {
            let n = top.entry(r).or_insert(amount);
            *n = amount.max(*n);
        }
        let active = buyers
            .iter()
            .map(|(r, cs)| format!("{r:?}: {}", cs.len()))
            .collect::<Vec<_>>()
            .join(", ");
        let top = top
            .iter()
            .map(|(r, v)| format!("{r:?}: {v}"))
            .collect::<Vec<_>>()
            .join(", ");
        expected.push(format!("(active: [{active}], top: [{top}])"));
    }
    let steps = steps.join(", ");
    code.push_str(&formatdoc! {r#"
        steps := 0
        for t in [{steps}]:
            steps += 1
            with begin():
                customers[t.c] := (region=t.region, tier="a")
                products[t.p] := (price=t.price, category=t.category)
                if t.op == 1:
                    orders.remove(t.o)
                else:
                    orders[t.o] := (customer=t.c, items=box([(sku=t.p, qty=t.qty)]), status=t.status)
                out << storefront()
    "#});
    (code, format!("[{}]", expected.join(", ")))
}

#[rstest]
#[ignore = "over 60 s in debug; see storefront_script_typechecks"]
fn storefront_harness(#[values(1, 2, 3, 4)] seed: u64) {
    let (code, expected) = storefront_script(seed);
    check_view(&code, &expected);
}

#[test]
fn the_storefront_definition_derives() {
    let (definition, _) = STOREFRONT.split_once("with begin():").unwrap();
    let definition = definition
        .replace("out = test_sink()", "")
        .replace("def storefront()", "@Materialize\ndef storefront()");
    let input = formatdoc! {r#"
        {definition}
        with begin():
            customers["u1"] := (region="eu", tier="a")
            _ = storefront()
    "#};
    compile_to(&LoadedProgram::test(input), Phase::Inline).expect("the storefront derives");
}

#[test]
fn two_specializations_read_one_view() {
    check_view(
        indoc! {r#"
        out = test_sink()
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        @Materialize
        def sums() => Map(Int, Int) requires Transaction:
            box([sum([o.qty for o in g]) for g in groupby(values(orders), \o -> o.sku)])
        def qty_of(k: Int) => Int requires Transaction:
            match sums()[k]:
                case Option::some(n): n
                case Option::none: 0
        for q in [2, 4, 1, 3]:
            with begin():
                orders[1] := (sku=1, qty=q)
                _ = sums()
                out << qty_of(1)
    "#},
        "[2, 4, 1, 3]",
    );
}

#[rstest]
fn storefront_script_typechecks(#[values(1, 2, 3, 4)] seed: u64) {
    let (code, _) = storefront_script(seed);
    let input = code
        .replace("out = test_sink()", "")
        .replace("out << storefront()", "_ = storefront()");
    compile_to(&LoadedProgram::test(input), Phase::Infer).expect("the updates typecheck");
}

/// The original body explains its source read. An explicit source read
/// stays an obligation when the residual reads only the result map.
#[rstest]
#[case::inferred("", true)]
#[case::written(", ReadCell(orders)", false)]
fn a_helper_selects_one_entry_of_the_residual(#[case] clause: &str, #[case] source_point: bool) {
    let code = indoc! {r#"
        orders: Cell(Map(Int, {sku: Int, qty: Int})) := empty_map()
        total: Cell(Int) := 0
        @Materialize
        def sums() => Map(Int, Int) requires TransactionCLAUSE:
            box([sum([o.qty for o in g]) for g in groupby([o for o in values(orders) if o.qty > 1], \o -> o.sku)])
        def qty_of(k: Int) => Int requires Transaction:
            match sums()[k]:
                case Option::some(n): n
                case Option::none: 0
        for q in [2, 4, 1, 3]:
            with begin():
                orders[1] := (sku=1, qty=q)
                total += qty_of(1)
    "#}.replace("CLAUSE",clause);
    check_view(
        &format!("{code}out = test_sink()\nout << history(total)\n"),
        "[(): [1: 2, 2: 6, 3: 6, 4: 9]]",
    );
    let code = format!("{code}history(total)\n");
    let points = planned_point_reads(&code);
    let plans = planned_entry_accesses(&code);
    for (root, expected) in [
        ("orders", source_point.then_some((1, 0))),
        ("sums'count", Some((0, 2))),
        ("sums'0", Some((1, 2))),
    ] {
        let got = planned_observations(plans[0].as_ref(), "reads", root);
        assert_eq!(got, expected);
        assert_eq!(points[0].iter().any(|n| n == root), expected.is_some());
    }
}

/// Request a reading only after the writer and the ordered history loop have drained. A
/// concurrent request could observe any prefix, including the seed.
#[rstest]
#[case::named_source("default", "0", "with begin(Audit):\n    orders[1] := 5", 5, 1)]
#[case::same_realm("", "0", "with begin():\n    orders[1] := 12", 12, 1)]
#[case::zero_duration(
    "Audit",
    "time::minutes(1-1)",
    "with begin():\n    orders[1] := 3",
    3,
    1
)]
#[case::aborted(
    "Audit",
    "0",
    "for x in [1,2,3]:\n    try:\n        with begin():\n            orders[x] := x\n            if x == 2:\n                raise x\n    except Int:\n        pass",
    4,
    3
)]
#[case::empty("Audit", "0", "", 4, 0)]
#[case::committed(
    "Audit",
    "0",
    "for x in [1,2,3]:\n    with begin():\n        orders[x] := x",
    6,
    3
)]
#[case::coalesced(
    "Audit",
    "0",
    "with begin():\n    orders[1] := 3\n    orders[1] := 8\n    orders[2] := 5",
    13,
    1
)]
#[case::dynamic(
    "Audit",
    "0",
    "with begin():
    for n in [1,2,3,1]:
        orders[n] := n",
    6,
    1
)]
#[case::empty_replacement(
    "Audit",
    "0",
    "with begin():
    orders := empty_map()",
    0,
    1
)]
#[case::overlap(
    "Audit",
    "0",
    "with begin():
    orders := box(map([(1,9),(3,4)]))",
    13,
    1
)]
#[case::remove_reinsert(
    "Audit",
    "0",
    "with begin():
    orders.remove(1)
    orders[1] := 17",
    17,
    1
)]
#[case::two_writers(
    "Audit",
    "0",
    "with begin():
    orders[1] := 7
with begin():
    orders[2] := 12",
    19,
    2
)]
#[case::removed("Audit", "0", "with begin():\n    orders.remove(1)", 0, 1)]
#[case::replaced("Audit", "0", "with begin():\n    orders := box(map([(9,5)]))", 5, 1)]
#[case::elapsed(
    "Audit",
    "time::milliseconds(1)",
    "with begin():\n    orders[1] := 10",
    10,
    1
)]
fn deferred_read_reports_one_applied_position(
    #[case] realm: &str,
    #[case] delay: &str,
    #[case] writes: &str,
    #[case] total: i64,
    #[case] version: u64,
) {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::{BaseType, Type};
    use cambra::interpreter::{Extent, Predicate, TestDataSource, Tile, Value};
    let mut code = indoc! {"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        orders: Cell(Map(Int,Int)) := box(map([(1,4)]))
        @Materialize(realm=Audit,delay=0)
        def total() => Int requires Transaction:
            sum(values(orders))
        WRITES
        replies: Feed(_)
        for req in source1():
            with begin(Audit):
                replies << (total() + req, source_version(total))
        replies
    "}
    .replace("WRITES", writes);
    if realm == "default" {
        code = code
            .replace("Cell(Map(Int,Int))", "Cell(Map(Int,Int), Audit)")
            .replace("requires Transaction:", "requires Transaction(Audit):")
            .replace("realm=Audit,", "")
            .replace(
                "with begin(Audit):\n        replies",
                "with begin():\n        replies",
            );
    } else if realm.is_empty() {
        code = code
            .replace("realm=Audit,", "")
            .replace("begin(Audit)", "begin()");
    }
    if delay != "0" {
        code = format!(
            "import std::time\n{}",
            code.replace("delay=0", &format!("delay={delay}"))
        );
    }
    let mut ctx = GlobalContext::default();
    let requests = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(requests.clone());
    let loaded = LoadedProgram::test(&code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut run = crate::it::serving::ProgramRunner::new(compiled);
    run.run();
    if delay == "time::milliseconds(1)" {
        std::thread::sleep(Duration::from_millis(5));
        run.run();
    }
    {
        let mut send = requests.write().unwrap();
        send.add_data(&[(Value::UInt(0), Value::int(0))]);
        send.set_yield_predicate(Predicate::True);
    }
    let mut result = run.run();
    result.compact();
    let Tile::DataFunction { codomain, .. } = &result else {
        panic!("missing reply {result:?}")
    };
    assert_eq!(codomain.len(), 1);
    let Value::Record(row) = codomain.index_at(0) else {
        panic!("expected one (total,version) pair")
    };
    assert_eq!(row["_0"], Value::int(total));
    assert_eq!(row["_1"], Value::UInt(version));
}

#[rstest]
#[case::two_sources(
    "sum(values(orders)) + sum(values(other))",
    "one directly read map cell"
)]
#[case::no_source("1", "one directly read map cell")]
#[case::helper("sum(values(orders)) + subtotals()", "including inside helpers")]
fn deferred_sources_share_a_prefix_or_are_refused(#[case] body: &str, #[case] expected: &str) {
    let code = indoc! {"
        orders: Cell(Map(Int,Int)) := empty_map()
        other: Cell(Map(Int,Int)) := empty_map()
        def subtotals() => Int requires Transaction:
            sum(values(other))
        @Materialize(delay=0)
        def total() => Int requires Transaction:
            BODY
        result: Cell(Int) := 0
        with begin():
            result := total()
        await_final(result)
    "}
    .replace("BODY", body);
    check_compile_error(&code, expected);
}

#[test]
fn deferred_refuses_feedback_to_the_source_store() {
    let code = indoc! {"
        orders: Cell(Map(Int,Int)) := empty_map()
        @Materialize(delay=0)
        def total() => Int requires Transaction:
            sum(values(orders))
        with begin():
            orders[0] := total()
        await_final(orders)
    "};
    check_compile_error(code, "own store");
}

/// The first commit in the source realm touches only a disjoint logical store, so
/// the first installed position is 2. Every subsequent writer increments the same
/// value. Its value at each source position is independent
/// of the order the source chose. One fresh reading races one fresh update on each poll.
#[test]
fn deferred_read_while_consuming_is_atomic_and_monotone() {
    use cambra::ccl::context::{CompileResultExt, GlobalContext, compile_program};
    use cambra::ccl::{BaseType, Type};
    use cambra::interpreter::{Extent, Predicate, TestDataSource, Tile, Value};
    let code = indoc! {"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        orders: Cell(Map(Int,Int)) := box(map([(1,4)]))
        @Materialize(realm=Audit,delay=0)
        def total() => Int requires Transaction:
            sum(values(orders))
        other: Cell(Int) := 0
        for x in source3():
            with begin():
                other += x
        for x in source1():
            with begin():
                orders[1] := orders[1].unwrap_or(0) + x
        replies: Feed(_)
        for req in source2():
            with begin(Audit):
                replies << (total() + req,source_version(total))
        replies
    "};
    let mut ctx = GlobalContext::default();
    let input =
        |name| TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
    let writes = input("source1");
    let requests = input("source2");
    let independent = input("source3");
    ctx.register_source(independent.clone());
    ctx.register_source(writes.clone());
    ctx.register_source(requests.clone());
    let loaded = LoadedProgram::test(code);
    let compiled = compile_program(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut run = crate::it::serving::ProgramRunner::new(compiled);
    {
        let mut first = independent.write().unwrap();
        first.add_data(&[(Value::UInt(0), Value::int(1))]);
        first.set_yield_predicate(Predicate::True);
    }
    run.run();
    let mut previous = 0;
    for i in 0..=8 {
        for (input, value) in [(&writes, 1), (&requests, 0)] {
            let mut input = input.write().unwrap();
            if i < 8 || value == 0 {
                input.add_data(&[(Value::UInt(i), Value::int(value))]);
            }
            input.set_yield_predicate(if i < 8 {
                Predicate::at_or_below(Value::UInt(i))
            } else {
                Predicate::True
            });
        }
        let mut result = run.run();
        result.compact();
        let Tile::DataFunction { codomain, .. } = &result else {
            panic!("missing reply {result:?}")
        };
        assert_eq!(codomain.len(), i as usize + 1);
        let Value::Record(row) = codomain.index_at(i as usize) else {
            panic!("expected one answer")
        };
        let Value::UInt(tick) = row["_1"] else {
            panic!("expected a source position")
        };
        assert_ne!(tick, 1);
        assert!((previous..=9.min(i + 2)).contains(&tick));
        assert_eq!(row["_0"], Value::int(4 + tick.saturating_sub(1) as i64));
        previous = tick;
    }
    assert_eq!(previous, 9);
}

#[test]
fn deferred_maintenance_preserves_blind_source_edits() {
    let code = indoc! {"
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        orders: Cell(Map(Int,Int)) := empty_map()
        @Materialize(realm=Audit,delay=0)
        def total() => Int requires Transaction:
            sum(values(orders))
        with begin():
            orders[1] := 8
        result: Cell(Int,Audit) := 0
        with begin(Audit):
            result := total()
        await_final(result)
    "};
    let plans = planned_entry_accesses(code);
    let points = planned_point_reads(code);
    assert_eq!(
        planned_observations(plans[0].as_ref(), "reads", "orders"),
        Some((0, 0))
    );
    assert_eq!(
        planned_observations(plans[1].as_ref(), "reads", "$mirror:total"),
        Some((0, 2))
    );
    assert_eq!(
        planned_observations(plans[1].as_ref(), "writes", "$mirror:total"),
        Some((0, 0))
    );
    assert_eq!(points[1], ["$mirror:total"]);
    assert_eq!(
        planned_map_entries(plans[0].as_ref(), "writes", "orders"),
        Some(1)
    );
}

#[rstest]
#[case::reader("Transaction", "begin()", "total()", "requires `Transaction(Audit)`")]
#[case::source(
    "Transaction(Audit)",
    "begin(Audit)",
    "total()",
    "must name its source realm"
)]
#[case::ordinary_cell(
    "Transaction",
    "begin(Audit)",
    "source_version(orders)",
    "names a deferred view"
)]
fn deferred_checks_the_source_and_target_realms(
    #[case] requires: &str,
    #[case] begin: &str,
    #[case] read: &str,
    #[case] reason: &str,
) {
    let code = formatdoc! {"
        import std::txn
        type Audit = {{}}
        instance txn::Realm(Audit)
        orders: Cell(Map(Int,Int)) := empty_map()
        @Materialize(realm=Audit,delay=0)
        def total() => Int requires {requires}:
            sum(values(orders))
        with {begin}:
            _ = {read}
        await_final(orders)
    "};
    check_compile_error(&code, reason);
}

#[test]
fn deferred_check_names_the_declared_view_and_source() {
    let dir = crate::it::cli::ScratchDir::new();
    let path = dir.write(
        "evidence.cambra",
        indoc! {"
        import std::io::stdout
        import std::string
        import std::time
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        orders: Cell(Map(Int, Int)) := box(map([(1, 4), (2, 7)]))
        @Materialize(realm=Audit, delay=time::milliseconds(1))
        def total() => Int requires Transaction:
            sum(values(orders))
        amount = with begin(Audit):
            total()
        stdout::writeln(string::from_int(amount))
    "},
    );
    for (mode, expected) in [
        (
            Some("check"),
            "module evidence\nrun, since it maintains view `total` from `orders`\n",
        ),
        (None, "11\n"),
    ] {
        let output = crate::it::cli::command()
            .args(mode)
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
    }
}

/// Supply a private view binding as the last loop's source. A surface form for this
/// operation is undecided. The bindings, loops and sink go through the normal compiler.
fn change_program(code: &str) -> LoadedProgram {
    use cambra::chl_parser::ast::{Expr as Ast, Stmt};
    let mut program = LoadedProgram::test(code);
    let stmt = program.root_mut().body.last_mut().unwrap();
    let Stmt::For { iter, .. } = &mut stmt.node else {
        panic!("the final loop consumes the changes")
    };
    let Ast::Name(name) = &mut iter.node else {
        panic!("the loop names a view")
    };
    *name = cambra::ccl::materialize::changes_name(name);
    program
}

fn check_changes(code: &str, expected: &str) {
    use crate::it::differential::{Compiled, run_loaded};
    match run_loaded(&change_program(code)) {
        Compiled::Value(v) => assert_eq!(v.to_string(), expected, "{code}"),
        other => panic!("{other}\n{code}"),
    }
}

#[test]
fn change_feed_coalesces_writes_at_the_stored_result() {
    check_changes(
        indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(1, 3)]))
        out = test_sink()
        @Materialize
        def doubled() => Map(Int, Int) requires Transaction:
            box([q * 2 for q in values(stock) if q > 1])
        with begin():
            stock[1] := 4
            stock[1] := 6
            stock[2] := 1
            stock[3] := 2
        for batch in doubled:
            for change in batch:
                out << change
    "#},
        "[(_0: 1, _1: 1): (key: 1, new: Option::some(12), old: Option::some(6)), (_0: 1, _1: 3): (key: 3, new: Option::some(4), old: Option::none(()))]",
    );
}

#[test]
fn change_feed_suppresses_empty_aborted_and_reversed_edits() {
    check_changes(
        indoc! {r#"
        stock: Cell(Map(Int,Int)) := box(map([(1, 3)]))
        out = test_sink()
        @Materialize
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock) if q > 1])
        steps := 0
        for step in [1,2,3,4,5]:
            steps += 1
            try:
                with begin():
                    if step == 1:
                        stock[1] := 4
                        stock[1] := 3
                    if step == 2:
                        stock[2] := 2
                        stock.remove(2)
                    if step == 3:
                        stock[1] := 5
                        raise 3
                    if step == 4:
                        stock[1] := 3
                    if step == 5:
                        stock[1] := 1
            except Int:
                pass
        for batch in doubled:
            for change in batch:
                out << change
    "#},
        "[(_0: 5, _1: 1): (key: 1, new: Option::none(()), old: Option::some(6))]",
    );
}

#[test]
fn change_feed_replacing_with_an_empty_map_emits_all_removals() {
    check_changes(
        indoc! {r#"
        stock: Cell(Map(Int,Int)) := box(map([(1, 1),(2, 2),(3, 3)]))
        out = test_sink()
        @Materialize
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock)])
        with begin():
            stock := empty_map()
        for batch in doubled:
            for change in batch:
                out << change
    "#},
        "[(_0: 1, _1: 1): (key: 1, new: Option::none(()), old: Option::some(2)), (_0: 1, _1: 2): (key: 2, new: Option::none(()), old: Option::some(4)), (_0: 1, _1: 3): (key: 3, new: Option::none(()), old: Option::some(6))]",
    );
}

/// A nonempty literal replacement fails even without subscribing. The direct
/// function computes 24, but lambda elimination loses the map's original domain
/// in the materialized version.
#[test]
#[should_panic(
    expected = "post-lambda-elim produced an invalid tree: [Type mismatch for collection domain"
)]
fn change_feed_pin_a_nonempty_replacement_before_subscribing() {
    let code = indoc! {"
        stock: Cell(Map(Int,Int)) := box(map([(1,1),(2,2),(3,3)]))
        out = test_sink()
        @Materialize
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock)])
        with begin():
            stock := box(map([(2,4),(3,3),(4,5)]))
            out << sum(values(doubled()))
    "};
    check_sink(&code.replace("@Materialize\n", ""), "[24]");
    check_sink(code, "[24]");
}

/// One point at a time, apply only the observed transitions and compare with the
/// original function run directly after the same edit. Neither stream is closed
/// until every intermediate state has been checked.
#[rstest]
#[case::immediate("@Materialize", 2)]
#[case::deferred("@Materialize(realm=Audit,delay=0)", 1)]
fn change_feed_reconstructs_each_live_result(#[case] decorator: &str, #[case] first_tick: u64) {
    use crate::it::hot_reload::run_to_idle;
    use cambra::ccl::context::GlobalContext;
    use cambra::ccl::{BaseType, FieldKey, Type, V_NONE, V_SOME};
    use cambra::interpreter::{Extent, Predicate, TestDataSource, Value};
    use cambra::live_program::{LiveProgram, MAIN_BRANCH};
    let code = formatdoc! {"
        import std::txn
        type Audit = {{}}
        instance txn::Realm(Audit)
        stock: Cell(Map(Int,Int)) := empty_map()
        out = test_sink()
        {decorator}
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock) if q > 1])
        other: Cell(Int) := 0
        for x in source2():
            with begin():
                other += x
        for q in source1():
            with begin():
                stock[1] := q
        for batch in doubled:
            for change in batch:
                out << change
    "};
    let plain = code
        .split("for batch")
        .next()
        .unwrap()
        .replace(decorator, "")
        + "        out << doubled()\n";
    let start = |loaded: &LoadedProgram| {
        let mut ctx = GlobalContext::default();
        let input = TestDataSource::new(
            "source1",
            Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        ctx.register_source(input.clone());
        // Advance only the source realm before the first edit. The immediate
        // observer sees tick 2, the deferred one sees its target's tick 1.
        let other = TestDataSource::new(
            "source2",
            Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        ctx.register_source(other.clone());
        let out = ctx.register_test_sink("out");
        let mut live = LiveProgram::start(&mut ctx, loaded).unwrap();
        {
            let mut other = other.write().unwrap();
            other.add_data(&[(Value::UInt(0), Value::int(1))]);
            other.set_yield_predicate(Predicate::True);
        }
        run_to_idle(&mut live, 1);
        (ctx, input, out, live)
    };
    let loaded = change_program(&code);
    let (mut ctx, writes, out, mut live) = start(&loaded);
    let (_plain_ctx, source, results, mut direct) = start(&LoadedProgram::test(&plain));
    let option = |v: Option<Value>| Value::Union {
        tag: FieldKey::Name(if v.is_some() { V_SOME } else { V_NONE }),
        inner: Box::new(v.unwrap_or(Value::Unit)),
    };
    let mut previous = None;
    let mut count = 0;
    for (i, q) in [3, 5, 5, 1, 0, 9].into_iter().enumerate() {
        for input in [&writes, &source] {
            let mut input = input.write().unwrap();
            input.add_data(&[(Value::UInt(i as u64), Value::int(q))]);
            input.set_yield_predicate(Predicate::at_or_below(Value::UInt(i as u64)));
        }
        run_to_idle(&mut live, 1);
        run_to_idle(&mut direct, 1);
        let plain = results.written_so_far().unwrap();
        let snapshot = &plain.as_function()[i].output;
        let next = snapshot
            .as_function()
            .first()
            .map(|entry| entry.output.clone());
        let written = out.written_so_far().unwrap();
        let changes = written.as_function();
        if previous != next {
            let change = &changes[count];
            let Value::Record(pair) = &change.input else {
                panic!("expected a pair of keys")
            };
            let Value::UInt(tick) = pair["_0"] else {
                panic!("expected a commit position")
            };
            assert_eq!(tick, first_tick + i as u64);
            assert_eq!(pair["_1"], Value::int(1));
            let Value::Record(row) = &change.output else {
                panic!("expected a transition record")
            };
            assert_eq!(row["key"], Value::int(1));
            assert_eq!(row["old"], option(previous));
            assert_eq!(row["new"], option(next.clone()));
            previous = next;
            count += 1;
        }
        assert_eq!(changes.len(), count);
        if i == 1 {
            live.reload(&mut ctx, MAIN_BRANCH, &loaded).unwrap();
            run_to_idle(&mut live, 1);
            assert_eq!(out.written_so_far().unwrap(), written);
        }
    }
    writes.write().unwrap().set_yield_predicate(Predicate::True);
    run_to_idle(&mut live, 1);
    assert_eq!(out.value().unwrap().as_function().len(), 4);
}

#[test]
fn change_feed_nested_loops_over_an_ordinary_map_history() {
    check_sink(
        indoc! {"
        stock: Cell(Map(Int,Int)) := empty_map()
        out = test_sink()
        with begin():
            stock[1] := 4
        for batch in history(stock):
            for change in batch:
                out << change
    "},
        "[(_0: 1, _1: 1): 4]",
    );
}

#[test]
fn change_feed_no_subscriber_creates_no_observation() {
    let code = indoc! {"
        stock: Cell(Map(Int,Int)) := empty_map()
        @Materialize
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock)])
        x = with begin():
            stock[1] := 3
            doubled()
        x
    "};
    let program = LoadedProgram::test(code);
    let rewritten = compile_to(&program, Phase::Transact).expect("compiled the unsubscribed map");
    let text = symbolic(&rewritten);
    assert!(!text.contains("map_transitions"), "{text}");
    assert!(!text.contains("view_changes"), "{text}");
}

#[test]
fn change_feed_an_unwritten_map_has_no_seed_batch() {
    check_changes(
        indoc! {"
        stock: Cell(Map(Int,Int)) := box(map([(1,3)]))
        out = test_sink()
        @Materialize
        def doubled() => Map(Int,Int) requires Transaction:
            box([q * 2 for q in values(stock)])
        for batch in doubled:
            for change in batch:
                out << change
    "},
        "[]",
    );
}
