//! Generated pairs: every type-compatible (skeleton, filler) program, run through both the
//! compiler, as a dispatched run, and the differential interpreter.
//!
//! A compiler defect is often one feature inside another: a collection under a feed, a
//! record holding a collection, a comprehension inside a loop. So the unit here is a
//! **position** and what fills it, rather than a random term: a skeleton is a whole program
//! with one hole, a filler is an expression that can sit in it, and the grid is every pair
//! whose types agree.
//!
//! The grid is enumerated rather than sampled, so a run is deterministic.
//! `every_filler_and_binder_is_reached` holds the tables to generating at least one cell per
//! filler, per skeleton and per skeleton binder.
//!
//! Two checks run per program:
//!
//! - a compiler panic, including a failed assertion or phase-boundary check, is a bug by
//!   construction, whatever the program;
//! - a disagreement between compiler and interpreter is a wrong answer.
//!
//! Outcomes are classified by mechanism: any `CompileError` is a rejection, whether its message
//! states a gap or reports a compiler bug, and so is the planner's refusal of the dispatched run. A
//! sink the compiled program could not read counts as a panic. Two dispatched runs, at morsels of
//! one row and of every row, that answer differently are an outcome of their own, compared with no
//! interpreted value. An interpreter refusal is a gap in the differential interpreter, except where
//! `docs/chl-spec.md` leaves the program's value undefined: there the refusal is the answer, and
//! the compiler's is not compared. [`UNDEFINED`] names those cells.
//!
//! Two tests run the grid:
//!
//! - `grid_agrees` runs every cell at one morsel size and fails on any outcome other than
//!   agreement, except at the cells [`UNDEFINED`] lists and the cells [`BROKEN`] lists, which it
//!   holds to the outcome kind each entry records. A fix that makes a cell agree removes its
//!   entry, and a change that makes it fail another way updates its kind.
//! - `full_grid` is ignored by default. It runs every cell at one row and at all rows per morsel,
//!   reports failures grouped by cause with counts and samples, and lists the [`UNDEFINED`] cells
//!   apart:
//!   `cargo test -p cambra --lib generated_pairs::full_grid -- --ignored --nocapture`.

use crate::it::differential;
use crate::it::panic_message;
use crate::it::quiet_panics;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use chl_interp::Value;
use differential::{Compiled, Dispatched, dispatch, run_dispatched, run_interpreted};
use indoc::indoc;
use panic_message::panic_message;

/// The cells known not to agree, each as a skeleton, the rest of the cell's name, which is the
/// filler with the binders it reads (`binder_filtered_comp[i]`), naming the cell
/// `skeleton/filler[binders]`, and the cell's [`Outcome::kind`]. `grid_agrees` holds every cell
/// outside this list and [`UNDEFINED`] to agreement and every cell here to its kind, so a fix
/// that makes one agree removes it, and a cell that starts failing another way fails the grid.
const BROKEN: &[(&str, &str, &str)] = &[
    ("groups3_source", "dup_union", "CompilerRejects"),
    ("groups3_source", "union", "CompilerRejects"),
    ("loop_source_in_loop", "dup_union", "CompilerRejects"),
    ("loop_source_in_loop", "union", "CompilerRejects"),
    ("nested3_mut_source", "dup_union", "CompilerRejects"),
    ("nested3_mut_source", "generator_coll", "CompilerRejects"),
    ("nested3_mut_source", "map_arrow", "InterpreterGap"),
    ("nested3_mut_source", "map_lit", "InterpreterGap"),
    ("nested3_mut_source", "union", "CompilerRejects"),
    ("nested_mut_source", "dup_union", "CompilerRejects"),
    ("nested_mut_source", "generator_coll", "CompilerRejects"),
    ("nested_mut_source", "map_arrow", "InterpreterGap"),
    ("nested_mut_source", "map_lit", "InterpreterGap"),
    ("nested_mut_source", "union", "CompilerRejects"),
    ("record_in_list", "comp_sum", "CompilerRejects"),
    ("record_in_list", "filtered_sum", "CompilerRejects"),
    ("record_in_list", "generator_max", "CompilerRejects"),
    ("record_in_list", "groupby_sum", "CompilerRejects"),
    ("record_in_list", "max_lit", "CompilerRejects"),
    ("record_in_list", "nested_comp_sum", "CompilerRejects"),
    ("record_in_list", "record_proj", "CompilerRejects"),
    ("record_in_list", "rows_sum", "CompilerRejects"),
    ("record_in_list", "sum_lit", "CompilerRejects"),
    ("record_in_list", "sum_of_empty", "CompilerRejects"),
    ("record_in_list", "ternary", "CompilerRejects"),
    ("record_in_list", "union_sum", "CompilerRejects"),
    ("terminal_read", "terminal_in_agg[pool]", "CompilerRejects"),
    (
        "terminal_read_after_guard",
        "terminal_in_agg[pool]",
        "CompilerRejects",
    ),
    ("txn_if", "generator_max", "CompilerRejects"),
    ("txn_raise", "generator_max", "CompilerRejects"),
    ("txn_raise_before", "generator_max", "CompilerRejects"),
    ("txn_raise_standalone", "generator_max", "CompilerRejects"),
    ("txn_raise_then_block", "generator_max", "CompilerRejects"),
    ("txn_reply", "generator_max", "CompilerRejects"),
    ("txn_value", "generator_max", "CompilerRejects"),
    ("txn_value_standalone", "generator_max", "CompilerRejects"),
    ("txn_value_then_block", "generator_max", "CompilerRejects"),
    ("txn_write_rhs", "generator_max", "CompilerRejects"),
];

/// The outcome kind [`BROKEN`] records for `cell`, if it lists the cell.
fn broken_kind(cell: &str) -> Option<&'static str> {
    BROKEN
        .iter()
        .find(|(skeleton, filler, _)| cell == format!("{skeleton}/{filler}"))
        .map(|(_, _, kind)| *kind)
}

/// Cells whose program has no defined value under `docs/chl-spec.md`, each with the rule that
/// leaves it undefined. The interpreter's refusal is the answer, so a cell here agrees when the
/// interpreter refuses, whatever the compiler does
/// (`undefined_cells_are_refused_by_the_interpreter`).
const UNDEFINED: &[(&str, &str)] = &[
    (
        "max_arg/all_filtered",
        "`max` of an empty collection is not defined (`docs/chl-spec.md`, \"7.1 Aggregates\")",
    ),
    (
        "mut_write_rhs/binder_floordiv_left[acc]",
        "`acc` is 0 when `100 // acc` first reads it, and division by zero is not defined \
         (`docs/chl-spec.md`, \"3. Expression semantics\")",
    ),
];

/// Whether `cell` is one of the [`UNDEFINED`] cells.
fn is_undefined(cell: &str) -> bool {
    UNDEFINED.iter().any(|(c, _)| *c == cell)
}

/// The types a hole can want and a filler can produce.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    Int,
    Bool,
    Str,
    /// A collection of integers.
    IntColl,
    /// A record with fields `a` and `b`, both integers.
    Rec,
    /// A collection of those records.
    RecColl,
    /// A record with an integer field `a` and a record field `n` of integers `c` and `d`.
    NestedRec,
    /// A collection of strings.
    StrColl,
    /// A tagged value, `some` or `none`.
    Variant,
    /// A record with a collection field `xs` and an integer field `n`.
    RecWithColl,
    /// A collection of integer collections, whose rows may differ in domain.
    Rows,
    /// A function from an integer to an integer.
    IntFn,
    /// A transactional mutable variable. Nothing evaluates to one, so it names what a binder
    /// denotes and never what a hole wants or a filler produces; `no_hole_wants_a_store`
    /// holds that.
    TxnStore,
}

struct Skeleton {
    name: &'static str,
    hole: Ty,
    /// The binders in scope at the hole, outermost first: a name and what it holds.
    ///
    /// A filler that reads an enclosing binder is how a correlated shape arises, and a grid
    /// of closed fillers cannot reach one. Two binders is the case where a hole sits under
    /// two nested constructs and names both, which no pair of one-binder skeletons covers:
    /// the outer binder has to survive the inner construct's own abstraction. The skeleton
    /// says what the hole may read; the filler says what it needs.
    scope: &'static [(&'static str, Ty)],
    /// A whole program with `{}` where the filler goes.
    body: &'static str,
}

struct Filler {
    name: &'static str,
    ty: Ty,
    /// The binders this expression reads: `needs[0]` is the `{b}` in `expr`, `needs[1]` the
    /// `{c}`. Each is bound to a distinct skeleton binder holding that type, in every way
    /// the scope allows.
    needs: &'static [Ty],
    /// Declarations the expression needs, placed above the program.
    decls: &'static str,
    expr: &'static str,
}

/// One program's outcome.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Outcome {
    Agrees,
    /// The two sides computed different values. Carries both values rendered, and the
    /// [`difference_signature`] the report groups by.
    Disagrees {
        values: String,
        signature: String,
    },
    /// The compiler panicked, including a failed assertion or phase-boundary check, or the
    /// program completed with a sink that could not state a value.
    CompilerPanics(String),
    /// The compiler answered a `CompileError`, whether it states a gap or reports a compiler
    /// bug, or the planner refused the dispatched run.
    CompilerRejects(String),
    /// The interpreter does not cover the program. Carries the interpreter's reason and the
    /// value the compiler produced, which the report shows beside the reason.
    InterpreterGap(String, String),
    /// The interpreter itself crashed, which is a defect in the differential interpreter rather
    /// than in the compiler. Named separately so it can never be read as a compiler finding.
    InterpreterPanics(String),
    /// The compiled program did not complete, so its sink holds a partial value.
    DidNotFinish,
    /// The dispatched runs at morsels of one row and of every row answered differently. Carries
    /// both answers rendered.
    MorselsDisagree(String),
}

impl Outcome {
    /// Every kind [`Self::kind`] answers.
    const KINDS: [&'static str; 8] = [
        "Agrees",
        "Disagrees",
        "CompilerPanics",
        "CompilerRejects",
        "InterpreterGap",
        "InterpreterPanics",
        "DidNotFinish",
        "MorselsDisagree",
    ];

    /// The outcome without its detail, for tallying.
    fn kind(&self) -> &'static str {
        match self {
            Outcome::Agrees => "Agrees",
            Outcome::Disagrees { .. } => "Disagrees",
            Outcome::CompilerPanics(_) => "CompilerPanics",
            Outcome::CompilerRejects(_) => "CompilerRejects",
            Outcome::InterpreterGap(..) => "InterpreterGap",
            Outcome::InterpreterPanics(_) => "InterpreterPanics",
            Outcome::DidNotFinish => "DidNotFinish",
            Outcome::MorselsDisagree(_) => "MorselsDisagree",
        }
    }

    fn detail(&self) -> &str {
        match self {
            Outcome::Agrees | Outcome::DidNotFinish => "",
            Outcome::Disagrees { values: d, .. }
            | Outcome::CompilerPanics(d)
            | Outcome::CompilerRejects(d)
            | Outcome::InterpreterGap(d, _)
            | Outcome::InterpreterPanics(d)
            | Outcome::MorselsDisagree(d) => d,
        }
    }
}

// A table, one case per line: the file is read to see what is covered and edited to widen
// it, and rustfmt spreads each case over seven lines.
#[rustfmt::skip]
fn skeletons() -> Vec<Skeleton> {
    vec![
        Skeleton { name: "feed", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "feed_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << {}
        "#}},
        // A filter on a `let` the loop body binds, so the guard is not the loop body itself.
        Skeleton { name: "loop_let_filter", hole: Ty::Bool, scope: &[("i", Ty::Int), ("n", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                n = i * 10
                if {}:
                    out << n
        "#}},
        Skeleton { name: "comp_element", hole: Ty::Int, scope: &[("q", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([{} for q in [1, 2, 3]])
        "#}},
        Skeleton { name: "comp_element_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << sum([{} for q in [1, 2, 3]])
        "#}},
        // The element beside a filter, which keeps `q = 1` so a partial arm still sits off-path.
        Skeleton { name: "comp_element_filtered", hole: Ty::Int, scope: &[("q", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([{} for q in [1, 2, 3] if q < 3])
        "#}},
        Skeleton { name: "comp_source", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([q * 2 for q in {}])
        "#}},
        Skeleton { name: "comp_filter", hole: Ty::Bool, scope: &[("q", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([q for q in [1, 2, 3] if {}])
        "#}},
        Skeleton { name: "loop_source", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            for q in {}:
                out << q
        "#}},
        // A collection built from a loop binder, as a comprehension's source and as a nested
        // loop's.
        Skeleton { name: "comp_source_in_loop", hole: Ty::IntColl, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << sum([q * 2 for q in {}])
        "#}},
        Skeleton { name: "loop_source_in_loop", hole: Ty::IntColl, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                for q in {}:
                    out << q
        "#}},
        Skeleton { name: "record_field", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            r = (a={}, b=2)
            out << r.a + r.b
        "#}},
        Skeleton { name: "record_collection_field", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            r = (xs={}, n=1)
            out << sum(r.xs) + r.n
        "#}},
        Skeleton { name: "record_in_list", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([r.a for r in [(a={}, b=1)]])
        "#}},
        Skeleton { name: "tuple_component", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            t = ({}, 2)
            out << t.0 + t.1
        "#}},
        Skeleton { name: "tuple_extreme", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << min([(x + {}, "b") for x in [1, 2]]).0 + max([(x, "a") for x in [1, 2]]).0
        "#}},
        Skeleton { name: "tuple_extreme_per_group", hole: Ty::Int, scope: &[("v", Ty::Int)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4], \x -> x // 2)
            out = test_sink()
            out << sum([min([(v + {}, "a") for v in grp]).0 for _ -> grp in g])
        "#}},
        Skeleton { name: "nominal_operator_operand", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type Money = Int
            instance Addable(Money, Money):
                Output = Money
                def add(x, other):
                    Money::new(x.extract() + other.extract())
            instance Subtractable(Money, Money):
                Output = Money
                def sub(x, other):
                    Money::new(x.extract() - other.extract())

            out = test_sink()
            out << (Money::new({}) + Money::new(1) - Money::new(2)).extract()
        "#}},
        Skeleton { name: "nominal_operator_accumulator", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            type Money = Int
            instance Addable(Money, Money):
                Output = Money
                def add(x, other):
                    Money::new(x.extract() + other.extract())

            t := Money::new(0)
            for x in [1, 2, 3]:
                t += Money::new({})
            out = test_sink()
            out << t.extract()
        "#}},
        Skeleton { name: "nominal_key_guard", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            type Money = Int
            instance Equatable(Money, Money)
            instance Orderable(Money, Money)

            out = test_sink()
            out << sum([x for x in [1, 2, 3] if Money::new(x) < Money::new({})])
        "#}},
        Skeleton { name: "nominal_key_groupby", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            type Money = Int
            instance Equatable(Money, Money)
            instance Orderable(Money, Money)

            g = groupby([1, 2, 3, 4], \x -> Money::new(x + {}))
            out = test_sink()
            out << sum([max(grp) for _ -> grp in g])
        "#}},
        Skeleton { name: "nominal_key_join", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            type Money = Int
            instance Equatable(Money, Money)
            instance Orderable(Money, Money)

            xs = [Money::new(x + {}) for x in [1, 2, 3]]
            ys = [Money::new(y) for y in [2, 3, 4]]
            out = test_sink()
            out << sum([a.extract() for a in xs for b in ys if a == b])
        "#}},
        Skeleton { name: "nominal_extreme", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            type Money = Int
            instance Equatable(Money, Money)
            instance Orderable(Money, Money)

            out = test_sink()
            out << max([Money::new(x + {}) for x in [1, 2]]).extract()
        "#}},
        Skeleton { name: "trait_function_argument", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type Box = Int
            trait Area(S):
                def area(s: S) => Int
            instance Area(Box):
                def area(s):
                    s.extract() * 2

            out = test_sink()
            out << summon(Area(_))::area(Box::new({}))
        "#}},
        Skeleton { name: "trait_instance_body", hole: Ty::Int, scope: &[("n", Ty::Int)], body: indoc! {r#"
            type Box = Int
            trait Area(S):
                def area(s: S, k: Int) => Int
            instance Area(Box):
                def area(s, n):
                    {}

            out = test_sink()
            out << summon(Area(_))::area(Box::new(1), 5)
        "#}},
        Skeleton { name: "trait_instance_chain", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type Box = Int
            type One(T) = T
            trait Area(S):
                def area(s: S) => Int
            instance Area(Box):
                def area(s):
                    s.extract()
            instance forall (T) Area(One(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::area(s.extract()) + 1

            out = test_sink()
            out << summon(Area(_))::area(One::new(One::new(Box::new({}))))
        "#}},
        Skeleton { name: "trait_function_value", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type Box = Int
            type Pair = {Int, Int}
            trait Area(S):
                def area(s: S) => Int
            instance Area(Box):
                def area(s):
                    s.extract() * 2
            instance Area(Pair):
                def area(s):
                    s.extract().0 * s.extract().1
            f = summon(Area(_))::area

            out = test_sink()
            out << f(Box::new({})) + f(Pair::new((3, 4)))
        "#}},
        Skeleton { name: "trait_generic_use", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type Box = Int
            type Two(T) = {T, T}
            trait Area(S):
                def area(s: S) => Int
            instance Area(Box):
                def area(s):
                    s.extract()
            instance forall (T) Area(Two(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::area(s.extract().0) + summon(Area(_))::area(s.extract().1)
            def total(s):
                summon(Area(_))::area(s)

            out = test_sink()
            out << total(Two::new((Box::new({}), Box::new(1))))
        "#}},
        Skeleton { name: "function_arg", hole: Ty::Int, scope: &[], body: indoc! {r#"
            def fn_under_test(n):
                n + 1

            out = test_sink()
            out << fn_under_test({})
        "#}},
        Skeleton { name: "function_body", hole: Ty::Int, scope: &[("n", Ty::Int)], body: indoc! {r#"
            def fn_under_test(n):
                {}

            out = test_sink()
            out << fn_under_test(3)
        "#}},
        Skeleton { name: "lambda_body", hole: Ty::Int, scope: &[("e", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([s for s in g]) for _ -> g in groupby([1, 1, 2], \e -> {})])
        "#}},
        Skeleton { name: "aggregate_arg", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum({})
        "#}},
        Skeleton { name: "max_arg", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << max({})
        "#}},
        Skeleton { name: "binop_operand", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << ({}) + 1
        "#}},
        Skeleton { name: "match_arm", hole: Ty::Int, scope: &[("v", Ty::Int)], body: indoc! {r#"
            scrut = `some(7)
            picked = match scrut:
                case `some(v):
                    {}
                case `none:
                    0
            out = test_sink()
            out << picked
        "#}},
        Skeleton { name: "ternary_branch", hole: Ty::Int, scope: &[("n", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            n = 5
            out << ({} if n > 3 else 0)
        "#}},
        // The store is in scope as well as the iteration: a filler reading it makes an
        // in-context read before the write (`docs/chl-spec.md`, "8.3 Reads"), and the reply
        // after the write reads its own write.
        Skeleton { name: "txn_write_rhs", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    pool := {}
                    out << pool
        "#}},
        // A guard reading the store decides on the in-context value the write replaces.
        Skeleton { name: "txn_guard", hole: Ty::Bool, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    if {}:
                        pool := pool - r
                        out << pool
        "#}},
        Skeleton { name: "txn_reply", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    pool := pool - r
                    out << {}
        "#}},
        // A block in value position hands its value to the code after it, one value per item:
        // the path that writes nothing commits its reads and has a value too.
        Skeleton { name: "txn_value", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                left = with begin():
                    if r > 1:
                        pool := pool - r
                    {}
                out << left
        "#}},
        Skeleton { name: "txn_value_standalone", hole: Ty::Int, scope: &[("pool", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            x = with begin():
                pool := pool - 1
                {}
            out << x
        "#}},
        Skeleton { name: "txn_raise", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                got = try:
                        with begin():
                            pool := pool - {}
                            out << pool
                            if r > 1:
                                raise r
                        0
                    except Int as e:
                        e
                out << got
        "#}},
        Skeleton { name: "txn_raise_standalone", hole: Ty::Int, scope: &[("pool", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            got = try:
                    with begin():
                        pool := pool - 1
                        raise {}
                    0
                except Int as e:
                    e
            out << got
            out << await_final(pool)
        "#}},
        Skeleton { name: "txn_if", hole: Ty::Int, scope: &[("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            misses: Mut(Int, Txn) := 0
            for r in [1, 2, 3]:
                y = {}
                if y > 2:
                    with begin():
                        pool := pool - y
                        out << pool
                else:
                    with begin():
                        misses := misses + 1
            out << await_final(pool)
            out << await_final(misses)
        "#}},
        Skeleton { name: "txn_if_standalone", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            x = {}
            if x > 2:
                with begin():
                    pool := pool - x
            out << await_final(pool)
        "#}},
        Skeleton { name: "txn_raise_before", hole: Ty::Int, scope: &[("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2, 3]:
                try:
                    if r == 2:
                        raise r
                    y = {}
                    with begin():
                        pool := pool - y
                except Int as e:
                    out << e
            out << await_final(pool)
        "#}},
        Skeleton { name: "txn_value_then_block", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            log: Mut(Int, Txn) := 0
            for r in [1, 2, 3]:
                v = with begin():
                    pool := pool - r
                    {}
                if v > 2:
                    with begin():
                        log := log + v
            out << await_final(log)
        "#}},
        Skeleton { name: "txn_raise_then_block", hole: Ty::Int, scope: &[("pool", Ty::Int), ("r", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            log: Mut(Int, Txn) := 0
            for r in [1, 2, 3]:
                try:
                    with begin():
                        pool := pool - r
                        if {} > 2:
                            raise r
                    with begin():
                        log := log + r
                except Int:
                    pass
            out << await_final(log)
        "#}},
        Skeleton { name: "mut_init", hole: Ty::Int, scope: &[], body: indoc! {r#"
            acc := {}
            for i in [1, 2]:
                acc := acc + i
            out = test_sink()
            out << acc
        "#}},
        Skeleton { name: "mut_write_rhs", hole: Ty::Int, scope: &[("acc", Ty::Int), ("i", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                acc := acc + {}
            out = test_sink()
            out << acc
        "#}},
        Skeleton { name: "keyed_write_value", hole: Ty::Int, scope: &[("k", Ty::Str)], body: indoc! {r#"
            m: Mut(Map(String, Int)) := map([("a", 1)])
            for k in ["b"]:
                m[k] := {}
            out = test_sink()
            out << sum([v for _ -> v in m])
        "#}},
        Skeleton { name: "generator_yield", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            def gen_under_test(xs):
                for x in xs:
                    yield {}

            out = test_sink()
            out << max(gen_under_test([1, 2, 3]))
        "#}},
        Skeleton { name: "defer_feed", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            ch: Feed(_)
            for i in [1, 2]:
                ch << {}
            out = test_sink()
            out << sum(ch)
        "#}},
        // A `def` feeding a feed place declared outside it feeds from each call site naming it.
        Skeleton { name: "def_feed_called_twice", hole: Ty::Int, scope: &[("y", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            def feed_under_test(y, out: Feed(_)):
                out << {}
            feed_under_test(1, &out)
            feed_under_test(2, &out)
        "#}},
        Skeleton { name: "def_feed_through_a_def", hole: Ty::Int, scope: &[("y", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            def feed_under_test(y, out: Feed(_)):
                out << {}
            def caller(z, out: Feed(_)):
                feed_under_test(z, &out)
            out << 0
            caller(1, &out)
        "#}},
        // A `def` never called feeds from nowhere.
        Skeleton { name: "def_feed_never_called", hole: Ty::Int, scope: &[("y", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            def feed_under_test(y, out: Feed(_)):
                out << {}
            out << 0
        "#}},
        Skeleton { name: "two_feed_sites", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << {}
            for j in [10, 20]:
                out << j
        "#}},
        // Feeds a collection rather than folding it first. The compiled sink holds the
        // elements and the interpreter one contribution holding the collection, and
        // `the_comparison_discriminates` holds that disagreement: a grid with no
        // disagreement at all would not say whether the comparison can see one.
        Skeleton { name: "feed_collection", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "record_coll_source", hole: Ty::RecColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([r.a for r in {}])
        "#}},
        Skeleton { name: "groupby_source", hole: Ty::RecColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([r.a for r in g]) for _ -> g in groupby({}, \e -> e.b)])
        "#}},
        Skeleton { name: "record_feed", hole: Ty::Rec, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "record_feed_in_loop", hole: Ty::Rec, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << {}
        "#}},
        Skeleton { name: "record_projected", hole: Ty::Rec, scope: &[], body: indoc! {r#"
            out = test_sink()
            r = {}
            out << r.a + r.b
        "#}},
        // A record beside a literal built from the binder, as one arm of a conditional.
        Skeleton { name: "record_branch", hole: Ty::Rec, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                out << ({} if i > 1 else (a=i, b=i))
        "#}},
        Skeleton { name: "nested_record_feed", hole: Ty::NestedRec, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        // A nested record beside another of the same type: one arm of a conditional, of a
        // concatenation and of a conditional write, where the other arm is a literal built from
        // the binder.
        Skeleton { name: "nested_record_branch", hole: Ty::NestedRec, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                out << ({} if i > 1 else (a=i, n=(c=i, d=0)))
        "#}},
        Skeleton { name: "nested_record_comp_union", hole: Ty::NestedRec, scope: &[("x", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << [{} for x in [1, 2]] ++ [(a=y, n=(c=y, d=2)) for y in [5, 6]]
        "#}},
        Skeleton { name: "nested_record_mut_branch", hole: Ty::NestedRec, scope: &[("i", Ty::Int)], body: indoc! {r#"
            p := (a=0, n=(c=0, d=0))
            for i in [1, 2, 3]:
                if i > 1:
                    p := {}
                else:
                    p := (a=i, n=(c=i, d=i))
            out = test_sink()
            out << p
        "#}},
        Skeleton { name: "mut_reads_itself", hole: Ty::Int, scope: &[("acc", Ty::Int)], body: indoc! {r#"
            acc := 1
            for i in [1, 2]:
                acc := {}
            out = test_sink()
            out << acc
        "#}},
        // A record binder.
        Skeleton { name: "rec_comp_element", hole: Ty::Int, scope: &[("r", Ty::Rec)], body: indoc! {r#"
            out = test_sink()
            out << sum([{} for r in [(a=1, b=2), (a=3, b=4)]])
        "#}},
        Skeleton { name: "rec_loop_feed", hole: Ty::Int, scope: &[("r", Ty::Rec)], body: indoc! {r#"
            out = test_sink()
            for r in [(a=1, b=2), (a=3, b=4)]:
                out << {}
        "#}},
        Skeleton { name: "rec_comp_filter", hole: Ty::Bool, scope: &[("r", Ty::Rec)], body: indoc! {r#"
            out = test_sink()
            out << sum([r.a for r in [(a=1, b=2), (a=3, b=4)] if {}])
        "#}},
        // Strings as a collection element, and as a group key.
        Skeleton { name: "str_loop_feed", hole: Ty::Str, scope: &[("sv", Ty::Str)], body: indoc! {r#"
            out = test_sink()
            for sv in ["a", "b"]:
                out << {}
        "#}},
        Skeleton { name: "str_loop_guard", hole: Ty::Bool, scope: &[("sv", Ty::Str)], body: indoc! {r#"
            out = test_sink()
            for sv in ["a", "b"]:
                out << (1 if {} else 0)
        "#}},
        Skeleton { name: "str_coll_source", hole: Ty::StrColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            for sv in {}:
                out << sv
        "#}},
        // Variants: a tagged value fed, and one dispatched on.
        Skeleton { name: "variant_feed", hole: Ty::Variant, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "match_scrutinee", hole: Ty::Variant, scope: &[], body: indoc! {r#"
            scrut = {}
            picked = match scrut:
                case `some(v):
                    v + 1
                case `none:
                    0
            out = test_sink()
            out << picked
        "#}},
        Skeleton { name: "string_feed", hole: Ty::Str, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "bool_feed", hole: Ty::Bool, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        // A boolean as the field of a record built per element.
        Skeleton { name: "bool_record_element", hole: Ty::Bool, scope: &[("x", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << [(a={}) for x in [0, 1, 2, 3]]
        "#}},

        // Two binders at one hole: a filler that names both constructs it sits under.
        Skeleton { name: "comp_in_comp", hole: Ty::Int, scope: &[("w", Ty::Int), ("z", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([{} for z in [1, 2]]) for w in [3, 4]])
        "#}},
        Skeleton { name: "comp_two_generators", hole: Ty::Int, scope: &[("w", Ty::Int), ("z", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([{} for w in [3, 4] for z in [1, 2]])
        "#}},
        Skeleton { name: "comp_filter_in_loop", hole: Ty::Bool, scope: &[("i", Ty::Int), ("z", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << sum([z for z in [1, 2, 3] if {}])
        "#}},
        Skeleton { name: "rec_comp_in_loop", hole: Ty::Int, scope: &[("r", Ty::Rec), ("z", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for r in [(a=1, b=2), (a=3, b=4)]:
                out << sum([{} for z in [1, 2]])
        "#}},
        Skeleton { name: "rec_comp_filter_in_loop", hole: Ty::Bool, scope: &[("r", Ty::Rec), ("z", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for r in [(a=1, b=2), (a=3, b=4)]:
                out << sum([z for z in [1, 2] if {}])
        "#}},
        Skeleton { name: "match_arm_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("v", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                scrut = `some(7)
                picked = match scrut:
                    case `some(v):
                        {}
                    case `none:
                        0
                out << picked
        "#}},
        Skeleton { name: "lambda_body_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("e", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                out << sum([sum([s for s in g]) for _ -> g in groupby([1, 1, 2], \e -> {})])
        "#}},

        // Terminal reads. Every other transactional skeleton reads the store in context, inside
        // the block that writes it; `await_final` waits for the whole commit history.
        Skeleton { name: "terminal_read", hole: Ty::Int, scope: &[("pool", Ty::TxnStore)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    pool := pool - r
            out << {}
        "#}},
        Skeleton { name: "terminal_read_after_guard", hole: Ty::Int, scope: &[("pool", Ty::TxnStore)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    if r > 1:
                        pool := pool - r
            out << {}
        "#}},
        Skeleton { name: "terminal_read_guard", hole: Ty::Bool, scope: &[("pool", Ty::TxnStore)], body: indoc! {r#"
            out = test_sink()
            pool: Mut(Int, Txn) := 100
            for r in [1, 2]:
                with begin():
                    pool := pool - r
            out << (1 if {} else 0)
        "#}},

        // A record holding a collection, arriving as a value: `record_collection_field` fixes
        // the record and varies the collection, and these vary the whole record.
        Skeleton { name: "rec_with_coll_feed", hole: Ty::RecWithColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << {}
        "#}},
        Skeleton { name: "rec_with_coll_projected", hole: Ty::RecWithColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            r = {}
            out << sum(r.xs) + r.n
        "#}},
        Skeleton { name: "rec_with_coll_scalar_field", hole: Ty::RecWithColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            r = {}
            out << r.n
        "#}},
        Skeleton { name: "rec_with_coll_in_loop", hole: Ty::RecWithColl, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2]:
                r = {}
                out << sum(r.xs)
        "#}},

        // Nested `for` loops writing a mutable variable declared outside both: one recurrence
        // per enclosing position (`docs/chl-spec.md`, "4.6 `for` — iteration").
        Skeleton { name: "nested_mut_write_rhs", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                for q in [1, 2, 3]:
                    acc := acc + {}
            out = test_sink()
            out << acc
        "#}},
        Skeleton { name: "nested_mut_source", hole: Ty::IntColl, scope: &[("i", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                for q in {}:
                    acc := acc + q
            out = test_sink()
            out << acc
        "#}},
        // Three levels deep: each skeleton above that nests two constructs, nested in a third, the
        // hole reading every binder.
        Skeleton { name: "nested3_mut_write_rhs", hole: Ty::Int, scope: &[("i", Ty::Int), ("j", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                for j in [1, 2]:
                    for q in [1, 2, 3]:
                        acc := acc + {}
            out = test_sink()
            out << acc
        "#}},
        Skeleton { name: "nested3_mut_source", hole: Ty::IntColl, scope: &[("i", Ty::Int), ("j", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                for j in [1, 2]:
                    for q in {}:
                        acc := acc + q
            out = test_sink()
            out << acc
        "#}},
        Skeleton { name: "nested3_comp_sum", hole: Ty::Int, scope: &[("i", Ty::Int), ("j", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([sum([{} for q in [1, 2, 3]]) for j in [1, 2]]) for i in [1, 2]])
        "#}},
        Skeleton { name: "nested3_comp_source", hole: Ty::IntColl, scope: &[("i", Ty::Int), ("j", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([sum([q for q in {}]) for j in [1, 2]]) for i in [1, 2]])
        "#}},
        Skeleton { name: "nested3_loop_feed", hole: Ty::Int, scope: &[("i", Ty::Int), ("j", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            ch: Feed(_)
            for i in [1, 2]:
                for j in [1, 2]:
                    for q in [10, 20]:
                        ch << {}
            out = test_sink()
            out << sum([v for v in ch])
        "#}},
        // Loops over the groups of a `groupby`, each binding a group the hole may read. They feed
        // rather than accumulate, so the feed statements impose no ordering requirement
        // (`docs/chl-spec.md`, "Ordered loops").
        Skeleton { name: "groups1_loop", hole: Ty::Int, scope: &[("g1", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            ch: Feed(_)
            for _ -> g1 in g:
                ch << {}
            out = test_sink()
            out << sum([v for v in ch])
        "#}},
        Skeleton { name: "groups2_loop", hole: Ty::Int, scope: &[("g1", Ty::IntColl), ("g2", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            ch: Feed(_)
            for _ -> g1 in g:
                for _ -> g2 in g:
                    ch << {}
            out = test_sink()
            out << sum([v for v in ch])
        "#}},
        Skeleton { name: "groups3_loop", hole: Ty::Int, scope: &[("g1", Ty::IntColl), ("g2", Ty::IntColl), ("g3", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            ch: Feed(_)
            for _ -> g1 in g:
                for _ -> g2 in g:
                    for _ -> g3 in g:
                        ch << {}
            out = test_sink()
            out << sum([v for v in ch])
        "#}},
        Skeleton { name: "groups2_comp", hole: Ty::Int, scope: &[("g1", Ty::IntColl), ("g2", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            out = test_sink()
            out << sum([sum([{} for _ -> g2 in g]) for _ -> g1 in g])
        "#}},
        Skeleton { name: "groups3_comp", hole: Ty::Int, scope: &[("g1", Ty::IntColl), ("g2", Ty::IntColl), ("g3", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            out = test_sink()
            out << sum([sum([sum([{} for _ -> g3 in g]) for _ -> g2 in g]) for _ -> g1 in g])
        "#}},
        Skeleton { name: "groups3_source", hole: Ty::IntColl, scope: &[("g1", Ty::IntColl), ("g2", Ty::IntColl)], body: indoc! {r#"
            g = groupby([1, 2, 3, 4, 5], \x -> x > 2)
            ch: Feed(_)
            for _ -> g1 in g:
                for _ -> g2 in g:
                    for q in {}:
                        ch << q
            out = test_sink()
            out << sum([v for v in ch])
        "#}},
        // The inner source is the outer element, so each enclosing position has its own domain.
        Skeleton { name: "nested_mut_over_row", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            acc := 0
            for xs in [[1, 2], [3, 4]]:
                for x in xs:
                    acc := acc + {}
            out = test_sink()
            out << acc
        "#}},
        // A mutable variable a loop body introduces, restarting at its seed each iteration.
        Skeleton { name: "body_mut_intro", hole: Ty::Int, scope: &[("x", Ty::Int)], body: indoc! {r#"
            total := 0
            for x in [1, 2]:
                y := {}
                total += y
            out = test_sink()
            out << total
        "#}},
        Skeleton { name: "body_mut_intro_nested", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            acc := 0
            for i in [1, 2]:
                for q in [1, 2, 3]:
                    y := {}
                    acc += y
            out = test_sink()
            out << acc
        "#}},
        // Nested loops that write no mutable variable and feed instead. The feed's element
        // is the fed value, so the deferred collection folds to a scalar. The inner source is
        // named: a literal one is refused before the feed is compiled.
        Skeleton { name: "nested_loop_feed", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            ch: Feed(_)
            ys = [10, 20]
            for i in [1, 2]:
                for q in ys:
                    ch << {}
            out = test_sink()
            out << sum(ch)
        "#}},
        Skeleton { name: "nested_feed_in_mut_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                t += i
                for q in [10, 20]:
                    ch << {}
            out = test_sink()
            out << t + sum(ch)
        "#}},
        // A filter in a feed-only loop nested in a mutation loop. It may read the inner loop's
        // variable and a binding above the mutation loop that no loop writes.
        Skeleton { name: "nested_feed_filter_in_mut_loop", hole: Ty::Bool, scope: &[("q", Ty::Int), ("lim", Ty::Int)], body: indoc! {r#"
            lim = 15
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                t += i
                for q in [10, 20]:
                    if {}:
                        ch << q + t
            out = test_sink()
            out << sum(ch)
        "#}},
        // The same filter reading a `let` of the feed-only loop's body.
        Skeleton { name: "nested_feed_let_filter_in_mut_loop", hole: Ty::Bool, scope: &[("q", Ty::Int), ("n", Ty::Int), ("lim", Ty::Int)], body: indoc! {r#"
            lim = 15
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                t += i
                for q in [10, 20]:
                    n = q + 1
                    if {}:
                        ch << n + t
            out = test_sink()
            out << sum(ch)
        "#}},
        // Four loops deep, so the feed's key splices more than one pair of positions.
        Skeleton { name: "four_loop_feed_in_mut_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                t += i
                for b in [10, 20]:
                    for c in [100, 200]:
                        for q in [1, 2]:
                            ch << {}
            out = test_sink()
            out << t + sum(ch)
        "#}},
        Skeleton { name: "three_loop_feed_writing_every_loop", hole: Ty::Int, scope: &[("i", Ty::Int), ("q", Ty::Int)], body: indoc! {r#"
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                for b in [10, 20]:
                    for q in [1, 2]:
                        t += q
                        ch << {}
            out = test_sink()
            out << t + sum(ch)
        "#}},
        // Four loops that all write `t`, so the feed's key splices twice. The record hole keeps
        // the row to three cells, as each takes seconds to classify.
        Skeleton { name: "four_loop_feed_writing_every_loop", hole: Ty::Rec, scope: &[], body: indoc! {r#"
            t := 0
            ch: Feed(_)
            for i in [1, 2]:
                for b in [10, 20]:
                    for c in [100, 200]:
                        for q in [1, 2]:
                            r = {}
                            t += q
                            ch << r.a + r.b
            out = test_sink()
            out << t + sum(ch)
        "#}},
        Skeleton { name: "four_loop_collection_feed_in_mut_loop", hole: Ty::IntColl, scope: &[], body: indoc! {r#"
            t := 0
            out = test_sink()
            for i in [1, 2]:
                t += i
                for b in [10, 20]:
                    for c in [100, 200]:
                        for q in [1, 2]:
                            out << {}
        "#}},

        // Rows of a collection of collections, jagged or not.
        Skeleton { name: "rows_comp_element", hole: Ty::Int, scope: &[("v", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([{} for v in r]) for r in [box([1, 2]), box([3, 4, 5])]])
        "#}},
        Skeleton { name: "rows_comp_source", hole: Ty::Rows, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([sum(r) for r in {}])
        "#}},
        Skeleton { name: "rows_inner_filter", hole: Ty::Rows, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([v for v in r if v > 1]) for r in {}])
        "#}},
        Skeleton { name: "rows_loop_feed", hole: Ty::Rows, scope: &[], body: indoc! {r#"
            out = test_sink()
            for r in {}:
                out << sum(r)
        "#}},
        Skeleton { name: "rows_nested_mut", hole: Ty::Rows, scope: &[], body: indoc! {r#"
            acc := 0
            for xs in {}:
                for x in xs:
                    acc := acc + x
            out = test_sink()
            out << acc
        "#}},

        // A function passed to a `def` and applied there. A-normalization names a compound
        // argument beside it, so the call's argument tuple arrives at inlining wrapped in a `let`.
        Skeleton { name: "fn_param_applied", hole: Ty::IntFn, scope: &[], body: indoc! {r#"
            def ap(f, n):
                f(n)

            out = test_sink()
            out << ap({}, 2 + 3)
        "#}},
        Skeleton { name: "fn_param_on_match_payload", hole: Ty::IntFn, scope: &[], body: indoc! {r#"
            def ap(f, b):
                match b:
                    case `some(v):
                        f(v)
                    case `none:
                        0

            out = test_sink()
            out << ap({}, `some(2))
        "#}},
        Skeleton { name: "fn_param_in_loop", hole: Ty::IntFn, scope: &[("i", Ty::Int)], body: indoc! {r#"
            def ap(f, n):
                f(n)

            out = test_sink()
            for i in [1, 2]:
                out << ap({}, i)
        "#}},
        // The argument beside a function, as a value and as a `match` scrutinee.
        Skeleton { name: "arg_beside_fn", hole: Ty::Int, scope: &[], body: indoc! {r#"
            def ap(f, n):
                f(n)

            out = test_sink()
            out << ap(\x -> x * 10, {})
        "#}},
        Skeleton { name: "scrutinee_beside_fn", hole: Ty::Variant, scope: &[], body: indoc! {r#"
            def ap(f, b):
                match b:
                    case `some(v):
                        f(v)
                    case `none:
                        0

            out = test_sink()
            out << ap(\x -> x * 10, {})
        "#}},

        // A branch binding a value before it feeds, in a loop: the feed's key is the loop's.
        Skeleton { name: "loop_branch_binding", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                if i != 2:
                    d = i * 2
                    out << d + {}
                else:
                    out << 100
        "#}},
        Skeleton { name: "loop_arm_binding", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                o = `some(i) if i != 2 else `none
                match o:
                    case `some(v):
                        d = v * 2
                        out << d + {}
                    case `none:
                        out << 100
        "#}},
        // Two feeds in one branch, which are two sites of the channel, and feeds a conditional
        // inside a branch guards again.
        Skeleton { name: "loop_branch_two_feeds", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                if i != 2:
                    out << i
                    out << {}
                else:
                    out << 100
        "#}},

        Skeleton { name: "loop_branch_nested_if", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                if i != 2:
                    if i > 2:
                        out << i + {}
                    else:
                        out << 0
                else:
                    out << 100
        "#}},
        Skeleton { name: "loop_branch_nested_after_binding", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                if i != 2:
                    d = i * 3
                    if d > 4:
                        out << d + {}
                else:
                    out << 100
        "#}},
        // --- exceptions (`docs/chl-spec.md`, "Exceptions"): the raised value, a value a `try`
        // body computes, and positions an exception escapes in order
        Skeleton { name: "raise_value", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            y = try:
                    raise {}
                except Int as e:
                    e + 1
            out << y
        "#}},
        Skeleton { name: "raise_string", hole: Ty::Str, scope: &[], body: indoc! {r#"
            out = test_sink()
            y = try:
                    raise {}
                except String as s:
                    s + "!"
            out << y
        "#}},
        Skeleton { name: "raise_guarded", hole: Ty::Int, scope: &[], body: indoc! {r#"
            def exc_check(n):
                if n > 5:
                    raise n
                n * 10

            out = test_sink()
            y = try:
                    exc_check({})
                except Int as e:
                    0 - e
            out << y
        "#}},
        Skeleton { name: "raise_nominal", hole: Ty::Int, scope: &[], body: indoc! {r#"
            type ExcBad = {n: Int}

            def exc_nominal(n):
                if n > 5:
                    raise ExcBad::new((n=n))
                n

            out = test_sink()
            y = try:
                    exc_nominal({})
                except ExcBad:
                    0 - 1
            out << y
        "#}},
        // The statements before a raise stand, and those after it do not run.
        Skeleton { name: "raise_after_feed", hole: Ty::Int, scope: &[], body: indoc! {r#"
            out = test_sink()
            try:
                out << {}
                raise 0
                out << 99
            except Int:
                out << 1
        "#}},
        Skeleton { name: "raise_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            t := 0
            r = try:
                    for i in [1, 2, 3]:
                        t := t + {}
                        if i == 2:
                            raise t
                    0
                except Int as e:
                    e
            out << t * 1000 + r
        "#}},
        Skeleton { name: "raise_caught_in_loop", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            out = test_sink()
            for i in [1, 2, 3]:
                v = try:
                        if i == 2:
                            raise {}
                        i
                    except Int as e:
                        e + 100
                out << v
        "#}},
        // A loop that only feeds, which an exception escapes through a call.
        Skeleton { name: "raise_in_feed_loop", hole: Ty::Int, scope: &[("i", Ty::Int)], body: indoc! {r#"
            def exc_pos(n):
                if n > 5:
                    raise n
                n

            out = test_sink()
            r = try:
                    for i in [1, 2, 3]:
                        out << exc_pos({})
                    0
                except Int as e:
                    0 - e
            out << r
        "#}},
        // An exception from a function passed as a value, raised where it is applied.
        Skeleton { name: "raise_through_fn_param", hole: Ty::Int, scope: &[], body: indoc! {r#"
            def exc_apply(g: (Int => Int causes Raise(Int)), x: Int) => Int:
                try:
                    g(x)
                except Int as e:
                    e + 100
            def exc_h(x):
                if x > 1:
                    raise x
                x

            out = test_sink()
            out << exc_apply(exc_h, {})
        "#}},
        Skeleton { name: "raise_through_unannotated_fn_param", hole: Ty::Int, scope: &[], body: indoc! {r#"
            def exc_apply(g, x):
                try:
                    g(x)
                except Int as e:
                    e + 100
            def exc_h(x):
                if x > 1:
                    raise x
                x

            out = test_sink()
            out << exc_apply(exc_h, {})
        "#}},
        Skeleton { name: "raise_in_comp", hole: Ty::Int, scope: &[("q", Ty::Int)], body: indoc! {r#"
            def exc_big(n):
                if n > 20:
                    raise n
                n

            out = test_sink()
            y = try:
                    sum([exc_big({}) for q in [1, 2, 3]])
                except Int as e:
                    0 - e
            out << y
        "#}},
        Skeleton { name: "raise_in_nested_comp", hole: Ty::Int, scope: &[("q", Ty::Int)], body: indoc! {r#"
            def exc_big(n):
                if n > 20:
                    raise n
                n

            out = test_sink()
            y = try:
                    sum([sum([exc_big({}) for q in r]) for r in [[1, 2], [3, 4]]])
                except Int as e:
                    0 - e
            out << y
        "#}},
        Skeleton { name: "raise_in_comp_filter", hole: Ty::Bool, scope: &[("q", Ty::Int)], body: indoc! {r#"
            def exc_guard(n, keep):
                if n == 3 and not keep:
                    raise n
                keep

            out = test_sink()
            y = try:
                    sum([q for q in [1, 2, 3, 4] if exc_guard(q, {})])
                except Int as e:
                    100 + e
            out << y
        "#}},

        // A product key: a tuple names each group (`Equatable` on a product).
        Skeleton { name: "groupby_tuple_key", hole: Ty::RecColl, scope: &[], body: indoc! {r#"
            out = test_sink()
            out << sum([sum([r.a for r in g]) for _ -> g in groupby({}, \e -> (e.a, e.b))])
        "#}},
    ]
}

#[rustfmt::skip]
fn fillers() -> Vec<Filler> {
    vec![
        // --- closed integers
        Filler { name: "int_lit", ty: Ty::Int, needs: &[], decls: "", expr: "7" },
        Filler { name: "arith", ty: Ty::Int, needs: &[], decls: "", expr: "2 + 3 * 4" },
        Filler { name: "neg", ty: Ty::Int, needs: &[], decls: "", expr: "-5" },
        Filler { name: "floordiv", ty: Ty::Int, needs: &[], decls: "", expr: "9 // 2" },
        Filler { name: "sum_lit", ty: Ty::Int, needs: &[], decls: "", expr: "sum([1, 2, 3])" },
        Filler { name: "max_lit", ty: Ty::Int, needs: &[], decls: "", expr: "max([1, 2, 3])" },
        Filler { name: "comp_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([z * 2 for z in [1, 2, 3]])" },
        Filler { name: "filtered_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([z for z in [1, 2, 3, 4] if z > 2])" },
        Filler { name: "union_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([1, 2] ++ [3, 4])" },
        Filler { name: "nested_comp_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([sum([z for z in [1, 2]]) for w in [1, 2]])" },
        Filler { name: "groupby_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([sum([s for s in g]) for _ -> g in groupby([1, 1, 2], \\e2 -> e2)])" },
        Filler { name: "tuple_proj", ty: Ty::Int, needs: &[], decls: "", expr: "(3, 4).0" },
        Filler { name: "record_proj", ty: Ty::Int, needs: &[], decls: "", expr: "(p=3, q=4).p" },
        Filler { name: "ternary", ty: Ty::Int, needs: &[], decls: "", expr: "(1 if 2 > 1 else 0)" },
        Filler { name: "pow", ty: Ty::Int, needs: &[], decls: "", expr: "2 ** 3" },
        Filler { name: "rows_sum", ty: Ty::Int, needs: &[], decls: "", expr: "sum([sum(r2) for r2 in [box([1, 2]), box([3])]])" },
        // A sum of nothing, which is its identity, 0.
        Filler { name: "sum_of_empty", ty: Ty::Int, needs: &[], decls: "", expr: "sum([z for z in [1, 2] if z > 99])" },
        Filler { name: "call", ty: Ty::Int, needs: &[], decls: indoc! {r#"
            def helper_fn(hn):
                hn * 2
        "#}, expr: "helper_fn(4)" },
        Filler { name: "generator_max", ty: Ty::Int, needs: &[], decls: indoc! {r#"
            def helper_gen(hxs):
                for hx in hxs:
                    yield hx * 3
        "#}, expr: "max(helper_gen([1, 2]))" },

        // --- integers reading the binder in scope
        Filler { name: "binder", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b}" },
        Filler { name: "binder_arith", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} * 2 + 1" },
        Filler { name: "binder_in_comp", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "sum([z2 * {b} for z2 in [1, 2]])" },
        Filler { name: "binder_in_comp_filter", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "sum([z2 for z2 in [1, 2, 3] if z2 > {b}])" },
        Filler { name: "binder_cond_sum", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "sum(box([1, 2]) if {b} > 1 else box([3, 4, 5]))" },
        Filler { name: "binder_in_call", ty: Ty::Int, needs: &[Ty::Int], decls: indoc! {r#"
            def helper_fn2(hn):
                hn * 2
        "#}, expr: "helper_fn2({b})" },
        Filler { name: "binder_ternary", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "({b} if {b} > 1 else 0)" },
        // An arm that divides by zero where the binder is 1, which its guard keeps off-path.
        Filler { name: "binder_partial_ternary", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "(6 // ({b} - 1) if {b} > 1 else 0)" },
        Filler { name: "binder_elif", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "({b} if {b} > 2 else {b} * 10 if {b} > 1 else 0)" },
        Filler { name: "binder_pow", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} ** 2" },
        // A correlated filter whose body reads the binder too, beside `binder_in_comp_filter`,
        // whose body reads nothing outer.
        Filler { name: "binder_in_corr_filter", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "sum([z2 * {b} for z2 in [1, 2, 3] if z2 > {b}])" },
        Filler { name: "binder_in_nested_comp", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "sum([sum([z2 * z3 * {b} for z3 in [1, 2]]) for z2 in [1, 2]])" },

        // --- booleans
        Filler { name: "bool_lit", ty: Ty::Bool, needs: &[], decls: "", expr: "True" },
        Filler { name: "cmp", ty: Ty::Bool, needs: &[], decls: "", expr: "2 > 1" },
        Filler { name: "cmp_on_sum", ty: Ty::Bool, needs: &[], decls: "", expr: "sum([1, 2]) > 2" },
        Filler { name: "boolop", ty: Ty::Bool, needs: &[], decls: "", expr: "2 > 1 and 3 > 2" },
        Filler { name: "not", ty: Ty::Bool, needs: &[], decls: "", expr: "not 1 > 2" },
        Filler { name: "binder_cmp", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "{b} > 1" },
        Filler { name: "binder_cmp_on_comp", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "sum([z2 for z2 in [1, 2]]) > {b}" },
        Filler { name: "str_binder_cmp", ty: Ty::Bool, needs: &[Ty::Str], decls: "", expr: "{b} == \"b\"" },
        Filler { name: "str_binder_ternary", ty: Ty::Int, needs: &[Ty::Str], decls: "", expr: "(1 if {b} == \"b\" else 0)" },

        // --- strings
        Filler { name: "str_lit", ty: Ty::Str, needs: &[], decls: "", expr: "\"hi\"" },
        Filler { name: "str_concat", ty: Ty::Str, needs: &[], decls: "", expr: "\"a\" + \"b\"" },
        Filler { name: "str_binder", ty: Ty::Str, needs: &[Ty::Str], decls: "", expr: "{b}" },

        // --- integer collections, including the empty and duplicated edges
        Filler { name: "list_lit", ty: Ty::IntColl, needs: &[], decls: "", expr: "[1, 2, 3]" },
        // Readings of a collection the skeleton binds: a group of a `groupby` a loop is over.
        Filler { name: "coll_sum", ty: Ty::Int, needs: &[Ty::IntColl], decls: "", expr: "sum({b})" },
        Filler { name: "coll_max", ty: Ty::Int, needs: &[Ty::IntColl], decls: "", expr: "max({b})" },
        Filler { name: "coll_mapped", ty: Ty::IntColl, needs: &[Ty::IntColl], decls: "", expr: "[u + 1 for u in {b}]" },
        Filler { name: "coll_filtered", ty: Ty::IntColl, needs: &[Ty::IntColl], decls: "", expr: "[u for u in {b} if u > 1]" },
        Filler { name: "coll_boxed", ty: Ty::IntColl, needs: &[Ty::IntColl], decls: "", expr: "box({b})" },
        Filler { name: "singleton", ty: Ty::IntColl, needs: &[], decls: "", expr: "[7]" },
        Filler { name: "all_filtered", ty: Ty::IntColl, needs: &[], decls: "", expr: "[z for z in [1, 2, 3] if z > 99]" },
        Filler { name: "comp", ty: Ty::IntColl, needs: &[], decls: "", expr: "[z * 2 for z in [1, 2, 3]]" },
        Filler { name: "filtered_comp", ty: Ty::IntColl, needs: &[], decls: "", expr: "[z for z in [1, 2, 3, 4] if z > 2]" },
        Filler { name: "union", ty: Ty::IntColl, needs: &[], decls: "", expr: "[1, 2] ++ [3, 4]" },
        Filler { name: "dup_union", ty: Ty::IntColl, needs: &[], decls: "", expr: "[1, 2] ++ [1, 2]" },
        Filler { name: "map_lit", ty: Ty::IntColl, needs: &[], decls: "", expr: "[v for _ -> v in map([(\"a\", 1), (\"b\", 2)])]" },
        // Element-wise chains over the binder, which the planner fuses into one map. They cover
        // each side a literal stands on, operations whose operands do not commute, a value read
        // twice, and a leaf that is not element-wise (`sum`).
        Filler { name: "binder_sub_right", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} - 7" },
        Filler { name: "binder_sub_left", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "7 - {b}" },
        Filler { name: "binder_floordiv_right", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} // 3" },
        Filler { name: "binder_floordiv_left", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "100 // {b}" },
        Filler { name: "binder_mul_left", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "3 * {b}" },
        Filler { name: "binder_literal_chain", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "({b} + 1) * 2 - 3" },
        Filler { name: "binder_shared_operand", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} * {b} + {b}" },
        Filler { name: "binder_shared_subterm", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "({b} + 1) * ({b} - 1)" },
        Filler { name: "binder_plus_aggregate", ty: Ty::Int, needs: &[Ty::Int], decls: "", expr: "{b} + sum([z2 for z2 in [1, 2]])" },
        Filler { name: "binder_cmp_left", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "2 < {b}" },
        Filler { name: "binder_conjunction", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "{b} > 1 and {b} < 3" },
        Filler { name: "binder_disjunction", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "{b} > 1 and {b} < 3 or {b} == 0" },
        Filler { name: "binder_negation", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "not ({b} > 1)" },
        // Two records built from the binder, compared field by field.
        Filler { name: "binder_records_compared", ty: Ty::Bool, needs: &[Ty::Int], decls: "", expr: "(z={b} * 2) == (z={b} + 1)" },
        Filler { name: "binder_comp", ty: Ty::IntColl, needs: &[Ty::Int], decls: "", expr: "[z2 * {b} for z2 in [1, 2]]" },
        Filler { name: "binder_filtered_comp", ty: Ty::IntColl, needs: &[Ty::Int], decls: "", expr: "[z2 * {b} for z2 in [1, 2, 3] if z2 > {b}]" },
        Filler { name: "map_arrow", ty: Ty::IntColl, needs: &[], decls: "", expr: "[v for _ -> v in map([\"a\" -> 1, \"b\" -> 2])]" },
        // --- conditional collections: same-domain arms and boxed ones, chosen once or per row
        Filler { name: "cond_coll", ty: Ty::IntColl, needs: &[], decls: "", expr: "([1, 2] if 2 > 1 else [3, 4])" },
        Filler { name: "cond_boxed", ty: Ty::IntColl, needs: &[], decls: "", expr: "(box([1, 2]) if 2 > 1 else box([3, 4, 5]))" },
        Filler { name: "binder_cond_coll", ty: Ty::IntColl, needs: &[Ty::Int], decls: "", expr: "([1, 2] if {b} > 1 else [3, 4])" },
        Filler { name: "binder_cond_boxed", ty: Ty::IntColl, needs: &[Ty::Int], decls: "", expr: "(box([1, 2]) if {b} > 1 else box([3, 4, 5]))" },
        Filler { name: "boxed", ty: Ty::IntColl, needs: &[], decls: "", expr: "box([1, 2, 3])" },
        Filler { name: "list_annotated", ty: Ty::IntColl, needs: &[], decls: "la: List(Int) = box([1, 2, 3])\n", expr: "la" },
        Filler { name: "generator_coll", ty: Ty::IntColl, needs: &[], decls: indoc! {r#"
            def helper_gen2(hxs):
                for hx in hxs:
                    yield hx + 1
        "#}, expr: "helper_gen2([1, 2, 3])" },

        // --- values read out of a record binder
        Filler { name: "rec_binder_field", ty: Ty::Int, needs: &[Ty::Rec], decls: "", expr: "{b}.a" },
        Filler { name: "rec_binder_sum", ty: Ty::Int, needs: &[Ty::Rec], decls: "", expr: "{b}.a + {b}.b" },
        Filler { name: "rec_binder_chain", ty: Ty::Int, needs: &[Ty::Rec], decls: "", expr: "{b}.a * {b}.b + {b}.a" },
        Filler { name: "rec_binder_in_comp", ty: Ty::Int, needs: &[Ty::Rec], decls: "", expr: "sum([z2 * {b}.a for z2 in [1, 2]])" },
        Filler { name: "rec_binder_cmp", ty: Ty::Bool, needs: &[Ty::Rec], decls: "", expr: "{b}.a > 1" },
        Filler { name: "rec_binder_corr_filter", ty: Ty::Int, needs: &[Ty::Rec], decls: "", expr: "sum([z2 * {b}.a for z2 in [1, 2, 3] if z2 > {b}.b])" },

        // --- strings and collections of them
        Filler { name: "str_list", ty: Ty::StrColl, needs: &[], decls: "", expr: "[\"a\", \"b\"]" },
        Filler { name: "str_comp", ty: Ty::StrColl, needs: &[], decls: "", expr: "[sz + \"!\" for sz in [\"a\", \"b\"]]" },
        Filler { name: "str_union", ty: Ty::StrColl, needs: &[], decls: "", expr: "[\"a\"] ++ [\"b\"]" },
        Filler { name: "str_binder_concat", ty: Ty::Str, needs: &[Ty::Str], decls: "", expr: "{b} + \"!\"" },
        Filler { name: "str_binder_concat_left", ty: Ty::Str, needs: &[Ty::Str], decls: "", expr: "\"!\" + {b}" },
        Filler { name: "str_binder_concat_both", ty: Ty::Str, needs: &[Ty::Str], decls: "", expr: "{b} + \"!\" + {b}" },
        Filler { name: "str_binder_cmp_greater", ty: Ty::Bool, needs: &[Ty::Str], decls: "", expr: "{b} > \"a\"" },

        // --- variants
        Filler { name: "variant_some", ty: Ty::Variant, needs: &[], decls: "", expr: "`some(7)" },
        Filler { name: "variant_none", ty: Ty::Variant, needs: &[], decls: "", expr: "`none" },
        Filler { name: "variant_computed", ty: Ty::Variant, needs: &[], decls: "", expr: "`some(sum([1, 2]))" },
        Filler { name: "variant_ternary", ty: Ty::Variant, needs: &[], decls: "", expr: "(`some(1) if 2 > 1 else `none)" },

        // --- records and collections of them
        Filler { name: "rec_lit", ty: Ty::Rec, needs: &[], decls: "", expr: "(a=1, b=2)" },
        Filler { name: "rec_computed", ty: Ty::Rec, needs: &[], decls: "", expr: "(a=sum([1, 2]), b=max([3, 4]))" },
        Filler { name: "rec_binder", ty: Ty::Rec, needs: &[Ty::Int], decls: "", expr: "(a={b}, b={b} * 2)" },
        // A function returning a record, applied to a scalar.
        Filler { name: "rec_call", ty: Ty::Rec, needs: &[], decls: indoc! {r#"
            def helper_rec(hn: Int) => {a: Int, b: Int}:
                (a=hn + 1, b=hn * 2)
        "#}, expr: "helper_rec(sum([1, 2, 3]))" },
        Filler { name: "rec_list", ty: Ty::RecColl, needs: &[], decls: "", expr: "[(a=1, b=2), (a=3, b=2)]" },
        Filler { name: "rec_comp", ty: Ty::RecColl, needs: &[], decls: "", expr: "[(a=z, b=1) for z in [1, 2, 3]]" },
        Filler { name: "rec_filtered", ty: Ty::RecColl, needs: &[], decls: "", expr: "[r2 for r2 in [(a=1, b=2), (a=3, b=2)] if r2.a > 1]" },
        // Records of element-wise arms, which operator conversion fuses into one map yielding a
        // column of records: computed fields, a field copied from the input, and fields of a
        // record.
        Filler { name: "rec_binder_computed", ty: Ty::Rec, needs: &[Ty::Int], decls: "", expr: "(a={b} - 1, b={b} * {b})" },
        Filler { name: "rec_comp_computed", ty: Ty::RecColl, needs: &[], decls: "", expr: "[(a=z * 2, b=z + 1) for z in [1, 2, 3]]" },
        Filler { name: "rec_comp_copied", ty: Ty::RecColl, needs: &[], decls: "", expr: "[(a=z, b=z // 2) for z in [1, 2, 3]]" },
        Filler { name: "rec_comp_of_rec", ty: Ty::RecColl, needs: &[], decls: "", expr: "[(a=r2.b, b=r2.a + r2.b) for r2 in [(a=1, b=2), (a=3, b=4)]]" },
        // Nested records: a literal, one with computed fields, one built from the binder and
        // constants alone, and one whose inner field is an aggregate. The literal arrives as a
        // record of tiles, and so does the one holding an aggregate, which ends the element-wise
        // chain. The computed and copied ones fuse into one column of records.
        Filler { name: "nested_rec_lit", ty: Ty::NestedRec, needs: &[], decls: "", expr: "(a=1, n=(c=2, d=3))" },
        Filler { name: "nested_rec_computed", ty: Ty::NestedRec, needs: &[Ty::Int], decls: "", expr: "(a={b} + 1, n=(c={b} - 1, d=1))" },
        Filler { name: "nested_rec_copied", ty: Ty::NestedRec, needs: &[Ty::Int], decls: "", expr: "(a={b}, n=(c={b}, d=1))" },
        Filler { name: "nested_rec_unfused", ty: Ty::NestedRec, needs: &[Ty::Int], decls: "", expr: "(a={b} + 1, n=(c=sum([z2 * {b} for z2 in [1, 2]]), d=1))" },

        // --- reading both binders in scope
        Filler { name: "two_binders", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "{b} + {c}" },
        Filler { name: "two_binders_arith", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "{b} * 10 + {c}" },
        Filler { name: "two_binders_chain", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "{b} * {c} + 1" },
        Filler { name: "two_binders_shared", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "({b} + {c}) * ({b} - {c})" },
        Filler { name: "two_binders_in_comp", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "sum([z2 * {b} + {c} for z2 in [1, 2]])" },
        Filler { name: "two_binders_in_filter", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "sum([z2 for z2 in [1, 2, 3] if z2 > {b} - {c}])" },
        Filler { name: "two_binders_ternary", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "({b} if {c} > 1 else {c})" },
        Filler { name: "two_binders_elif", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "({b} if {c} > 2 else {c} * 10 if {b} > 1 else 0)" },
        Filler { name: "two_binders_cmp", ty: Ty::Bool, needs: &[Ty::Int, Ty::Int], decls: "", expr: "{b} > {c}" },
        Filler { name: "two_binders_corr_filter", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "sum([z2 * {b} for z2 in [1, 2, 3] if z2 > {c}])" },
        Filler { name: "two_binders_both_filter", ty: Ty::Int, needs: &[Ty::Int, Ty::Int], decls: "", expr: "sum([z2 * {b} * {c} for z2 in [1, 2, 3] if z2 > {b} - {c}])" },
        Filler { name: "rec_and_int", ty: Ty::Int, needs: &[Ty::Rec, Ty::Int], decls: "", expr: "{b}.a * {c}" },
        Filler { name: "rec_and_int_cmp", ty: Ty::Bool, needs: &[Ty::Rec, Ty::Int], decls: "", expr: "{b}.a > {c}" },

        // --- terminal reads of the store in scope. One `await_final` per variable: a second
        // reference to it is a compile error, so a filler with two would test the rule
        // rather than the compiler (`docs/chl-spec.md`, "8.6 `await_final`").
        Filler { name: "terminal", ty: Ty::Int, needs: &[Ty::TxnStore], decls: "", expr: "await_final({b})" },
        Filler { name: "terminal_arith", ty: Ty::Int, needs: &[Ty::TxnStore], decls: "", expr: "await_final({b}) * 2 + 1" },
        Filler { name: "terminal_in_comp", ty: Ty::Int, needs: &[Ty::TxnStore], decls: "", expr: "sum([z2 + await_final({b}) for z2 in [1, 2]])" },
        Filler { name: "terminal_in_agg", ty: Ty::Int, needs: &[Ty::TxnStore], decls: "", expr: "max([await_final({b}), 0])" },
        Filler { name: "terminal_ternary", ty: Ty::Int, needs: &[Ty::TxnStore], decls: "", expr: "(await_final({b}) if 2 > 1 else 0)" },
        Filler { name: "terminal_cmp", ty: Ty::Bool, needs: &[Ty::TxnStore], decls: "", expr: "await_final({b}) > 90" },

        // --- records holding a collection
        Filler { name: "rec_with_list", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[1, 2, 3], n=4)" },
        Filler { name: "rec_with_singleton", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[7], n=1)" },
        // The collection varies with the binder, so it is a comprehension: a list literal's
        // elements are constants (`docs/chl-spec.md`, "3.11 List, tuple, record literals").
        Filler { name: "rec_with_binder_comp", ty: Ty::RecWithColl, needs: &[Ty::Int], decls: "", expr: "(xs=[z2 * {b} for z2 in [1, 2]], n={b})" },
        Filler { name: "rec_with_comp", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[z2 * 2 for z2 in [1, 2]], n=1)" },
        Filler { name: "rec_with_empty", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[z2 for z2 in [1, 2] if z2 > 99], n=0)" },
        Filler { name: "rec_with_union", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[1, 2] ++ [3], n=2)" },
        Filler { name: "rec_with_map", ty: Ty::RecWithColl, needs: &[], decls: "", expr: "(xs=[v for _ -> v in map([(\"a\", 1), (\"b\", 2)])], n=3)" },

        // --- collections of integer collections: rows of one domain, jagged rows (`box`
        // binds each row's domain as a witness), and rows a comprehension builds
        Filler { name: "rows_lit", ty: Ty::Rows, needs: &[], decls: "", expr: "[[1, 2], [3, 4]]" },
        Filler { name: "rows_jagged", ty: Ty::Rows, needs: &[], decls: "", expr: "[box([1, 2]), box([3, 4, 5])]" },
        Filler { name: "rows_comp", ty: Ty::Rows, needs: &[], decls: "", expr: "[[z3 * z2 for z3 in [1, 2]] for z2 in [1, 2]]" },
        Filler { name: "rows_filtered", ty: Ty::Rows, needs: &[], decls: "", expr: "[[z3 for z3 in [1, 2, 3] if z3 > z2] for z2 in [1, 2]]" },

        // --- functions from integers to integers: a lambda, a named `def`, a name bound to a
        // lambda, and a lambda capturing the binder in scope
        Filler { name: "lambda", ty: Ty::IntFn, needs: &[], decls: "", expr: "\\fx -> fx * 10" },
        Filler { name: "def_name", ty: Ty::IntFn, needs: &[], decls: indoc! {r#"
            def helper_tens(hn):
                hn * 10
        "#}, expr: "helper_tens" },
        Filler { name: "lambda_name", ty: Ty::IntFn, needs: &[], decls: indoc! {r#"
            helper_lam = \hx -> hx + 3
        "#}, expr: "helper_lam" },
        Filler { name: "lambda_capturing", ty: Ty::IntFn, needs: &[Ty::Int], decls: "", expr: "\\fx -> fx + {b}" },
        Filler { name: "rows_cond", ty: Ty::Rows, needs: &[], decls: "", expr: "[(box([1, 2]) if z2 > 1 else box([3])) for z2 in [1, 2]]" },
    ]
}

/// The names a filler writes its binder reads as, in `needs` order.
const PLACEHOLDERS: [&str; 2] = ["{b}", "{c}"];

/// Every way this filler can sit in this hole: the types agree, and each binder the filler
/// reads is bound to a distinct scope position holding what it expects. Answered as those
/// positions, one list per way.
fn placements(skeleton: &Skeleton, filler: &Filler) -> Vec<Vec<usize>> {
    fn extend(
        scope: &[(&str, Ty)],
        needs: &[Ty],
        chosen: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        let Some((wanted, rest)) = needs.split_first() else {
            out.push(chosen.clone());
            return;
        };
        for (i, (_, held)) in scope.iter().enumerate() {
            if held == wanted && !chosen.contains(&i) {
                chosen.push(i);
                extend(scope, rest, chosen, out);
                chosen.pop();
            }
        }
    }
    let mut out = Vec::new();
    if skeleton.hole == filler.ty {
        extend(skeleton.scope, filler.needs, &mut Vec::new(), &mut out);
    }
    out
}

/// A cell's name: the skeleton, the filler, and the binders the filler reads.
fn cell_name(skeleton: &Skeleton, filler: &Filler, placement: &[usize]) -> String {
    if placement.is_empty() {
        return format!("{}/{}", skeleton.name, filler.name);
    }
    let binders: Vec<&str> = placement.iter().map(|&i| skeleton.scope[i].0).collect();
    format!("{}/{}[{}]", skeleton.name, filler.name, binders.join(","))
}

/// Build the program for one pair.
fn program(skeleton: &Skeleton, filler: &Filler, placement: &[usize]) -> String {
    let mut expr = filler.expr.to_string();
    for (placeholder, &i) in PLACEHOLDERS.iter().zip(placement) {
        expr = expr.replace(placeholder, skeleton.scope[i].0);
    }
    let body = skeleton.body.replace("{}", &expr);
    if filler.decls.is_empty() {
        body
    } else {
        format!("{}\n{}", filler.decls.trim_end(), body)
    }
}

/// Run one program through the compiler and the differential interpreter.
///
/// The compiler runs whatever the interpreter said. A program the interpreter cannot judge can
/// still crash the compiler, and a crash is a bug whether or not anything was going to
/// compare the answer, so the compiler's verdict is taken first and the comparison only
/// happens when both sides produced a value.
fn classify(source: &str) -> Outcome {
    compare(source, source, dispatch)
}

/// [`classify`] over two programs: `compiled` through the compiler and `interpreted` through
/// the differential interpreter. [`classify`] passes one program as both.
fn compare(compiled: &str, interpreted: &str, run: fn(&str) -> Dispatched) -> Outcome {
    let interpreted = catch_unwind(AssertUnwindSafe(|| run_interpreted(interpreted)));
    let compiled = catch_unwind(AssertUnwindSafe(|| run(compiled)));

    let c = match compiled {
        Err(payload) => return Outcome::CompilerPanics(first_line(&panic_message(&*payload))),
        Ok(Dispatched::Ran(Compiled::Rejected(errs))) => {
            return Outcome::CompilerRejects(first_line(&errs));
        }
        Ok(Dispatched::Refused(why)) => {
            return Outcome::CompilerRejects(format!("refused: {}", first_line(&why)));
        }
        Ok(Dispatched::Ran(Compiled::Unreadable(e))) => {
            return Outcome::CompilerPanics(format!("sink unreadable: {e}"));
        }
        Ok(Dispatched::Ran(Compiled::DidNotFinish)) => return Outcome::DidNotFinish,
        Ok(Dispatched::MorselsDisagree { one, every }) => {
            return Outcome::MorselsDisagree(format!(
                "at morsels of 1 {}, at morsels of every row {}",
                first_line(&one),
                first_line(&every)
            ));
        }
        Ok(Dispatched::Ran(Compiled::Value(c))) => c,
    };
    match interpreted {
        Err(payload) => Outcome::InterpreterPanics(first_line(&panic_message(&*payload))),
        Ok(Err(why)) => Outcome::InterpreterGap(why, c.to_string()),
        Ok(Ok(i)) if c == i => Outcome::Agrees,
        Ok(Ok(i)) => Outcome::Disagrees {
            values: format!("compiled {c} vs interpreted {i}"),
            signature: difference_signature(&c, &i),
        },
    }
}

/// The structure of a disagreement, with the values that vary per filler left out, so the
/// cells one defect fails share it.
///
/// One side holding the other as the only entry of a collection is one extra level of nesting,
/// named with the key it sits under. Otherwise two values of different [`shape`]s are named by
/// their shapes. Two values of one shape differ only in their values, which carry no structure
/// to group by, so the signature is the two values.
fn difference_signature(compiled: &Value, interpreted: &Value) -> String {
    let nests = |outer: &Value, inner: &Value| match outer {
        Value::Collection(c) => match c.entries() {
            [(key, v)] if v == inner => Some(key.to_string()),
            _ => None,
        },
        _ => None,
    };
    if let Some(key) = nests(interpreted, compiled) {
        return format!("interpreted nests the compiled value under the key {key}");
    }
    if let Some(key) = nests(compiled, interpreted) {
        return format!("compiled nests the interpreted value under the key {key}");
    }
    let (sc, si) = (shape(compiled), shape(interpreted));
    if sc != si {
        return format!("compiled {sc} vs interpreted {si}");
    }
    format!("compiled {compiled} vs interpreted {interpreted}")
}

/// A value with every scalar replaced by its type and every collection by its distinct entry
/// shapes, so values that differ only in their scalars, or in how many entries of one shape
/// they hold, share a shape.
fn shape(v: &Value) -> String {
    match v {
        Value::Int(_) => "Int".into(),
        Value::Str(_) => "Str".into(),
        Value::Bool(_) => "Bool".into(),
        Value::Unit => "()".into(),
        Value::Pending => unreachable!("an interpreter's answer holds no pending value"),
        Value::Record(fields) => {
            let mut fields: Vec<String> = fields
                .iter()
                .map(|(n, v)| format!("{n}: {}", shape(v)))
                .collect();
            fields.sort();
            format!("({})", fields.join(", "))
        }
        Value::Variant { tag, payload } => format!("`{tag}({})", shape(payload)),
        Value::Nominal { ty, ctor, payload } => format!("{ty}::{ctor}({})", shape(payload)),
        Value::Collection(c) => {
            let entries: std::collections::BTreeSet<String> = c
                .entries()
                .iter()
                .map(|(k, v)| format!("{} -> {}", shape(k), shape(v)))
                .collect();
            format!("[{}]", entries.into_iter().collect::<Vec<_>>().join(", "))
        }
    }
}

/// The key the report groups one cause's cells under.
///
/// A disagreement is keyed by its [`difference_signature`], and an interpreter gap by its
/// message stem and the value the compiler produced. Any other detail is keyed by the message
/// stem [`message_stem`] extracts, so the cells one defect fails group together.
fn cause_key(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Disagrees { signature, .. } => signature.clone(),
        Outcome::InterpreterGap(why, compiled) => {
            format!("{} / compiled {compiled}", message_stem(why))
        }
        other => message_stem(other.detail()),
    }
}

/// A message with everything that varies per program removed.
///
/// A rendered compile error is `Debug` output, so its outer variant is kept and the
/// wrapping between it and the message is dropped, as is an assertion's fixed wording.
/// Every bracketed, parenthesized or quoted segment becomes `…`, since that is where a
/// message shows the type, term or name it saw, and every digit run becomes `#`, since
/// inference-variable ids and binder uids count from the start of the run. The stem keeps
/// at most its first 16 words.
fn message_stem(detail: &str) -> String {
    const WORDS: usize = 16;
    let (variant, message) = match detail.strip_prefix('[') {
        Some(rest) => {
            let variant: String = rest.chars().take_while(|c| c.is_alphanumeric()).collect();
            // Where the message starts: a string payload `("…")`, a `message: "…"` field,
            // or an inference error's `error: …`, whichever comes first.
            let message = ["(\"", "message: \"", "error: "]
                .iter()
                .filter_map(|m| rest.find(m).map(|i| i + m.len()))
                .min()
                .map_or(&rest[variant.len()..], |i| &rest[i..]);
            // The wrapper's closing delimiters, and the span an inference error carries.
            let message = message.split(", span: ").next().unwrap_or(message);
            let message = message.trim_end_matches(['"', ')', ']', '}', ' ']);
            (format!("{variant}: "), message)
        }
        None => (String::new(), detail),
    };
    // An assertion's own wording is the same for every assertion; its message follows.
    let message = ["assertion `left == right` failed: ", "assertion failed: "]
        .iter()
        .find_map(|p| message.strip_prefix(p))
        .unwrap_or(message);

    let mut stem = String::new();
    let mut closers: Vec<char> = Vec::new();
    let mut chars = message.chars().peekable();
    let mut previous = ' ';
    while let Some(c) = chars.next() {
        // An apostrophe inside a word (`function's`) is not a quote.
        let quote = matches!(c, '`' | '"') || (c == '\'' && !previous.is_alphanumeric());
        previous = c;
        let closer = match c {
            '(' => Some(')'),
            '[' => Some(']'),
            '{' => Some('}'),
            _ if quote && closers.last() != Some(&c) => Some(c),
            _ => None,
        };
        if closers.last() == Some(&c) {
            closers.pop();
            continue;
        }
        if let Some(closer) = closer {
            if closers.is_empty() {
                stem.push('…');
            }
            closers.push(closer);
            continue;
        }
        if !closers.is_empty() {
            continue;
        }
        if c.is_ascii_digit() {
            while chars.peek().is_some_and(char::is_ascii_digit) {
                chars.next();
            }
            stem.push('#');
        } else {
            stem.push(c);
        }
    }
    let words: Vec<&str> = stem.split_whitespace().take(WORDS).collect();
    format!("{variant}{}", words.join(" "))
}

/// The first line of a message. [`message_stem`] bounds the key cut from it.
fn first_line(msg: &str) -> String {
    msg.lines().next().unwrap_or("").trim().to_string()
}

/// `TxnStore` names what a binder denotes, and no expression has that type. A hole wanting
/// one, or a filler claiming to produce one, would substitute an expression where a store
/// name has to stand.
#[test]
fn no_hole_wants_a_store() {
    for s in &skeletons() {
        assert_ne!(
            s.hole,
            Ty::TxnStore,
            "skeleton `{}` wants a store in its hole",
            s.name
        );
    }
    for f in &fillers() {
        assert_ne!(
            f.ty,
            Ty::TxnStore,
            "filler `{}` claims to produce a store",
            f.name
        );
    }
}

/// A filler that reads a binder must not bind a skeleton binder's name itself, or the read
/// a placement names is a read of the filler's local instead.
#[test]
fn no_filler_binds_a_skeleton_binder() {
    let scope_names: Vec<&str> = skeletons()
        .iter()
        .flat_map(|s| s.scope.iter().map(|(n, _)| *n))
        .collect();
    // A closed filler reads no binder, so nothing of its can be captured.
    for f in fillers().iter().filter(|f| !f.needs.is_empty()) {
        for n in &scope_names {
            assert!(
                !f.expr.contains(&format!("for {n} in")) && !f.expr.contains(&format!("\\{n} ->")),
                "filler `{}` binds `{n}`, which a skeleton puts in scope",
                f.name
            );
        }
    }
}

/// A name is a cell's identity in a report, and a skeleton substitutes its filler once.
#[test]
fn names_are_unique_and_each_skeleton_has_one_hole() {
    let mut names = std::collections::BTreeSet::new();
    for s in &skeletons() {
        assert!(names.insert(s.name), "two skeletons are named `{}`", s.name);
        assert_eq!(
            s.body.matches("{}").count(),
            1,
            "skeleton `{}` has other than one hole",
            s.name
        );
    }
    let mut names = std::collections::BTreeSet::new();
    for f in &fillers() {
        assert!(names.insert(f.name), "two fillers are named `{}`", f.name);
    }
}

/// Every filler sits in some hole, every skeleton has a cell, and every skeleton binder is
/// read by some filler, so no row of either table is dead weight.
#[test]
fn every_filler_and_binder_is_reached() {
    let (skeletons, fillers) = (skeletons(), fillers());
    for f in &fillers {
        assert!(
            skeletons.iter().any(|s| !placements(s, f).is_empty()),
            "filler `{}` fits no hole",
            f.name
        );
    }
    for s in &skeletons {
        assert!(
            fillers.iter().any(|f| !placements(s, f).is_empty()),
            "skeleton `{}` has no cell",
            s.name
        );
        for (i, (binder, _)) in s.scope.iter().enumerate() {
            assert!(
                fillers
                    .iter()
                    .any(|f| placements(s, f).iter().any(|p| p.contains(&i))),
                "no filler reads `{binder}` in skeleton `{}`",
                s.name
            );
        }
    }
}

/// A filler names its binders through [`PLACEHOLDERS`], so it can read at most that many.
#[test]
fn no_filler_reads_more_binders_than_can_be_named() {
    for f in &fillers() {
        assert!(
            f.needs.len() <= PLACEHOLDERS.len(),
            "filler `{}` reads {} binders and only {} can be named",
            f.name,
            f.needs.len(),
            PLACEHOLDERS.len(),
        );
    }
}

#[test]
fn a_message_stem_drops_what_varies_per_program() {
    let stem = message_stem;
    assert_eq!(
        stem(r#"[Conversion(Unsupported("unrecognised Var(i) in λ-free CCL"))]"#),
        stem(r#"[Conversion(Unsupported("unrecognised Var(q) in λ-free CCL"))]"#),
    );
    assert_eq!(
        stem(
            "[Infer { error: Type mismatch for this call: expected 0..3, found Int, span: None }]"
        ),
        "Infer: Type mismatch for this call: expected #..#, found Int",
    );
    assert_eq!(
        stem("FanIn pairs collections over 1 ambient level(s), got Fn(String → Int) and Int"),
        stem("FanIn pairs collections over 1 ambient level(s), got Fn(0..3 → Int) and Int"),
    );
    assert_ne!(
        stem(r#"[Conversion(Unsupported("unrecognised Var(i) in λ-free CCL"))]"#),
        stem(r#"[Conversion(Unsupported("a list element must be a constant"))]"#),
    );
    assert_eq!(
        stem(
            r#"[Lower(Unsupported { span: Span { start: 1, end: 2 }, message: "a list element must be a constant" })]"#
        ),
        "Lower: a list element must be a constant",
    );
    // The distinguishing tail survives a parenthesized aside.
    assert_ne!(
        stem(
            "Only higher-order combinators (map, const, zip) can take an input operator; found input for non-combinator curry"
        ),
        stem(
            "Only higher-order combinators (map, const, zip) can take an input operator; found input for non-combinator zip"
        ),
    );
    assert_eq!(
        stem("an unnamed function's codomain references it"),
        "an unnamed function's codomain references it"
    );
}

/// Run every cell, and answer each cell's outcome.
///
/// Two pairs can spell one program (`feed/sum_lit` is `aggregate_arg/list_lit`); it runs once,
/// and every cell that spells it takes its outcome. The programs are independent, so they run on
/// a thread per core.
fn run_cells(run: fn(&str) -> Dispatched) -> BTreeMap<String, Outcome> {
    // A panic inside `compare` is an outcome, so the default hook's backtrace is noise
    // there; `quiet_panics` mutes the calling thread's panics only, so each worker mutes its
    // own and the other tests' still print.
    let show = std::env::var("PAIRS_SHOW_PANICS").is_ok();
    let (skeletons, fillers) = (skeletons(), fillers());
    let mut cells: Vec<(String, String)> = Vec::new();
    for s in &skeletons {
        for f in &fillers {
            for placement in placements(s, f) {
                cells.push((cell_name(s, f, &placement), program(s, f, &placement)));
            }
        }
    }
    let programs: Vec<&String> = cells
        .iter()
        .map(|(_, source)| source)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let outcomes: std::sync::Mutex<BTreeMap<&String, Outcome>> = Default::default();
    let workers = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(source) =
                    programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let compare_cell = || compare(source, source, run);
                    let outcome = if show {
                        compare_cell()
                    } else {
                        quiet_panics::quietly(compare_cell)
                    };
                    outcomes
                        .lock()
                        .expect("no worker panics outside `compare`")
                        .insert(source, outcome);
                }
            });
        }
    });
    let outcomes = outcomes
        .into_inner()
        .expect("no worker panics outside `compare`");

    cells
        .iter()
        .map(|(cell, source)| (cell.clone(), outcomes[source].clone()))
        .collect()
}

/// The comparison can see a disagreement: two programs whose values differ are compared, one
/// through each side, as one program's two answers would be.
#[test]
fn the_comparison_discriminates() {
    let outcome = compare(
        indoc! {r#"
            out = test_sink()
            out << 1
        "#},
        indoc! {r#"
            out = test_sink()
            out << 2
        "#},
        dispatch,
    );
    assert!(
        matches!(outcome, Outcome::Disagrees { .. }),
        "expected a disagreement, got {outcome:?}"
    );
}

/// One side nesting the other under a key is one cause whatever is nested: the signature names
/// the key and leaves the nested values out.
#[test]
fn a_disagreement_is_keyed_by_its_structure_not_its_values() {
    let value = |source: &str| {
        chl_interp::run(&indoc::formatdoc!(
            r#"
            out = test_sink()
            out <<= {source}
            "#
        ))
        .expect("the program runs")
        .remove("out")
        .expect("sink `out`")
    };
    let nested = |source: &str| {
        chl_interp::run(&indoc::formatdoc!(
            r#"
            out = test_sink()
            out << {source}
            "#
        ))
        .expect("the program runs")
        .remove("out")
        .expect("sink `out`")
    };
    let key = |source: &str| difference_signature(&value(source), &nested(source));
    assert_eq!(key("[7]"), key("[1, 2, 3]"));
    assert_eq!(key("[7]"), key(r#"map([("a", 1)])"#));
    assert_eq!(
        key("[7]"),
        "interpreted nests the compiled value under the key ()"
    );
    // Values of one shape have no structure to group by, so their values stay apart.
    assert_ne!(
        difference_signature(&value("[1]"), &value("[2]")),
        difference_signature(&value("[1]"), &value("[3]")),
    );
}

/// The source of the cell `name`.
fn cell_program(name: &str) -> String {
    let (skeletons, fillers) = (skeletons(), fillers());
    skeletons
        .iter()
        .flat_map(|s| fillers.iter().map(move |f| (s, f)))
        .flat_map(|(s, f)| placements(s, f).into_iter().map(move |p| (s, f, p)))
        .find(|(s, f, p)| cell_name(s, f, p) == name)
        .map(|(s, f, p)| program(s, f, &p))
        .unwrap_or_else(|| panic!("no cell is named `{name}`"))
}

#[test]
fn nested_comprehension_finishes_its_row_shaped_root_loops() {
    let source = cell_program("raise_in_nested_comp/int_lit");
    assert_eq!(classify(&source), Outcome::Agrees);
}

#[test]
fn nested_folds_keep_released_ancestors_released() {
    for cell in [
        "three_loop_feed_writing_every_loop/binder_in_nested_comp[i]",
        "three_loop_feed_writing_every_loop/binder_in_nested_comp[q]",
    ] {
        assert_eq!(classify(&cell_program(cell)), Outcome::Agrees, "{cell}");
    }
}

/// Each [`UNDEFINED`] cell is refused by the interpreter, which is its answer.
#[test]
fn undefined_cells_are_refused_by_the_interpreter() {
    for (cell, why) in UNDEFINED {
        let interpreted = run_interpreted(&cell_program(cell));
        assert!(
            interpreted.is_err(),
            "`{cell}` ({why}) has an interpreted value: {interpreted:?}"
        );
    }
}

/// Every [`BROKEN`] entry names a cell, once, in order, none is an [`UNDEFINED`] cell, and
/// each records a kind of failure.
#[test]
fn broken_names_cells() {
    let (skeletons, fillers) = (skeletons(), fillers());
    let cells: std::collections::BTreeSet<String> = skeletons
        .iter()
        .flat_map(|s| fillers.iter().map(move |f| (s, f)))
        .flat_map(|(s, f)| {
            placements(s, f)
                .into_iter()
                .map(move |p| cell_name(s, f, &p))
        })
        .collect();
    for (skeleton, filler, kind) in BROKEN {
        let cell = format!("{skeleton}/{filler}");
        assert!(
            cells.contains(&cell),
            "`{cell}` is in BROKEN but is not a cell"
        );
        assert!(
            !is_undefined(&cell),
            "`{cell}` is in both BROKEN and UNDEFINED"
        );
        assert!(
            Outcome::KINDS.contains(kind) && *kind != Outcome::Agrees.kind(),
            "`{cell}` is in BROKEN as `{kind}`, which is not a kind of failure"
        );
    }
    assert!(
        BROKEN
            .windows(2)
            .all(|w| (w[0].0, w[0].1) < (w[1].0, w[1].1)),
        "BROKEN is not sorted, or lists a cell twice"
    );
}

#[test]
fn a_grouping_lambda_can_filter_on_its_parameter_and_an_enclosing_loop() {
    for cell in [
        "lambda_body_in_loop/two_binders_both_filter[e,i]",
        "lambda_body_in_loop/two_binders_both_filter[i,e]",
        "lambda_body_in_loop/two_binders_corr_filter[i,e]",
        "lambda_body_in_loop/two_binders_in_filter[e,i]",
        "lambda_body_in_loop/two_binders_in_filter[i,e]",
    ] {
        assert_eq!(classify(&cell_program(cell)), Outcome::Agrees, "{cell}");
    }
}

#[test]
fn grid_agrees() {
    // The grid checks language semantics. Focused cases above and in `differential_interp`
    // compare one-row and whole-input morsels.
    let outcomes = run_cells(|source| run_dispatched(source, 8));
    let failures: Vec<String> = outcomes
        .iter()
        // An undefined cell's answer is the interpreter's refusal, which its own test checks.
        .filter(|(cell, outcome)| {
            **outcome != Outcome::Agrees && !is_undefined(cell) && broken_kind(cell).is_none()
        })
        .map(|(cell, outcome)| format!("{cell}\t{}\t{}", outcome.kind(), outcome.detail()))
        .collect();
    // A fix makes a broken cell agree, which removes its entry; any other change of kind is a
    // regression the entry would hide.
    let changed: Vec<String> = outcomes
        .iter()
        .filter_map(|(cell, outcome)| {
            let kind = broken_kind(cell)?;
            (outcome.kind() != kind)
                .then(|| format!("{cell}\t{kind} -> {}\t{}", outcome.kind(), outcome.detail()))
        })
        .collect();
    assert!(
        failures.is_empty() && changed.is_empty(),
        "cells outside BROKEN that do not agree:\n{}\n\
         cells in BROKEN whose outcome is not the kind it records (remove one that agrees):\n{}",
        failures.join("\n"),
        changed.join("\n")
    );
}

#[test]
fn nested_grouping_in_a_key_keeps_its_witness_scope() {
    let failures: Vec<_> = [
        "lambda_body/groupby_sum",
        "lambda_body_in_loop/groupby_sum",
        "nominal_key_groupby/groupby_sum",
        "nominal_key_guard/groupby_sum",
    ]
    .into_iter()
    .filter_map(|cell| {
        let outcome = classify(&cell_program(cell));
        (!matches!(outcome, Outcome::Agrees))
            .then(|| format!("{cell}: {}: {}", outcome.kind(), outcome.detail()))
    })
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_map_fed_through_nested_loops_keeps_its_keys() {
    for filler in ["map_arrow", "map_lit"] {
        let cell = format!("four_loop_collection_feed_in_mut_loop/{filler}");
        let outcome = classify(&cell_program(&cell));
        assert_eq!(outcome, Outcome::Agrees, "{cell}: {}", outcome.detail());
    }
}

/// The whole grid, for choosing what to fix next: the failures by cause, most cells first.
#[test]
#[ignore = "a report for prioritizing fixes, not a check: run with --ignored --nocapture"]
fn full_grid() {
    let outcomes = run_cells(dispatch);

    let mut tally: BTreeMap<&str, usize> = BTreeMap::new();
    let mut by_cause: BTreeMap<(&str, String), Vec<&str>> = BTreeMap::new();
    for (cell, outcome) in &outcomes {
        *tally.entry(outcome.kind()).or_default() += 1;
        if *outcome == Outcome::Agrees {
            continue;
        }
        // An undefined cell is reported apart, under the rule that leaves it undefined.
        if is_undefined(cell) {
            continue;
        }
        by_cause
            .entry((outcome.kind(), cause_key(outcome)))
            .or_default()
            .push(cell);
    }

    println!("\n=== {} cells ===", outcomes.len());
    for (kind, n) in &tally {
        println!("{kind:>16}: {n}");
    }
    let mut causes: Vec<_> = by_cause.into_iter().collect();
    causes.sort_by_key(|(_, cells)| std::cmp::Reverse(cells.len()));
    println!("\n=== {} causes ===", causes.len());
    for ((kind, cause), cells) in &causes {
        let sample: Vec<&str> = cells.iter().take(3).copied().collect();
        println!(
            "{:>4} {kind:<15} {cause}\n       e.g. {}",
            cells.len(),
            sample.join(", ")
        );
        // The key leaves out what varies per cell; the first sample shows it.
        let first = outcomes[cells[0]].detail();
        if first != cause {
            println!("       {}: {first}", cells[0]);
        }
    }
    println!("\n=== {} undefined by the spec ===", UNDEFINED.len());
    for (cell, why) in UNDEFINED {
        println!(
            "{cell}: {why}\n       {}: {}",
            outcomes[*cell].kind(),
            outcomes[*cell].detail()
        );
    }
}
