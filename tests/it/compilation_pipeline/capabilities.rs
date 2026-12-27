//! What a function requires and causes, as inference collects it and a module's interface
//! prints it (`docs/chl-spec.md`, "6.9 Capabilities";
//! `src/ccl/design/type-inference.md`, "Capability variables").

use std::time::Duration;

use cambra::ccl::context::{GlobalContext, check_program};
use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::check_scalar;
use super::modules::program;

/// The members the cases below share: a root cell, a feed, functions
/// that commit a transaction, and a higher-order function.
const PRELUDE: &str = indoc! {"
    stock: Cell(Int) := 10
    out: Feed(_)

    pub def take(n: Int):
        with begin():
            stock := stock - n

    pub def taken(n: Int) => Int:
        take(n)
        n

    def apply(f, x):
        f(x)
"};

/// The interface `code`, checked as a module, prints.
fn interface_of(code: &str) -> String {
    check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"))
}

#[test]
fn stdin_acquisition_requires_observe_world() {
    let interface = interface_of(indoc! {r#"
        import std::io::stdin
        pub def input():
            stdin::lines()
        pub def count(lines: stdin::StdinPositions |=> String):
            sum([1 for line in lines])
    "#});
    let input = interface
        .lines()
        .find(|line| line.starts_with("pub input:"))
        .expect("input contract");
    assert!(input.contains("requires ObserveWorld"), "{interface}");
    let count = interface
        .lines()
        .find(|line| line.starts_with("pub count:"))
        .expect("count contract");
    assert!(!count.contains("ObserveWorld"), "{interface}");
}

#[test]
fn stdout_writers_cause_affect_world() {
    let interface = interface_of(indoc! {r#"
        import std::io::stdout
        pub def write(text: String):
            stdout::write(text)
        pub def writeln(line: String):
            stdout::writeln(line)
    "#});
    for name in ["write", "writeln"] {
        assert!(
            interface.contains(&format!("pub {name}: String => {{}} causes AffectWorld")),
            "{interface}"
        );
    }
}

#[test]
fn a_trait_function_that_raises_prints_its_clause() {
    let interface = interface_of(indoc! {"
        pub trait Fail(T):
            def fail(t: T) => Int causes Raise(Int)
    "});
    assert!(
        interface.contains("fail: T => Int causes Raise(Int)"),
        "{interface}"
    );
}

#[test]
fn raising_a_function_with_an_ordering_requirement_reports_an_error() {
    let errors = errors_of(indoc! {"
        def each(xs, g):
            for x in xs:
                g(x)
        raise each
    "});
    assert!(errors.contains("holds a function"), "{errors}");
}

#[test]
fn a_trait_function_with_a_conditional_requirement_prints_its_clause() {
    let interface = interface_of(indoc! {"
        pub trait Each(C):
            Writes <: Effect
            def each(P, c: C, xs: P |=> Int) => Int requires OrderableIfRequiredBy(P, Writes) causes Writes
    "});
    assert!(interface.contains("OrderableIfRequiredBy"), "{interface}");
}

/// The errors checking `code` as a module reports, rendered.
fn errors_of(code: &str) -> String {
    match check_program(&mut GlobalContext::default(), &program(code, &[])) {
        Ok(interface) => panic!("expected an error, got:\n{interface}"),
        Err(errors) => format!("{errors:?}"),
    }
}

/// The clauses after the codomain of `member`'s contract, as `cambra check` prints it: from its
/// `requires` or, without one, its `causes`. A parameter's or a codomain's own clauses are in
/// parentheses, so the contract's are the first outside every bracket.
fn clauses_of(code: &str, member: &str) -> String {
    let interface = interface_of(&format!("{PRELUDE}\n{code}"));
    let prefix = format!("pub {member}: ");
    let line = interface
        .lines()
        .find(|l| l.starts_with(&prefix))
        .unwrap_or_else(|| panic!("no `{member}` in the interface:\n{interface}"));
    let mut depth = 0usize;
    for (at, c) in line.char_indices() {
        match c {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            ' ' if depth == 0
                && (line[at..].starts_with(" requires ") || line[at..].starts_with(" causes ")) =>
            {
                return line[at + 1..].to_owned();
            }
            _ => {}
        }
    }
    String::new()
}

#[rstest]
#[timeout(Duration::from_secs(10))]
// A `with begin():` block commits, and its write is of the module's own state, which the
// interface writes `Module::*` since no other module names the private `stock`.
#[case(
    "",
    "take",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A feed names the feed it appends to.
#[case(
    indoc! {"
        pub def report(n: Int):
            out << n
    "},
    "report",
    "causes Append(out)"
)]
// A call does what its callee does.
#[case(
    indoc! {"
        pub def twice(n: Int):
            take(n)
            take(n)
    "},
    "twice",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A loop body runs where the loop stands, and so does a comprehension's element. The loop's
// element is `out`'s, which no use in the module decides.
#[case(
    indoc! {"
        pub def report_all(xs):
            for x in xs:
                out << x
    "},
    "report_all",
    "requires r: Iterable(A), r::Elements <: B |=> ‹?1› causes Append(out)"
)]
#[case(
    indoc! {"
        pub def take_listed(xs):
            [take(x) for x in xs]
    "},
    "take_listed",
    "requires r: Iterable(A), r::Elements <: C |=> D, ReadCell(Module::*) causes RunTransaction, \
     WriteCell(Module::*)"
)]
// Each use of a polymorphic function collects its own capabilities, so a call that passes it a
// committing function commits and one that passes it a pure function does not.
#[case(
    indoc! {"
        pub def committing_use(x: Int):
            apply(take, x)
    "},
    "committing_use",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
#[case(
    indoc! {"
        pub def committing_use(x: Int):
            apply(take, x)
        pub def pure_use(x: Int):
            apply(\\y -> y + 1, x)
    "},
    "pure_use",
    ""
)]
// A variable a function's body binds is the function's own, so writing it is no effect of
// the function's.
#[case(
    indoc! {"
        pub def total(xs):
            t := 0
            for x in xs:
                t += x
            t
    "},
    "total",
    "requires r: Iterable(A), r::Elements <: C |=> D, r1: Addable(B ∨ Int, D), r1::Output <: B, \
     Orderable(C, C)"
)]
#[case(
    indoc! {"
        pub def local_feed(xs):
            g: Feed(_)
            for x in xs:
                g << x
            sum(g)
    "},
    "local_feed",
    "requires r: Iterable(A), r::Elements <: B |=> Int"
)]
// A `Mut` parameter's history is its argument's, so the call writes the argument: the
// caller's own variable here, which is no effect of the caller's…
#[case(
    indoc! {"
        def inc(x: Mut(Int)):
            x += 1
        pub def counted(xs):
            c := 0
            for x in xs:
                inc(&c)
            c
    "},
    "counted",
    "requires r: Iterable(A), r::Elements <: B |=> C, Orderable(B, B)"
)]
// …and a root cell there, which is.
#[case(
    indoc! {"
        def bump(x: Mut(Int)):
            x += 1
        pub def bump_stock(n: Int):
            with begin():
                bump(&stock)
    "},
    "bump_stock",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A written clause is a lower bound: the body adds what it does, and a call sees what the
// clause lists whether or not the body does it.
#[case(
    indoc! {"
        pub def report(n: Int) causes AffectWorld:
            out << n
    "},
    "report",
    "causes Append(out), AffectWorld"
)]
#[case(
    indoc! {"
        pub def later(n: Int) causes RunTransaction:
            n
    "},
    "later",
    "causes RunTransaction"
)]
// `only` makes the clause an upper bound that the body meets.
#[case(
    indoc! {"
        pub def take_only(n: Int) causes only WriteCell(stock), RunTransaction:
            take(n)
    "},
    "take_only",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A written function type's clauses are exact, so a function meeting them is passed, and the
// call does what the type states.
#[case(
    indoc! {"
        def call_with(f: (Int => Int requires ReadCell(stock) causes WriteCell(stock), RunTransaction), x: Int):
            f(x)
        pub def call_taken(n: Int):
            call_with(taken, n)
    "},
    "call_taken",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A parameter's `_` is what each call passes.
#[case(
    indoc! {"
        def call_with(f: (Int => Int requires _ causes _), x: Int):
            f(x)
        pub def via_hole(n: Int):
            call_with(taken, n)
    "},
    "via_hole",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A declared parameter is what each call passes.
#[case(
    indoc! {"
        def call_all(R <: Context, E <: Effect, f: (Int => Int requires R causes E), x: Int) causes only E:
            f(x)
        pub def via_param(n: Int):
            call_all(taken, n)
    "},
    "via_param",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
// A `let` annotation's `_` is what its value fills.
#[case(
    indoc! {"
        g: Int => Int requires _ causes _ = taken
        pub def via_g(n: Int):
            g(n)
    "},
    "via_g",
    "requires ReadCell(Module::*) causes RunTransaction, WriteCell(Module::*)"
)]
fn a_contract_states_what_the_function_causes(
    #[case] code: &str,
    #[case] member: &str,
    #[case] expected: &str,
) {
    assert_eq!(clauses_of(code, member), expected);
}

/// A function type with clauses is parenthesized where another type follows it, in a tuple, or
/// where clauses after it would read as its own: those of an arrow whose codomain it is.
#[rstest]
#[case::a_codomain(
    indoc! {"
        pub def make(n: Int):
            out << n
            take
    "},
    "pub make: Int => (Int => {} requires ReadCell(Module::*) causes RunTransaction, \
     WriteCell(Module::*)) causes Append(out)"
)]
#[case::a_tuple_component(
    indoc! {"
        pub def pair(n: Int):
            (take, n)
    "},
    "pub pair: Int => {(Int => {} requires ReadCell(Module::*) causes RunTransaction, \
     WriteCell(Module::*)), Int}"
)]
fn a_function_type_with_clauses_is_parenthesized(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(&format!("{PRELUDE}\n{code}"));
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// Borrowed Feed parameters retain their target's effects. Bindings and product fields
/// contain ordinary collection reads and carry no append effect.
#[rstest]
#[case::an_unannotated_parameter(
    indoc! {"
        def emit(o, v: Int):
            o << v
        pub def emit_out(v: Int):
            emit(&out, v)
    "},
    "emit_out",
    "causes Append(out)"
)]
#[case::an_alias(
    indoc! {"
        pub def via_alias(v: Int):
            log = out
            sum(log) + v
    "},
    "via_alias",
    ""
)]
#[case::a_projection(
    indoc! {"
        pub def via_tuple(v: Int):
            p = (out, v)
            q = p.0
            sum(q) + v
    "},
    "via_tuple",
    ""
)]
// An annotated parameter is tracked: its capability is its argument's.
#[case::an_annotated_parameter(
    indoc! {"
        def emit(o: Feed(Int), v: Int):
            o << v
        pub def emit_out(v: Int):
            emit(&out, v)
    "},
    "emit_out",
    "causes Append(out)"
)]
fn feed_borrows_keep_effects_and_reads_are_values(
    #[case] code: &str,
    #[case] member: &str,
    #[case] expected: &str,
) {
    assert_eq!(clauses_of(code, member), expected);
}

/// A function ending in a mutable variable reads it, whatever `let`s come before the mention
/// (`docs/chl-spec.md`, "8.3 Reads").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_mention(indoc! {"
    pub def peek():
        stock
"})]
#[case::a_mention_after_a_let(indoc! {"
    pub def peek():
        y = 1
        stock
"})]
fn a_function_ending_in_a_variable_reads_it(#[case] code: &str) {
    assert_eq!(
        clauses_of(code, "peek"),
        "requires Transaction, ReadCell(Module::*)"
    );
}

/// A written type's refinement predicate that reads a root cell makes the type one
/// per version, so the function it stands in requires a transaction to supply the version, in
/// every position and whatever the body holds. The type grants no access, so the function does
/// not read the variable (`src/ccl/design/type-inference.md`, "Capabilities on every
/// expression").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_parameter_and_a_body_holding_no_variable(indoc! {"
    pub def f(n: {Int where _ < stock}) => Int:
        0
"})]
#[case::a_parameter_and_a_body_mentioning_it(indoc! {"
    pub def f(n: {Int where _ < stock}) => Int:
        n
"})]
#[case::a_parameter_and_a_body_holding_a_variable(indoc! {"
    pub def f(n: {Int where _ < stock}) => Int:
        apply(\\y -> y, 0)
"})]
#[case::a_let(indoc! {"
    pub def f(m: {Int where _ < stock}) => Int:
        k: {Int where _ < stock} = m
        k
"})]
fn a_type_reading_a_transactional_variable_requires_a_transaction(#[case] code: &str) {
    assert_eq!(clauses_of(code, "f"), "requires Transaction");
}

/// A `with begin():` block supplies the version a call's parameter types read.
#[test]
fn a_block_supplies_the_version_of_a_parameter_type() {
    let code = indoc! {"
        pub def gated(n: {Int where _ < stock or True}) => Int:
            0
        pub def caller():
            with begin():
                stock := gated(1)
    "};
    assert_eq!(
        clauses_of(code, "caller"),
        "causes RunTransaction, WriteCell(Module::*)"
    );
}

/// A written type's refinement predicate that reads an induction variable reads it where the type
/// stands, as a read in the body does, so a public function's parameter type may not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_parameter(indoc! {"
    t := 0
    pub def g(n: {Int where _ <= t or True}) => Int:
        n
"})]
#[case::a_let(indoc! {"
    t := 0
    pub def g(m: Int) => Int:
        k: {Int where _ <= t or True} = m
        k
"})]
fn a_type_reading_an_induction_variable_reads_it(#[case] code: &str) {
    let errors = errors_of(&format!("{PRELUDE}\n{code}"));
    assert!(
        errors.contains("`g` is public and its type has `Read(t)`"),
        "{errors}"
    );
}

/// A type causes nothing, so a refinement predicate that does is refused at what it causes.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_parameter(indoc! {"
    pub def f(n: {Int where _ < taken(1) or True}) => Int:
        0
"})]
#[case::a_let(indoc! {"
    pub def f(m: Int) => Int:
        k: {Int where _ < taken(1) or True} = m
        k
"})]
fn a_predicate_that_causes_something_is_refused(#[case] code: &str) {
    let errors = errors_of(&format!("{PRELUDE}\n{code}"));
    assert!(
        errors.contains(
            "this causes `WriteCell(stock)` inside a refinement predicate, which is part of a type \
             and causes nothing"
        ),
        "{errors}"
    );
}

/// A function whose capabilities are what a function argument's are is polymorphic in them, and
/// its contract names each part a written clause leaves open (`docs/chl-spec.md`, "Writing
/// requirements and effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_called_parameter(
    indoc! {"
        pub def call(f, x):
            f(x)
    "},
    "pub call: forall (A, B, R <: Context, E <: Effect) ((A => B requires R causes E), A) => \
     B requires R causes E"
)]
#[case::a_hole_in_a_written_parameter_type(
    indoc! {"
        pub def call_with(f: (Int => Int causes _), x: Int):
            f(x)
    "},
    "pub call_with: forall (E <: Effect) ((Int => Int causes E), Int) => Int causes E"
)]
#[case::a_parameter_called_twice(
    indoc! {"
        pub def twice(f, x: Int) => Int:
            f(f(x))
    "},
    "pub twice: forall (R <: Context, E <: Effect) ((Int => Int requires R causes E), Int) => Int \
     requires R causes E"
)]
#[case::a_parameter_never_called(
    indoc! {"
        pub def keep(f, x: Int):
            x
    "},
    "pub keep: forall (A) (A, Int) => Int"
)]
#[case::a_returned_function(
    indoc! {"
        pub def compose(f, g):
            \\x -> g(f(x))
    "},
    "pub compose: forall (A, B, C, R <: Context, E <: Effect, R1 <: Context, E1 <: Effect) \
     ((A => B requires R causes E), (B => C requires R1 causes E1)) => A => C requires R, R1 \
     causes E, E1"
)]
#[case::a_declared_effect_parameter(
    indoc! {"
        pub def call_all(E <: Effect, f: (Int => Int causes E), x: Int) causes only E:
            f(x)
    "},
    "pub call_all: forall (E <: Effect) ((Int => Int causes E), Int) => Int causes E"
)]
#[case::a_requirement_its_block_discharges(
    indoc! {"
        stock: Cell(Int) := 10
        pub def with_txn(R <: Context, f: (Int => Int requires R, Transaction), x: Int) requires only R:
            with begin():
                stock := f(x)
    "},
    "pub with_txn: forall (R <: Context) ((Int => Int requires Transaction, R), Int) => {} \
     requires R causes RunTransaction, WriteCell(Module::*)"
)]
#[case::a_declared_requirement_parameter(
    indoc! {"
        pub def with_ctx(R <: Context, f: (Int => Int requires R), x: Int) requires only R:
            f(x)
    "},
    "pub with_ctx: forall (R <: Context) ((Int => Int requires R), Int) => Int requires R"
)]
#[case::a_raised_nominal_type(
    indoc! {"
        pub type Negative = {qty: Int}
        pub def checked(qty: Int):
            if qty < 0:
                raise Negative::new((qty=qty))
            qty
    "},
    "pub checked: Int => Int causes Raise(main::Negative)"
)]
#[case::an_exception_the_definition_catches(
    indoc! {"
        pub def recover(E <: Effect, f: (Int => Int causes E, Raise(Int)), x: Int) => Int causes only E:
            try:
                f(x)
            except Int as e:
                e + 1
    "},
    "pub recover: forall (E <: Effect) ((Int => Int causes Raise(Int), E), Int) => Int causes E"
)]
#[case::a_raised_parameter(
    indoc! {"
        pub def f(x):
            raise x
    "},
    "pub f: forall (A, B) A => B causes Raise(A)"
)]
#[case::a_type_parameter_caught_by_itself(
    indoc! {"
        pub def g(A, x: A) => Int:
            try:
                raise x
            except A:
                1
    "},
    "pub g: forall (A) A => Int"
)]
#[case::a_raised_collection(
    indoc! {"
        pub def h(x: Int) => Int:
            if x > 1:
                raise [x, x]
            x
    "},
    "pub h: Int => Int causes Raise(Array(2, Int))"
)]
fn a_contract_names_the_effects_an_argument_brings(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(code);
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// A printed contract is an annotation a program can write: a function type with clauses in a
/// tuple is parenthesized, so the comma after it ends its clause.
#[test]
fn a_printed_contract_annotates_its_definition() {
    check_scalar(
        indoc! {"
            def call_with(f: (Int => Int causes _), x: Int):
                f(x)
            g: forall (E <: Effect) ((Int => Int causes E), Int) => Int causes E = call_with
            g(\\y -> y + 1, 4)
        "},
        Value::int(5),
    );
}

/// A clause bounding what a function may require or cause refuses a body or an argument that
/// exceeds it, and a clause naming no variable of the kind it takes is refused
/// (`docs/chl-spec.md`, "Writing requirements and effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::beyond_only(
    indoc! {"
        def f(n: Int) causes only RunTransaction:
            with begin():
                stock := stock - n
            n
    "},
    "this has `WriteCell(stock)`, which the definition's clause"
)]
#[case::beyond_nothing(
    indoc! {"
        def f(n: Int) causes nothing:
            out << n
            n
    "},
    "this has `Append(out)`, which the definition's clause"
)]
#[case::an_inferred_trait_requirement(
    indoc! {"
        def add(a, b) requires nothing:
            a + b
    "},
    "Addable(A, B)"
)]
// An ordering requirement over positions inference typed names them as the printed contract
// does, beside the requirement on the source it loops over.
#[case::an_inferred_ordering_requirement(
    indoc! {"
        def each(E <: Effect, f: (Int => Int causes E), xs) requires nothing causes E:
            for x in xs:
                f(x)
            0
    "},
    "this has `OrderableIfRequiredBy(B, E)`, which the definition's clause"
)]
#[case::the_source_of_an_inferred_ordering_requirement(
    indoc! {"
        def each(E <: Effect, f: (Int => Int causes E), xs) requires nothing causes E:
            for x in xs:
                f(x)
            0
    "},
    "this has `r: Iterable(A), r::Elements <: B |=> Int`, which the definition's clause"
)]
#[case::an_argument_beyond_a_written_type(
    indoc! {"
        def call_with(f: Int => Int, x: Int):
            f(x)
        call_with(taken, 1)
    "},
    "this has `ReadCell(stock)`, which the function type it must have does not state"
)]
#[case::beyond_a_parameter(
    indoc! {"
        def f(E <: Effect, g: (Int => Int causes E), n: Int) causes only E:
            out << n
            g(n)
    "},
    "this has `Append(out)`, which the definition's clause"
)]
// A function nested in a `def` writing the `def`'s `Mut` parameter writes it: the parameter is
// in scope where the nested function stands, and only the `def`'s boundary ends its history.
#[case::a_nested_write_of_an_enclosing_parameter(
    indoc! {"
        def outer(p: Mut(Int)):
            def inner(n: Int) causes only RunTransaction:
                p += n
            inner(1)
    "},
    "this has `Write(p)`, which the definition's clause"
)]
#[case::a_name_bound_nowhere(
    indoc! {"
        def f(n: Int) causes Write(nope):
            n
    "},
    "`Write(nope)` names no variable in scope"
)]
#[case::a_feed_written(
    indoc! {"
        def f(n: Int) causes Write(out):
            n
    "},
    "`Write(out)` names no variable in scope"
)]
fn a_clause_refuses_what_exceeds_it(#[case] code: &str, #[case] needle: &str) {
    let errors = super::modules::compile_errors(&program(&format!("{PRELUDE}\n{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A `_` in a parameter's type whose capabilities reach a bounded clause of the `def` takes
/// that bound, so the contract states it and a use passing more is refused at the call.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::nothing(
    indoc! {"
        pub def p(f: (Int => Int causes _), x: Int) => Int causes nothing:
            f(x)
    "},
    "pub p: (Int => Int, Int) => Int"
)]
#[case::a_listed_effect(
    indoc! {"
        pub def q(f: (Int => Int causes _), x: Int) => Int causes only Append(out):
            f(x)
    "},
    "pub q: ((Int => Int causes Append(out)), Int) => Int causes Append(out)"
)]
#[case::what_a_block_discharges(
    indoc! {"
        pub def r(f: (Int => Int requires _), x: Int) => Int requires nothing:
            with begin():
                stock := f(x)
            x
    "},
    "pub r: ((Int => Int requires Transaction), Int) => Int causes RunTransaction, \
     WriteCell(Module::*)"
)]
#[case::a_clause_variable(
    indoc! {"
        pub def s(E <: Effect, g: (Int => Int causes E), f: (Int => Int causes _), x: Int) => Int causes only E:
            g(f(x))
    "},
    "pub s: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes E), Int) => Int \
     causes E"
)]
fn a_hole_reaching_a_bounded_clause_takes_its_bound(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(&format!("{PRELUDE}\n{code}"));
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// A use passing a function beyond the bound a hole takes is refused at the call.
#[test]
fn an_argument_beyond_a_holes_bound_is_refused_at_the_call() {
    let code = indoc! {"
        def noisy(n: Int) => Int:
            out << n
            n
        def p(f: (Int => Int causes _), x: Int) => Int causes nothing:
            f(x)
        p(noisy, 1)
    "};
    let errors = super::modules::compile_errors(&program(&format!("{PRELUDE}\n{code}"), &[]));
    assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    assert!(
        errors.contains(
            "this has `Append(out)`, which the function type it must have does not state"
        ),
        "{errors}"
    );
    assert!(errors.contains("p(noisy, 1)"), "{errors}");
}

/// A capability beyond a written function type stops at that type, so an argument the type
/// refuses is reported once, at the call, and not again where the function is called.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_argument(indoc! {"
    def noisy(n: Int) => Int:
        out << n
        n
    def apply(f: Int => Int, x: Int) => Int causes nothing:
        f(x)
    apply(noisy, 1)
"})]
#[case::a_returned_function(indoc! {"
    def noisy(n: Int) => Int:
        out << n
        n
    def pick(n: Int) => (Int => Int) causes nothing:
        noisy
    def call_pick(n: Int) => Int causes nothing:
        pick(n)(n)
    call_pick(1)
"})]
fn a_capability_beyond_a_written_type_is_reported_once(#[case] code: &str) {
    let errors = super::modules::compile_errors(&program(&format!("{PRELUDE}\n{code}"), &[]));
    assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    assert!(
        errors.contains("which the function type it must have does not state"),
        "{errors}"
    );
}

/// A value that meets a written function type has that type: a later error that renders the
/// value's type renders what the written type states, not the capability it refused.
#[test]
fn a_value_past_a_written_type_renders_as_the_type() {
    let code = indoc! {"
        def noisy(n: Int) => Int:
            out << n
            n
        def pick(n: Int) => (Int => Int) causes nothing:
            noisy
        def call_pick(n: Int):
            pick(n)
        z: Bool = call_pick(1)
        z
    "};
    let errors = super::modules::compile_errors(&program(&format!("{PRELUDE}\n{code}"), &[]));
    assert_eq!(super::modules::report_count(&errors), 2, "{errors}");
    assert!(
        errors.contains("which the function type it must have does not state"),
        "{errors}"
    );
    assert!(
        errors.contains("annotated as Bool, but inferred as Int => Int\n"),
        "{errors}"
    );
}

/// A clause naming no variable is reported at the item naming it, which no node of the tree
/// stands for, rather than at the whole definition.
#[test]
fn a_clause_naming_no_variable_is_reported_at_the_clause() {
    let code = indoc! {"
        def f(n: Int) => Int causes Write(nope):
            n
        f(1)
    "};
    let Err(errors) = cambra::ccl::context::compile_program(
        &mut GlobalContext::default(),
        &cambra::ccl::load::LoadedProgram::test(code),
    ) else {
        panic!("expected a compile error");
    };
    let [cambra::ccl::context::CompileError::Infer { span, .. }] = errors.as_slice() else {
        panic!("expected one located inference error, got {errors:?}");
    };
    assert_eq!(&code[span.start..span.end], "Write(nope)");
}

/// A clause form this compiler does not implement yet, and one written where it cannot stand,
/// is refused where it is written.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_exception_without_its_type(
    indoc! {"
        def f(n: Int) causes Raise:
            n
    "},
    "`Raise` takes one type"
)]
#[case::an_effect_variable(
    indoc! {"
        def f(n: Int) causes E:
            n
    "},
    "`E` is not an effect"
)]
#[case::a_hole_under_only(
    indoc! {"
        def f(n: Int) causes only _:
            n
    "},
    "`only` makes a clause an upper bound"
)]
#[case::a_trait_requirement_in_a_function_type(
    indoc! {"
        def call_with(f: (Int => Int requires Orderable(Int, Int)), x: Int):
            f(x)
    "},
    "a function type's `requires` clause names only"
)]
#[case::a_clause_on_an_instance_function(
    indoc! {"
        type Count:
            count(n: Int)
        trait Twice(T):
            def twice(t: T) => T
        instance Twice(Count):
            def twice(t: Count) => Count causes RunTransaction:
                t
    "},
    "an instance's function requires and causes what its trait's signature states"
)]
#[case::a_parameter_in_the_other_clause(
    indoc! {"
        def f(R <: Context, g: (Int => Int causes R), n: Int):
            g(n)
    "},
    "`R` is bounded by `Context`, so it stands in a `requires` clause"
)]
#[case::a_bound_as_a_value_type(
    indoc! {"
        def f(x: Effect):
            x
    "},
    "`Effect` bounds a type parameter standing for a clause"
)]
fn an_unsupported_or_misplaced_clause_is_refused(#[case] code: &str, #[case] needle: &str) {
    let errors = super::modules::compile_errors(&program(&format!("{PRELUDE}\n{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A statement whose value nothing reads is evaluated only for what it causes, so one that causes
/// nothing is refused (`docs/chl-spec.md`, "4.8 Expression statement"), in every module of the
/// program: an expression statement, an `if`, a `match` or a `try` before its block's last
/// statement or at a module's top level, and a `for` loop in the same positions.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_pure_call(
    indoc! {"
        def f(x):
            x + 1
        f(3)
        2
    "},
    ""
)]
#[case::passing_a_pure_function_on(
    indoc! {"
        def inc(y):
            y + 1
        def apply(f, x):
            f(x)
        apply(inc, 2)
        2
    "},
    ""
)]
// A read causes nothing, so a statement that only reads a variable is inert in a polymorphic
// definition too, whose function parameter the statement does not call.
#[case::reading_a_variable_beside_a_parameter(
    indoc! {"
        cnt := 0
        def f(g, x):
            cnt + x
            g(x)
        f(\\y -> y, 1)
    "},
    ""
)]
#[case::arithmetic(
    indoc! {"
        x = 1
        x + 1
        2
    "},
    ""
)]
#[case::in_a_loop_body(
    indoc! {"
        cnt := 0
        for x in [1, 2]:
            x + 1
            cnt += x
        cnt
    "},
    ""
)]
#[case::in_a_loop_in_a_def(
    indoc! {"
        def total(xs):
            c := 0
            for x in xs:
                x + 1
                c += x
            c
        total([1, 2])
    "},
    ""
)]
#[case::in_a_run_module(
    indoc! {"
        run lib as l
        1
    "},
    indoc! {"
        visits: Cell(Int) := 0
        x = 1
        x + 1
    "}
)]
#[case::in_an_imported_function(
    indoc! {"
        import lib
        lib::f(1)
    "},
    indoc! {"
        pub def f(n):
            n + 1
            n
    "}
)]
// A call of a function the definition builds itself: what it causes is known there, and it
// causes nothing.
#[case::calling_a_function_the_definition_builds(
    indoc! {"
        def f(c, x):
            g = (\\y -> y) if c else (\\y -> y + 1)
            g(x)
            x
        f(True, 1)
    "},
    ""
)]
// A call of a parameter whose `causes _` the definition's own clause bounds to nothing: each use
// passes a function that causes nothing.
#[case::calling_an_open_clause_parameter_bounded_to_nothing(
    indoc! {"
        def each(f: (Int => Int causes _), x: Int) causes nothing:
            f(x)
            x
        each(\\y -> y + 1, 2)
    "},
    ""
)]
// A loop whose body only binds.
#[case::a_loop_that_only_binds(
    indoc! {"
        for i in [1, 2]:
            y = i + 1
        2
    "},
    ""
)]
// An `if` with no `else` whose branch only binds.
#[case::an_if_that_only_binds(
    indoc! {"
        out: Feed(_)
        if 1 > 0:
            y = 1
        out << 1
        sum(out)
    "},
    ""
)]
#[case::a_match_whose_arms_only_bind(
    indoc! {"
        v = `a(1) if 1 > 0 else `b(2)
        match v:
            case `a(n):
                y = n
            case `b(n):
                y = n + 1
        2
    "},
    ""
)]
// A `try` whose clause catches all its block raises, and does nothing.
#[case::a_try_that_causes_nothing(
    indoc! {"
        try:
            raise 3
        except Int as e:
            y = e
        2
    "},
    ""
)]
// Inside a `with begin():` block that writes: the block does something, and the `if` before its
// write does nothing.
#[case::an_if_in_a_transaction(
    indoc! {"
        b: Cell(Int) := 0
        for i in [1, 2]:
            with begin():
                if i > 1:
                    y = i
                b := b + i
        await_final(b)
    "},
    ""
)]
// A loop before a `match` arm's feed, beside an arm whose loop feeds.
#[case::a_loop_in_an_arm(
    indoc! {"
        vs = [`a(1) if x > 0 else `b(2) for x in [0]]
        out: Feed(_)
        for v in vs:
            match v:
                case `a(_):
                    for y in [10, 20]:
                        out << y
                case `b(_):
                    for z in [0, 0]:
                        y = z
                    out << 0
        sum(out)
    "},
    ""
)]
// A loop whose body only computes: the loop is refused, the outermost of it and its body's last
// statement, whose value nothing uses.
#[case::a_loop_whose_body_only_computes(
    indoc! {"
        for x in [1, 2]:
            x + 1
        2
    "},
    ""
)]
// A call of a function whose body ends in a loop that causes nothing: the loop is refused, and so
// is the call, which its function's type judges.
#[case::calling_a_function_whose_loop_causes_nothing(
    indoc! {"
        def emit(xs):
            for x in xs:
                y = x
        emit([1, 2])
        2
    "},
    ""
)]
// A loop ending a `match` arm whose `match` feeds: a loop's value is `()`, so nothing uses what
// it computes.
#[case::a_loop_ending_an_arm(
    indoc! {"
        vs = [`a(1) if x > 0 else `b(2) for x in [0]]
        out: Feed(_)
        for v in vs:
            match v:
                case `a(_):
                    for y in [10, 20]:
                        out << y
                case `b(_):
                    for z in [0, 0]:
                        y = z
        sum(out)
    "},
    ""
)]
// An expression ending a loop body: a loop's value is `()`, so nothing uses its body's.
#[case::an_expression_ending_a_loop_body(
    indoc! {"
        out: Feed(_)
        for n in [1, 2]:
            out << n
            n + 1
        sum(out)
    "},
    ""
)]
fn a_statement_that_causes_nothing_is_refused(#[case] root: &str, #[case] lib: &str) {
    let modules: &[(&str, &str)] = if lib.is_empty() { &[] } else { &[("lib", lib)] };
    let errors = super::modules::compile_errors(&program(root, modules));
    assert!(errors.contains("this statement causes nothing"), "{errors}");
}

/// A block's last statement is its block's value, so it is judged with the expression its block
/// belongs to, and not on its own (`docs/chl-spec.md`, "4.8 Expression statement"): each of these
/// statements feeds or writes, and the values its blocks end in are discarded with it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_if_ending_a_transaction(
    indoc! {"
        b: Cell(Int) := 0
        for i in [1, 2]:
            with begin():
                b := b + i
                if i > 1:
                    y = i
        await_final(b)
    "},
    3
)]
#[case::a_value_ending_a_transaction(
    indoc! {"
        b: Cell(Int) := 0
        for i in [1, 2]:
            with begin():
                b := b + i
                b
        await_final(b)
    "},
    3
)]
#[case::an_if_ending_a_discarded_branch(
    indoc! {"
        out: Feed(_)
        for x in [1, 2]:
            if x > 1:
                out << x
                if x > 5:
                    y = x
        sum(out)
    "},
    2
)]
#[case::a_value_a_discarded_if_selects(
    indoc! {"
        out: Feed(_)
        for n in [1, 2]:
            if n > 1:
                out << n
                n + 1
            else:
                0
        sum(out)
    "},
    2
)]
#[case::a_block_ending_a_discarded_branch(
    indoc! {"
        b: Cell(Int) := 100
        for r in [10, 20, 5]:
            if r > 7:
                with begin():
                    b := b - r
                    b
            else:
                0
        await_final(b)
    "},
    70
)]
fn a_blocks_last_statement_is_judged_with_its_block(#[case] root: &str, #[case] expected: i64) {
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(expected));
}

/// Of nested statements and `with begin():` blocks that cause nothing, only the outermost is
/// reported: removing it removes the others. A block runs a transaction, so a statement around
/// one is not inert.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_loop_in_a_loop(indoc! {"
    for i in [1, 2]:
        for j in [1, 2]:
            k = j
    2
"})]
#[case::an_expression_statement_in_a_loop(indoc! {"
    for i in [1, 2]:
        i + 1
    2
"})]
#[case::an_if_in_an_if(indoc! {"
    if 1 > 0:
        if 2 > 1:
            y = 1
    2
"})]
#[case::a_loop_in_an_arm_in_a_loop(indoc! {"
    for i in [1, 2]:
        v = `a(i) if i > 1 else `b(i)
        match v:
            case `a(_):
                for z in [0, 0]:
                    y = z
            case `b(n):
                y = n
    2
"})]
fn only_the_outermost_statement_that_causes_nothing_is_reported(#[case] root: &str) {
    let errors = super::modules::compile_errors(&program(root, &[]));
    assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    assert!(errors.contains("this statement causes nothing"), "{errors}");
    assert!(
        errors.contains(":1:1]"),
        "the report is the first line's: {errors}"
    );
}

/// An inert statement's refusal says what to write instead: an expression statement is removed or
/// kept as `_ = …`, and a loop, which has no value to keep, is removed.
#[rstest]
#[case::an_expression_statement(
    indoc! {"
        out: Feed(_)
        if 1 > 0:
            2
            out << 1
        out << 1
        sum(out)
    "},
    "this statement causes nothing and its value is discarded, so it does nothing: remove it, or \
     write `_ = …` to compute it and keep nothing"
)]
#[case::a_loop(
    indoc! {"
        out: Feed(_)
        for i in [1, 2]:
            y = i + 1
        out << 1
        sum(out)
    "},
    "this statement causes nothing, so it does nothing: remove it"
)]
fn an_inert_statements_refusal_says_what_to_write_instead(#[case] root: &str, #[case] fix: &str) {
    let errors = super::modules::compile_errors(&program(root, &[]));
    assert!(errors.contains(fix), "{errors}");
}

/// A program compiled for its value ends in it, so checking it keeps the root's last statement.
#[test]
fn a_roots_last_statement_is_its_value() {
    interface_of(indoc! {"
        x = 1
        x + 1
    "});
}

/// A program whose outputs are its sinks has no value, so `cambra check` refuses a last statement
/// that causes nothing, as running the program does.
#[test]
fn a_sink_programs_last_statement_is_a_statement() {
    let errors = check_program(
        &mut GlobalContext::for_sinks(),
        &program(
            indoc! {"
                x = 1
                x + 1
            "},
            &[],
        ),
    )
    .expect_err("a trailing value is refused");
    let errors = format!("{errors:?}");
    assert!(
        errors.contains("this statement causes nothing and its value is discarded"),
        "{errors}"
    );
}

/// An `if` chain or a `match` whose value nothing reads is an expression statement, so one that
/// causes nothing is refused, by `cambra check` and by a compile for the program's sinks
/// (`docs/chl-spec.md`, "4.8 Expression statement"). Each case has one: at a sink program's end,
/// before another statement, and in a `def` body.
#[rstest]
#[case::trailing_if(indoc! {r#"
    import std::io::stdout
    stdout::writeln("start")
    x = 3
    if x > 2:
        x + 1
    else:
        x + 2
"#})]
#[case::middle_if(indoc! {r#"
    import std::io::stdout
    x = 3
    if x > 2:
        x + 1
    else:
        x + 2
    stdout::writeln("end")
"#})]
#[case::if_in_a_def(indoc! {r#"
    import std::io::stdout
    def report(x: Int):
        if x > 2:
            x + 1
        else:
            x + 2
        stdout::writeln("end")
    report(3)
"#})]
#[case::trailing_match(indoc! {r#"
    import std::io::stdout
    stdout::writeln("start")
    x = `some(7)
    match x:
        case `some(v):
            v + 1
        case `none:
            0
"#})]
fn a_statement_if_or_match_that_causes_nothing_is_refused(#[case] source: &str) {
    let loaded = program(source, &[]);
    let checked = check_program(&mut GlobalContext::for_sinks(), &loaded)
        .expect_err("`cambra check` refuses the statement");
    let compiled = cambra::ccl::context::compile_program(&mut GlobalContext::for_sinks(), &loaded)
        .err()
        .expect("a compile for the program's sinks refuses the statement");
    for errors in [format!("{checked:?}"), format!("{compiled:?}")] {
        assert!(
            errors.contains("this statement causes nothing and its value is discarded"),
            "{errors}"
        );
    }
}
/// A loop ending the root is a statement whose value is `unit`, so `cambra check` refuses one
/// that causes nothing, as running the program does.
#[test]
fn check_and_run_refuse_a_root_ending_in_an_inert_loop() {
    let root = indoc! {"
        for i in [1, 2]:
            y = i + 1
    "};
    let checked = errors_of(root);
    assert!(
        checked.contains("this statement causes nothing"),
        "{checked}"
    );
    let ran = super::modules::compile_errors(&program(root, &[]));
    assert!(ran.contains("this statement causes nothing"), "{ran}");
}

/// A call is judged by its function's type, not by its body: a function whose body does nothing
/// may state what it will cause in its `causes` clause, and a statement calling it causes that, by
/// running the program and by `cambra check` alike.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::calling_a_function_that_states_its_effect(indoc! {"
    def emit(xs) causes AffectWorld:
        ()
    emit([1, 2])
    2
"})]
#[case::calling_a_function_that_states_it_raises(indoc! {"
    def emit(xs) causes Raise(Int):
        ()
    def twice(xs) causes Raise(Int):
        emit(xs)
        2
    try:
        twice([1, 2])
    except Int as e:
        e
"})]
fn a_call_is_judged_by_its_functions_type(#[case] root: &str) {
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(2));
    interface_of(root);
}

/// A root ending in a `try` has the `try`'s value for its value, and running it answers `20`.
/// Checking the root as a module keeps the `try`, the root's value, as running it does.
#[test]
fn check_keeps_a_root_ending_in_a_try() {
    let root = indoc! {"
        try:
            for j in [10, 20]:
                if j > 15:
                    raise j
            0
        except Int as e:
            e
    "};
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(20));
    interface_of(root);
}

/// A statement calling a function parameter does what the function each use passes does,
/// which the definition does not know, so the definition does not refuse it. A statement passing
/// the parameter on to another definition's call does what that call does with it, and so does a
/// loop calling it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::calling_it(
    indoc! {"
        def each(f, x):
            f(x)
            x
        each(\\y -> y + 1, 2)
    "},
    2
)]
#[case::passing_it_on(
    indoc! {"
        def apply(f, x):
            f(x)
        def each(f, x):
            apply(f, x)
            x
        each(\\y -> y + 1, 2)
    "},
    2
)]
#[case::passing_on_a_writer(
    indoc! {"
        stock: Cell(Int) := 0
        def work(n: Int):
            with begin():
                stock := stock + n
        def apply(f, x):
            f(x)
        def twice(f, x):
            apply(f, x)
            apply(f, x)
        twice(work, 1)
        await_final(stock)
    "},
    2
)]
#[case::a_loop_calling_it(
    indoc! {"
        def each(f, xs):
            for x in xs:
                f(x)
        out: Feed(_)
        def put(x: Int):
            out << x
        each(put, [1, 2])
        sum(out)
    "},
    3
)]
fn a_statement_calling_a_parameter_is_kept(#[case] root: &str, #[case] expected: i64) {
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(expected));
}

/// A statement calling a parameter whose type writes `causes _` does what each use passes, beside
/// whatever the clause states, and so does a `with begin():` block whose body calls it.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_open_clause(
    indoc! {"
        def each(f: (Int => Int causes _), x: Int):
            f(x)
            x
        each(\\y -> y + 1, 2)
    "},
    2
)]
#[case::an_open_clause_beside_a_stated_requirement(
    indoc! {"
        stock: Cell(Int) := 0
        def work(n: Int):
            with begin():
                stock := stock + n
            n
        def each(f: (Int => Int requires ReadCell(stock) causes _), x: Int):
            f(x)
            x
        each(work, 2)
        await_final(stock)
    "},
    2
)]
#[case::a_block_calling_an_open_clause_beside_a_stated_requirement(
    indoc! {"
        stock: Cell(Int) := 0
        def each(f: (Int => Int requires ReadCell(stock) causes _), x: Int):
            with begin():
                f(x)
            x
        each(\\y -> y + 1, 2)
    "},
    2
)]
fn a_statement_calling_an_open_clause_parameter_is_kept(#[case] root: &str, #[case] expected: i64) {
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(expected));
}

/// A public function whose type names an induction variable of its module would let another
/// module read or write it (`docs/chl-spec.md`, "9.10 Induction variables stay in their
/// module"), whether the module is checked on its own or is the root of a program that runs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_read(
    indoc! {"
        pub def current(n: Int):
            cnt + n
    "},
    "has `Read(cnt)`"
)]
#[case::in_a_tuple("pub api = (\\n -> cnt + n, 0)\n", "has `Read(cnt)`")]
#[case::in_a_record("pub api = (read=\\n -> cnt + n)\n", "has `Read(cnt)`")]
#[case::in_a_returned_function(
    indoc! {r#"
        pub def maker(n: Int):
            \x -> cnt + x + n
    "#},
    "has `Read(cnt)`"
)]
#[case::a_write(
    indoc! {"
        def bump(c: Mut(Int)):
            c += 1
        pub def tick(n: Int):
            bump(&cnt)
            n
    "},
    "a function writes the mutable variable `cnt` it captures"
)]
fn a_public_function_naming_an_induction_variable_is_refused(
    #[case] code: &str,
    #[case] needle: &str,
) {
    let code = format!("cnt := 0\nfor x in [1, 2]:\n    cnt += x\n{code}");
    let errors = errors_of(&code);
    assert!(errors.contains(needle), "{errors}");
    let errors = super::modules::compile_errors(&program(&format!("{code}0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A trait whose instances cause effects through an associated effect type, and a polymorphic
/// definition calling the trait.
const TAKE: &str = indoc! {"
    def mark(n: Int) => Int causes AffectWorld:
        n
    type Box = Int

    trait Take(T):
        Writes <: Effect
        def take(t: T, n: Int) => Int causes RunTransaction, Writes

    instance Take(Box):
        def take(t, n):
            mark(n)

    def generic(T, a: T, n: Int) requires t: Take(T) causes only RunTransaction, t::Writes:
        t::take(a, n)
"};

/// [`TAKE`] with an instance that writes state: the root cell its call passes by reference. An
/// instance reaches no variable of its module, so the caller's is its argument.
const TAKE_STATE: &str = indoc! {"
    stock: Cell(Int) := 10
    type Box = Int

    trait Take(T):
        Writes <: Effect
        def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes RunTransaction, Writes

    instance Take(Box):
        def take(t, s, n):
            with begin():
                *s := *s - n
            n

    def generic(T, a: T, s: Ref(Int), n: Int) requires t: Take(T) causes only RunTransaction, t::Writes:
        t::take(a, s, n)
"};

/// A checked module prints a trait's associated effect types and its functions' clauses, and a
/// requirement by the name its associated effect type is read through. What an instance's
/// function causes that its signature lists is the signature's, so it does not reach the
/// associated effect type, whose bound takes away `RunTransaction` here (`docs/chl-spec.md`,
/// "Effects in traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_checked_module_prints_what_its_traits_cause() {
    let interface = interface_of(indoc! {"
        def mark(n: Int) => Int causes AffectWorld:
            n
        pub type Box = Int
        pub trait Take(T):
            Writes <: Effect except RunTransaction
            def take(t: T, n: Int) => Int causes RunTransaction, Writes
        instance Take(Box):
            def take(t, n):
                mark(n)
        pub def generic(T, a: T, n: Int) requires t: Take(T):
            t::take(a, n)
    "});
    assert_eq!(
        interface,
        indoc! {"
            module main
            pub type Box = Int
            pub trait Take(T):
                Writes <: Effect except RunTransaction
                take: (T, Int) => Int causes RunTransaction, Writes
            pub generic: forall (T) (T, Int) => Int requires t: Take(T) causes RunTransaction, t::Writes
        "}
    );
}

/// An operator's signature is the compiler's, so an instance's function doing more than it lists
/// is refused with no label at the signature and no hint to add an associated type, which a
/// compiler trait does not take.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_operator_instance_beyond_its_signature_is_refused_at_the_call() {
    let errors = super::modules::compile_errors(&program(
        indoc! {"
            type Money = Int
            def shout(n: Int) => Int causes AffectWorld:
                n
            instance Addable(Money, Money):
                Output = Money
                def add(a, b):
                    Money::new(shout(1))
            0
        "},
        &[],
    ));
    assert!(
        errors.contains("this has `AffectWorld`, which the trait's signature does not list"),
        "{errors}"
    );
    assert!(!errors.contains("associated type"), "{errors}");
    assert!(!errors.contains("main.cambra:1:1"), "{errors}");
}

/// A trait whose signature takes a `Ref(Int)` takes a reference in the default realm, which its
/// interface line and a definition calling it state.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_checked_module_prints_a_trait_that_writes_through_a_reference() {
    let interface = interface_of(indoc! {"
        pub type Box = Int
        pub trait Take(T):
            Writes <: Effect except RunTransaction
            def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes RunTransaction, Writes
        instance Take(Box):
            def take(t, s, n):
                with begin():
                    *s := *s - n
                n
        pub def generic(T, a: T, s: Ref(Int), n: Int) requires t: Take(T):
            t::take(a, s, n)
    "});
    assert_eq!(
        interface,
        indoc! {"
            module main
            pub type Box = Int
            pub trait Take(T):
                Writes <: Effect except RunTransaction
                take: (T, Ref(Int; _), Int) => Int requires ReadCell(*) causes RunTransaction, Writes
            pub generic: forall (T, A) (T, Ref(Int; A), Int) => Int requires t: Take(T), ReadCell(*) causes RunTransaction, t::Writes
        "}
    );
}

/// A trait whose signature takes `Ref(Int)` takes a reference in the default realm, so a caller
/// passing one in another realm is refused at its own call, against the library's signature,
/// and nothing inside the library is blamed.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_reference_in_another_realm_is_refused_at_the_callers_call() {
    let lib = indoc! {"
        pub type Box = Int
        pub trait Take(T):
            Writes <: Effect
            def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes RunTransaction, Writes
        instance Take(Box):
            def take(t, s, n):
                with begin():
                    *s := *s - n
                n
        pub def generic(T, a: T, s: Ref(Int), n: Int) requires t: Take(T):
            t::take(a, s, n)
    "};
    let root = indoc! {"
        import std::txn
        import lib
        type Billing = {}
        instance txn::Realm(Billing)
        stock: Cell(Int, Billing) := 10
        lib::generic(lib::Box::new(1), ref(stock), 3)
    "};
    let errors = super::modules::compile_errors(&program(root, &[("lib", lib)]));
    assert!(
        errors.contains("expected std::txn::Default, found Billing"),
        "{errors}"
    );
    assert!(!errors.contains("lib.cambra"), "{errors}");
}

/// An unnamed requirement's associated effect type is named through a binder printing picks, so
/// two requirements of one trait keep their members apart (`docs/chl-spec.md`, "Effects in
/// traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_checked_module_names_each_unnamed_requirement() {
    let interface = interface_of(indoc! {"
        pub type Box = Int
        pub trait Act(T):
            Does <: Effect
            def act(t: T) => Int causes Does
        instance Act(Box):
            def act(t):
                1
        pub def go(T, U, x: T, y: U) => Int requires Act(T), Act(U):
            summon(Act(T))::act(x) + summon(Act(U))::act(y)
    "});
    assert!(
        interface.contains(
            "pub go: forall (T, U) (T, U) => Int requires r: Act(T), r1: Act(U) causes r::Does, \
             r1::Does"
        ),
        "{interface}"
    );
}

/// What a call of a trait's function does is its signature's, and what an instance's
/// function does beyond it is the instance's associated effect type, which a call at that
/// instance does (`docs/chl-spec.md`, "Effects in traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_call_at_an_instance(
    indoc! {"
        def direct(n: Int) causes only RunTransaction:
            summon(Take(Box))::take(Box::new(1), n)
    "},
    "this has `AffectWorld`, which the definition's clause"
)]
#[case::a_call_through_a_requirement(
    indoc! {"
        def through(n: Int) causes only RunTransaction:
            generic(Box::new(1), n)
    "},
    "this has `AffectWorld`, which the definition's clause"
)]
// A requirement inference adds to a definition is answered at each use, by the instance the
// use selects.
#[case::a_call_through_an_inferred_requirement(
    indoc! {"
        def inferred(a, n: Int):
            summon(Take(_))::take(a, n)
        def through_inferred(n: Int) causes only RunTransaction:
            inferred(Box::new(1), n)
    "},
    "this has `AffectWorld`, which the definition's clause"
)]
#[case::a_requirement_beyond_its_bound(
    indoc! {"
        def narrow(T, a: T, n: Int) requires t: Take(T) causes only RunTransaction:
            t::take(a, n)
    "},
    "this has `t::Writes`, which the definition's clause"
)]
fn a_trait_call_does_what_its_instance_does(#[case] code: &str, #[case] needle: &str) {
    let errors = super::modules::compile_errors(&program(&format!("{TAKE}\n{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// [`a_trait_call_does_what_its_instance_does`] for an instance that writes the cell its call
/// passes by reference.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_call_at_an_instance(
    indoc! {"
        def direct(n: Int) causes only RunTransaction:
            summon(Take(Box))::take(Box::new(1), ref(stock), n)
    "},
    "this has `WriteCell("
)]
#[case::a_call_through_a_requirement(
    indoc! {"
        def through(n: Int) causes only RunTransaction:
            generic(Box::new(1), ref(stock), n)
    "},
    "this has `WriteCell("
)]
#[case::a_call_through_an_inferred_requirement(
    indoc! {"
        def inferred(a, s: Ref(Int), n: Int):
            summon(Take(_))::take(a, s, n)
        def through_inferred(n: Int) causes only RunTransaction:
            inferred(Box::new(1), ref(stock), n)
    "},
    "this has `WriteCell("
)]
#[case::a_requirement_beyond_its_bound(
    indoc! {"
        def narrow(T, a: T, s: Ref(Int), n: Int) requires t: Take(T) causes only RunTransaction:
            t::take(a, s, n)
    "},
    "this has `t::Writes`, which the definition's clause"
)]
fn a_trait_call_writes_what_its_instance_writes(#[case] code: &str, #[case] needle: &str) {
    let errors =
        super::modules::compile_errors(&program(&format!("{TAKE_STATE}\n{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A module whose `inferred` leaves its `Take` requirement to inference, and an instance that
/// does nothing; the root declares another that commits.
const INFERRED_LIB: &str = indoc! {"
    pub type Pure = Int
    pub trait Take(T):
        Writes <: Effect
        def take(t: T, n: Int) => Int causes Writes
    instance Take(Pure):
        def take(t, n):
            n
    pub def inferred(a, n: Int):
        summon(Take(_))::take(a, n)
"};

/// A requirement inference adds to a definition states a member for each associated effect type
/// of its trait, as a written one does, so the interface shows that a call does what the instance
/// it selects does (`docs/chl-spec.md`, "Effects in traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_inferred_requirement_states_its_associated_effect_types() {
    let interface = interface_of(INFERRED_LIB);
    assert!(
        interface.contains(
            "pub inferred: forall (A) (A, Int) => Int requires r: Take(A) causes r::Writes"
        ),
        "{interface}"
    );
}

/// Each use of a definition with an inferred requirement does what the instance it selects
/// does, and no other instance's effects: a use selecting the instance that does nothing stays
/// under `causes only WriteCell(stock)`, and one selecting the committing instance does not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_pure_instance("lib::Pure::new(1)", None)]
#[case::the_committing_instance(
    "Box::new(1)",
    Some("this has `RunTransaction`, which the definition's clause")
)]
fn an_inferred_requirement_does_what_each_use_selects(
    #[case] argument: &str,
    #[case] refused: Option<&str>,
) {
    let root = format!(
        "{}    lib::inferred({argument}, n)\nvia(3)\n",
        indoc! {"
            import lib
            def commit(n: Int) => Int causes RunTransaction:
                n
            type Box = Int
            instance lib::Take(Box):
                def take(t, n):
                    commit(n)
            def via(n: Int) causes only WriteCell(*):
        "}
    );
    let loaded = program(&root, &[("lib", INFERRED_LIB)]);
    match refused {
        None => super::helpers::check_program_scalar(&loaded, Value::int(3)),
        Some(needle) => {
            let errors = super::modules::compile_errors(&loaded);
            assert!(errors.contains(needle), "{errors}");
        }
    }
}

/// [`INFERRED_LIB`] with a function that takes a reference: the committing instance writes it.
const INFERRED_STATE_LIB: &str = indoc! {"
    pub type Pure = Int
    pub trait Take(T):
        Writes <: Effect
        def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes Writes
    instance Take(Pure):
        def take(t, s, n):
            n
    pub def inferred(a, s: Ref(Int), n: Int):
        summon(Take(_))::take(a, s, n)
"};

/// [`an_inferred_requirement_does_what_each_use_selects`] for an instance that writes the cell
/// its use passes by reference.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_pure_instance("lib::Pure::new(1)", None)]
#[case::the_committing_instance(
    "Box::new(1)",
    Some("this has `RunTransaction`, which the definition's clause")
)]
fn an_inferred_requirement_writes_what_each_use_selects(
    #[case] argument: &str,
    #[case] refused: Option<&str>,
) {
    let interface = interface_of(INFERRED_STATE_LIB);
    assert!(
        interface.contains(
            "pub inferred: forall (A, B) (A, Ref(Int; B), Int) => Int requires r: Take(A), \
             ReadCell(*) causes r::Writes"
        ),
        "{interface}"
    );
    let root = format!(
        "{}    lib::inferred({argument}, ref(stock), n)\nvia(3)\n",
        indoc! {"
            import lib
            stock: Cell(Int) := 10
            type Box = Int
            instance lib::Take(Box):
                def take(t, s, n):
                    with begin():
                        *s := *s - n
                    n
            def via(n: Int) causes only WriteCell(*):
        "}
    );
    let loaded = program(&root, &[("lib", INFERRED_STATE_LIB)]);
    match refused {
        None => super::helpers::check_program_scalar(&loaded, Value::int(3)),
        Some(needle) => {
            let errors = super::modules::compile_errors(&loaded);
            assert!(errors.contains(needle), "{errors}");
        }
    }
}

/// A trait call whose type no use decides does what every instance and every requirement still
/// answering it does (`src/ccl/design/type-inference.md`, "Trait calls").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::every_instance(
    indoc! {"
        instance Act(Box):
            def act(t, n):
                mark(n)
        def amb(n: Int) causes only RunTransaction:
            xs = []
            sum([summon(Act(_))::act(x, n) for x in xs])
    "},
    "this has `AffectWorld`, which the definition's clause"
)]
#[case::every_requirement(
    indoc! {"
        def amb(T, a: T, n: Int) requires t: Act(T) causes only RunTransaction:
            xs = []
            sum([summon(Act(_))::act(x, n) for x in xs])
    "},
    "this has `t::Does`, which the definition's clause"
)]
fn an_undecided_trait_call_does_what_every_answer_does(#[case] code: &str, #[case] needle: &str) {
    let head = indoc! {"
        def mark(n: Int) => Int causes AffectWorld:
            n
        type Box = Int
        type Pure = Int
        trait Act(T):
            Does <: Effect
            def act(t: T, n: Int) => Int causes Does
        instance Act(Pure):
            def act(t, n):
                n
    "};
    let errors = super::modules::compile_errors(&program(&format!("{head}\n{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A program calling an instance whose function causes an associated effect, directly and through a
/// requirement, compiles and runs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::directly("summon(Take(Box))::take(Box::new(1), 3)")]
#[case::through_a_requirement("generic(Box::new(1), 3)")]
fn a_trait_with_an_associated_effect_runs(#[case] call: &str) {
    super::helpers::check_program_scalar(
        &program(&format!("{TAKE}\n{call}\n"), &[]),
        Value::int(3),
    );
}

/// A program calling an instance that writes the cell its call passes by reference, directly
/// and through a requirement, compiles and runs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::directly("summon(Take(Box))::take(Box::new(1), ref(stock), 3)")]
#[case::through_a_requirement("generic(Box::new(1), ref(stock), 3)")]
fn a_trait_whose_instance_writes_state_runs(#[case] call: &str) {
    super::helpers::check_program_scalar(
        &program(&format!("{TAKE_STATE}\n{call}\n"), &[]),
        Value::int(3),
    );
}

/// A trait's declarations that cannot state what instances do are refused where they are
/// written.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::an_instance_beyond_its_signature(
    indoc! {"
        def commit(n: Int) => Int causes RunTransaction:
            n
        type Box = Int
        trait Take(T):
            def take(t: T, n: Int) => Int causes WriteCell(*)
        instance Take(Box):
            def take(t, n):
                commit(n)
    "},
    "this has `RunTransaction`, which the trait's signature does not list"
)]
#[case::an_instance_writing_through_a_reference_beyond_its_signature(
    indoc! {"
        type Box = Int
        trait Take(T):
            def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes WriteCell(*)
        instance Take(Box):
            def take(t, s, n):
                with begin():
                    *s := *s - n
                n
    "},
    "this has `RunTransaction`, which the trait's signature does not list"
)]
#[case::a_signature_naming_a_variable(
    indoc! {"
        count := 0
        trait Take(T):
            def take(t: T, n: Int) => Int causes Write(count)
    "},
    "a trait's signature names no variable"
)]
#[case::an_instance_writing_a_clause(
    indoc! {"
        type Box = Int
        trait Take(T):
            def take(t: T, n: Int) => Int
        instance Take(Box):
            def take(t, n) causes nothing:
                n
    "},
    "so it writes no clause"
)]
#[case::a_hole_in_a_signature(
    indoc! {"
        trait App(T):
            def app(t: T, n: Int) => Int causes _
    "},
    "`_` in the signature of `App::app`"
)]
#[case::a_hole_in_a_function_type_in_a_signature(
    indoc! {"
        trait App(T):
            def app(t: T, f: (Int => Int requires _ causes _), n: Int) => Int
    "},
    "`_` in the signature of `App::app`"
)]
#[case::an_effect_bounded_parameter_of_a_trait_function(
    indoc! {"
        trait App(T):
            def app(E <: Effect, t: T, f: (Int => Int causes E), n: Int) => Int
    "},
    "a trait function's type parameters take neither yet"
)]
#[case::an_associated_effect_type_of_no_requirement(
    indoc! {"
        def f(n: Int) causes s::Writes:
            n
    "},
    "`s` names no requirement in scope"
)]
fn a_trait_declaration_that_cannot_state_effects_is_refused(
    #[case] code: &str,
    #[case] needle: &str,
) {
    let errors = super::modules::compile_errors(&program(&format!("{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// `Module::*` in a Module type's entry is the state of the run the parameter takes, so the
/// run `h` meets it, and a call through the parameter writes `h`'s state
/// (`docs/chl-spec.md`, "Writing requirements and effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_entry_states_the_runs_own_state() {
    super::helpers::check_program_scalar(
        &passing_helper(
            "Int => Int requires ReadCell(Module::*) causes WriteCell(Module::*), RunTransaction",
            "l::use_it(1)",
        ),
        Value::int(1),
    );
}

/// A Module type's entry is a written type, whose clauses are exact, so a run whose argument
/// does more is refused at the argument (`docs/chl-spec.md`, "Writing requirements and
/// effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_argument_beyond_its_entry_is_refused() {
    let errors = super::modules::compile_errors(&program(
        indoc! {"
            run helper as h
            run lib(p=h) as l
            l::use_it(1)
        "},
        &[
            (
                "lib",
                indoc! {"
                    param p: Module{f: Int => Int}
                    pub def use_it(x: Int) => Int:
                        p::f(x)
                "},
            ),
            (
                "helper",
                indoc! {"
                    stock: Cell(Int) := 10
                    pub def f(x: Int) => Int:
                        with begin():
                            stock := stock - x
                        x
                "},
            ),
        ],
    ));
    assert!(
        errors.contains("this has `ReadCell(h::stock)`, which the function type it must have"),
        "{errors}"
    );
}

/// A function returning a function that requires or causes something naming a variable the
/// returning function binds is refused: the returned function would outlive the variable.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_read(
    indoc! {"
        def counter(start: Int):
            c := start
            \\x -> c + x
    "},
    "this returns a function that has `Read(c)`"
)]
#[case::through_a_record(
    indoc! {"
        def counter(start: Int):
            c := start
            (get=\\x -> c + x, n=1)
    "},
    "this returns a function that has `Read(c)`"
)]
fn a_function_returning_a_closure_over_its_variable_is_refused(
    #[case] code: &str,
    #[case] needle: &str,
) {
    let errors = super::modules::compile_errors(&program(&format!("{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
    // The error is at the value returned, beside the function returning it.
    assert!(errors.contains("main.cambra:3:"), "{errors}");
    assert!(errors.contains("returned by this function"), "{errors}");
}

/// A write or an append handing a variable a function that names a variable whose scope ends
/// first is refused: the variable would hold the function past that scope
/// (`docs/chl-spec.md`, "Discharging requirements and effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::written_to_a_parameter(
    indoc! {"
        def stash(m: Mut(_)):
            c := 1
            m := \\x -> c + x
        f := \\x -> x
        stash(&f)
    "},
    "this writes to `m` a function that has `Read(c)`"
)]
#[case::appended_to_a_feed(
    indoc! {"
        fs: Feed(_)
        def push(n: Int):
            c := n
            fs << (\\x -> c + x)
        push(1)
    "},
    "this appends to `fs` a function that has `Read(c)`"
)]
fn a_function_handed_to_an_outer_variable_is_refused(#[case] code: &str, #[case] needle: &str) {
    let errors = super::modules::compile_errors(&program(&format!("{code}\n0\n"), &[]));
    assert!(errors.contains(needle), "{errors}");
}

/// A returned function naming only what outlives the returning function, a parameter's
/// value, is kept.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_parameter(indoc! {"
    def adder(n: Int):
        \\x -> x + n
    f = adder(1)
    f(2)
"})]
fn a_returned_closure_over_what_outlives_it_is_kept(#[case] root: &str) {
    super::helpers::check_program_scalar(&program(root, &[]), Value::int(3));
}

/// A program whose `in_txn` calls its parameter inside a block.
const IN_TXN: &str = indoc! {"
    stock: Cell(Int) := 10
    def taken(n: Int) => Int:
        with begin():
            stock := stock - n
        n
    def in_txn(f, x: Int):
        with begin():
            stock := stock - f(x)
"};

/// A commit inside a `with begin():` block's body is refused, including a call of a function a
/// polymorphic definition takes as a parameter, which each use decides: each use passing a
/// committing function is refused there, with the call in the definition and its block as
/// secondary labels (`docs/chl-spec.md`, "8.2 Transactions: `with begin():`").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_commit_through_a_polymorphic_definition_is_refused_at_each_use() {
    let errors = super::modules::compile_errors(&program(
        &format!("{IN_TXN}\nin_txn(taken, 1)\nin_txn(taken, 2)\n0\n"),
        &[],
    ));
    for at in ["main.cambra:9:1", "main.cambra:10:1"] {
        assert!(errors.contains(at), "{errors}");
    }
    assert_eq!(
        errors
            .matches("this passes a function that commits a transaction")
            .count(),
        2,
        "{errors}"
    );
    assert!(errors.contains("this commits"), "{errors}");
    assert!(errors.contains("inside this block"), "{errors}");
}

/// A use passing a function that does not commit compiles, beside the definition that would
/// refuse a committing one.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_pure_function_through_a_polymorphic_block_runs() {
    super::helpers::check_program_scalar(
        &program(
            &format!("{IN_TXN}\nin_txn(\\x -> x, 1)\nawait_final(stock)\n"),
            &[],
        ),
        Value::int(9),
    );
}

/// A call inside a block of a function whose type holds a top holding `RunTransaction` is
/// refused: the top says what the call may do, so the error names it rather than a commit.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_top_holding_a_commit_inside_a_block_is_refused() {
    let errors = super::modules::compile_errors(&program(
        indoc! {"
            stock: Cell(Int) := 10
            def tops(f: (Int => Int causes Effect), x: Int):
                with begin():
                    stock := stock - f(x)
            0
        "},
        &[],
    ));
    assert!(
        errors.contains("this has `Effect`, which holds `RunTransaction`, so it may commit"),
        "{errors}"
    );
}

/// A root cell belongs to the run, so its capabilities name no variable, and it is
/// declared at a module's top level (`docs/chl-spec.md`, "Discharging requirements and
/// effects").
#[rstest]
#[case::in_a_def(
    indoc! {"
        pub def scratch(n: Int) => Int:
            c: Cell(Int) := 0
            with begin():
                c := c + n
            n
    "},
    "a Cell belongs to the run and must be declared at a module's top level"
)]
#[case::in_a_branch(
    indoc! {"
        if True:
            c: Cell(Int) := 0
            with begin():
                c := 1
            await_final(c)
        else:
            0
    "},
    "a Cell belongs to the run and must be declared at a module's top level"
)]
#[case::in_a_match_arm(
    indoc! {"
        match `some(1):
            case `some(n):
                c: Cell(Int) := 0
                with begin():
                    c := n
                await_final(c)
    "},
    "a Cell belongs to the run and must be declared at a module's top level"
)]
#[case::named_in_a_clause(
    indoc! {"
        stock: Cell(Int) := 10
        pub def take(n: Int) => Int causes Write(stock):
            n
    "},
    "`Write(stock)` names no variable in scope of the kind it takes"
)]
fn a_transactional_variable_is_the_runs(#[case] code: &str, #[case] needle: &str) {
    let errors = errors_of(code);
    assert!(errors.contains(needle), "{errors}");
}

/// Each node of a specialization has the capabilities of the use that minted it, its arguments'
/// included, and uses that differ in what they cause share no specialization: the call of
/// `apply`'s parameter commits in the clone `take` reaches and does nothing in the one `keep`
/// reaches, though both uses are at one type, and each reaches `apply` through a use in its own
/// clone of `apply_inside` (`src/ccl/design/type-inference.md`, "Capabilities on every expression").
#[test]
fn a_specialization_has_its_uses_effects() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::{Expr, TypedExprNode};
    let code = indoc! {"
        stock: Cell(Int) := 10

        def take(n: Int):
            with begin():
                stock := stock - n

        def keep(n: Int):
            ()

        def apply(f, x):
            f(x)

        def apply_inside(f, x):
            apply(f, x)

        apply_inside(take, 1)
        apply_inside(keep, 1)
    "};
    /// The capabilities of each call of a function `apply`'s parameters hold.
    fn parameter_calls(e: &Expr, out: &mut Vec<String>) {
        if let TypedExprNode::Apply { function, .. } = &e.node
            && matches!(&function.node, TypedExprNode::Var(n) if n.base() == "f")
        {
            out.push(e.capabilities.to_string());
        }
        e.walk_children(|c| parameter_calls(c, out));
    }
    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let expr = compile_to(&loaded, Phase::Infer).expect("the program compiles");
    let mut calls = Vec::new();
    parameter_calls(&expr, &mut calls);
    calls.sort();
    assert_eq!(
        calls,
        [
            "",
            " requires ReadCell(stock) causes WriteCell(stock), RunTransaction"
        ]
    );
}

#[test]
fn footprint_inference_preserves_writes_and_loans() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::{Expr, TypedExprNode};
    let code = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        def update(p: Mut(Int)):
            p := 9
        with begin():
            stock.a := 7
            update(&stock.b)
        final = await_final(stock)
        final.a * 10 + final.b
    "#};
    fn blocks(e: &Expr, out: &mut Vec<String>) {
        if matches!(e.node, TypedExprNode::Begin { .. }) {
            out.push(e.capabilities.to_string());
        }
        e.walk_children(|c| blocks(c, out));
    }
    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let inferred = compile_to(&loaded, Phase::Infer).expect("program typechecks");
    let mut clauses = Vec::new();
    blocks(&inferred, &mut clauses);
    assert_eq!(clauses.len(), 1);
    assert!(clauses[0].contains("WriteCell(stock.a)"), "{clauses:?}");
    assert!(clauses[0].contains("WriteCell(stock.b)"), "{clauses:?}");
    assert!(clauses[0].contains("ReadCell(stock.b)"), "{clauses:?}");
    assert!(!clauses[0].contains("WriteCell(stock)"), "{clauses:?}");
}

#[test]
fn footprint_inference_preserves_keys_and_discharges_formals() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::{Expr, TypedExprNode};
    let code = indoc! {r#"
        store: Cell(Map(Int, Int)) := box(map([(0, 0)]))
        def update(k: Int, v: Int):
            store[k] := v
        with begin():
            store[1] := 5
            update(2, 7)
        await_final(store)
    "#};
    fn writes(e: &Expr, out: &mut Vec<String>) {
        if matches!(e.node, TypedExprNode::MutWrite { .. }) {
            out.push(e.own_capabilities.to_string());
        } else if matches!(e.node, TypedExprNode::Begin { .. }) {
            out.push(e.capabilities.to_string());
        }
        e.walk_children(|c| writes(c, out));
    }
    let inferred = compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("program typechecks");
    let mut clauses = Vec::new();
    writes(&inferred, &mut clauses);
    assert!(
        clauses.iter().any(|c| c.contains("WriteCell(store[1])")),
        "{clauses:?}"
    );
    assert!(
        clauses.iter().any(|c| c.contains("WriteCell(store[k])")),
        "{clauses:?}"
    );
    assert!(
        clauses.iter().any(|c| c.contains("WriteCell(store[2])")),
        "{clauses:?}"
    );
    assert!(
        clauses.iter().all(|c| !c.contains("WriteCell(store[*])")),
        "{clauses:?}"
    );
}

#[rstest]
#[case::sibling(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(n: Int) causes only WriteCell(stock.a):
        stock.b := n
    with begin():
        update(7)
    await_final(stock)
"#}, "WriteCell(stock.b)")]
#[case::missing_field(indoc! {r#"
    stock: Cell({a: Int}) := (a=1)
    def update(n: Int) causes WriteCell(stock.missing):
        stock.a := n
    with begin():
        update(7)
    await_final(stock)
"#}, "No field .missing")]
#[case::wrong_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def update(n: Int) causes WriteCell(stock["no"]):
        stock[0] := n
    with begin():
        update(7)
    await_final(stock)
"#}, "written capability key of `stock`")]
#[case::excluded_field(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update(n: Int) causes only (WriteCell(*) except WriteCell(stock.b)):
        stock.b := n
    with begin():
        update(7)
    await_final(stock)
"#}, "WriteCell(stock.b)")]
#[case::wrong_formal_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def update(k: String) causes WriteCell(stock[k]):
        stock[0] := 7
    with begin():
        update("no")
    await_final(stock)
"#}, "written capability key of `stock`")]
#[case::missing_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def update(n: Int) causes WriteCell(stock[unknown]):
        stock[0] := n
    with begin():
        update(7)
    await_final(stock)
"#}, "Unbound variable: 'unknown'")]
#[case::non_cell_root(indoc! {r#"
    stock = (a=1, b=2)
    def update(n: Int) causes WriteCell(stock.a):
        n + stock.b
    update(7)
"#}, "names no variable in scope of the kind it takes")]
#[case::mutable_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    k: Cell(Int) := 0
    def update(n: Int) causes WriteCell(stock[k]):
        stock[0] := n
    with begin():
        update(7)
    await_final(stock)
"#}, "immutable value")]
#[case::read_sibling(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def read(n: Int) requires only Transaction, ReadCell(stock.a):
        stock.b + n
    with begin():
        stock.a := read(7)
    await_final(stock)
"#}, "ReadCell(stock.b)")]
#[case::excluded_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def update(k: Int) causes only (WriteCell(*) except WriteCell(stock[k])):
        stock[k] := 7
    with begin():
        update(0)
    await_final(stock)
"#}, "WriteCell(stock[k])")]
#[case::unnameable_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def update(k: Int) causes only WriteCell(stock[k + 1]):
        stock[k] := 7
    with begin():
        update(0)
    await_final(stock)
"#}, "written cell capability key")]
#[case::parameter_list_key_by_position(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def set_at(k: Int, v: Int) => Int causes only WriteCell(stock[k]):
        stock[k] := v
        k
    def invoke(f: ((j: Int, w: Int) => Int requires Transaction causes WriteCell(stock[w])), k: Int):
        f(k, 7)
    with begin():
        invoke(set_at, 0)
    await_final(stock)
"#}, "this has `WriteCell(stock[k])`, which the function type it must have does not state")]
#[case::tuple_component_key(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def invoke(f: ({(j: Int), (w: Int)} => Int requires Transaction causes WriteCell(stock[j])), k: Int):
        f((k, 7))
    invoke
"#}, "`j` is a component of the one tuple this function takes")]
fn footprint_written_clause_is_checked(#[case] code: &str, #[case] needle: &str) {
    let errors = super::modules::compile_errors(&cambra::ccl::load::LoadedProgram::test(code));
    assert!(errors.contains(needle), "{errors}");
}

/// A written function type's clause keys by its own parameter, spelled as the type names it,
/// which corresponds to the callee's parameter by position.
#[rstest]
#[case::one_parameter(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def set_at(k: Int) => Int causes only WriteCell(stock[k]):
        stock[k] := 7
        k
    def invoke(f: ((j: Int) => Int requires Transaction causes WriteCell(stock[j])), k: Int):
        f(k)
    with begin():
        invoke(set_at, 0)
    await_final(stock)
"#})]
#[case::a_parameter_list(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def set_at(k: Int, v: Int) => Int causes only WriteCell(stock[k]):
        stock[k] := v
        k
    def invoke(f: ((j: Int, w: Int) => Int requires Transaction causes WriteCell(stock[j])), k: Int):
        f(k, 7)
    with begin():
        invoke(set_at, 0)
    await_final(stock)
"#})]
fn footprint_written_parameter_type_bound(#[case] code: &str) {
    use cambra::ccl::context::{Phase, compile_to};
    compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("the exact callback clause corresponds by parameter position");
}

#[rstest]
#[case::captured_key(indoc! {"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def invoke(k: Int, f: ((u: Int) => Int requires Transaction causes WriteCell(stock[k]))):
        f(0)
    def capture(k: Int):
        def perform(u: Int) => Int requires Transaction causes only WriteCell(stock[k]):
            stock[k] := 7
            7
        invoke(k, perform)
    with begin():
        capture(1)
    sum(await_final(stock))
"})]
#[case::literal_key(indoc! {"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def invoke(k: Int, f: ((u: Int) => Int requires Transaction causes WriteCell(stock[k]))):
        f(0)
    def perform(u: Int) => Int requires Transaction causes only WriteCell(stock[1]):
        stock[1] := 7
        7
    with begin():
        invoke(1, perform)
    sum(await_final(stock))
"})]
fn footprint_written_callback_captures_earlier_parameter(#[case] code: &str) {
    check_scalar(code, Value::int(7));
}

#[rstest]
#[case::different_literal(indoc! {"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def invoke(k: Int, f: ((u: Int) => Int requires Transaction causes WriteCell(stock[k]))):
        f(0)
    def perform(u: Int) => Int requires Transaction causes only WriteCell(stock[1]):
        stock[1] := 7
        7
    with begin():
        invoke(2, perform)
    sum(await_final(stock))
"}, "this has `WriteCell(stock[1])`, which the function type it must have does not state")]
#[case::different_value(indoc! {"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def invoke(k: Int, f: ((u: Int) => Int requires Transaction causes WriteCell(stock[k]))):
        f(0)
    def capture(k: Int):
        def perform(u: Int) => Int requires Transaction causes only WriteCell(stock[k]):
            stock[k] := 7
            7
        invoke(k + 1, perform)
    with begin():
        capture(1)
    sum(await_final(stock))
"}, "this has `WriteCell(stock[k])`, which the function type it must have does not state")]
#[case::swapped_references(indoc! {"
    import std::txn
    type Billing = {}
    instance txn::Realm(Billing)
    stock: Cell(Int, Billing) := 1
    other: Cell(Int, Billing) := 2
    def invoke(r: Ref(Int, Billing), q: Ref(Int, Billing), f: ((u: Int) => Int requires Transaction(Billing) causes WriteCell(*r))):
        f(0)
    def capture(r: Ref(Int, Billing), q: Ref(Int, Billing)):
        def perform(u: Int) => Int requires Transaction(Billing) causes only WriteCell(*r):
            *r := 7
            7
        invoke(q, r, perform)
    with begin(Billing):
        capture(ref(stock), ref(other))
    await_final(stock)
"}, "this has `WriteCell(*r)`, which the function type it must have does not state")]
fn footprint_written_callback_captures_wrong_key(#[case] code: &str, #[case] needle: &str) {
    super::helpers::check_compile_error(code, needle);
}

#[test]
fn footprint_written_callback_captures_earlier_reference_parameter() {
    check_scalar(
        indoc! {"
            import std::txn
            type Billing = {}
            instance txn::Realm(Billing)
            stock: Cell(Int, Billing) := 1
            def invoke(r: Ref(Int, Billing), f: ((u: Int) => Int requires Transaction(Billing) causes WriteCell(*r))):
                f(0)
            def capture(r: Ref(Int, Billing)):
                def perform(u: Int) => Int requires Transaction(Billing) causes only WriteCell(*r):
                    *r := 7
                    7
                invoke(r, perform)
            with begin(Billing):
                capture(ref(stock))
            await_final(stock)
        "},
        Value::int(7),
    );
}

#[test]
fn footprint_written_callback_hole() {
    use cambra::ccl::context::{Phase, compile_to};
    let code = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
        def set_at(k: Int) => Int causes only WriteCell(stock[k]):
            stock[k] := 7
            k
        def invoke(f: ((j: Int) => Int requires Transaction causes _), k: Int) causes only WriteCell(stock[k]):
            f(k)
        with begin():
            invoke(set_at, 0)
        await_final(stock)
    "#};
    compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("the callback bound follows its argument");
}

/// A callback's bound keeps every source key the edge restates to its key: a literal the bound
/// states beside the parameter that passes it, and either of two formals one argument fills.
#[rstest]
#[case::literal_beside_a_parameter(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def perform(u: Int) => Int requires Transaction causes only WriteCell(stock[1]):
        stock[1] := 7
        7
    def invoke(f: ((j: Int) => Int requires Transaction causes _)) causes only WriteCell(stock[1]):
        f(1)
    with begin():
        invoke(perform)
    await_final(stock)
"#})]
#[case::first_of_two_formals(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def perform(u: Int, v: Int) => Int requires Transaction causes only WriteCell(stock[u]):
        stock[u] := 7
        7
    def invoke(k: Int, f: ((a: Int, b: Int) => Int requires Transaction causes _)) causes only WriteCell(stock[k]):
        f(k, k)
    with begin():
        invoke(1, perform)
    await_final(stock)
"#})]
#[case::second_of_two_formals(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    def perform(u: Int, v: Int) => Int requires Transaction causes only WriteCell(stock[v]):
        stock[v] := 7
        7
    def invoke(k: Int, f: ((a: Int, b: Int) => Int requires Transaction causes _)) causes only WriteCell(stock[k]):
        f(k, k)
    with begin():
        invoke(1, perform)
    await_final(stock)
"#})]
fn footprint_written_callback_bound_keeps_every_source_key(#[case] code: &str) {
    use cambra::ccl::context::{Phase, compile_to};
    compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("the callback is bounded by the source keys that restate to the bound's key");
}

#[rstest]
#[case::signed_literal(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(-1, 1)]))
    def set_at(n: Int) causes only WriteCell(stock[-1]):
        stock[-1] := n
    with begin():
        set_at(7)
    await_final(stock)
"#})]
#[case::outer_type_binder(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    def factory(k: Int):
        def set_at(n: Int) => Int:
            stock[k] := n
            n
        set_at
    def invoke(make: ((j: Int) => (Int => Int requires Transaction causes WriteCell(stock[j]))), k: Int):
        setter = make(k)
        setter(7)
    with begin():
        invoke(factory, 0)
    await_final(stock)
"#})]
fn footprint_written_key_scopes(#[case] code: &str) {
    use cambra::ccl::context::{Phase, compile_to};
    compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("the written key denotes the same region as the access");
}

/// A read's capability is its mention's, and names the regions its uses select, through any
/// `let` copying it. A copy used whole, or a place declared from the read, takes it whole. A stored
/// function applied at a key reads its entry there, which only a whole write overlaps.
#[rstest]
#[case::field(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    with begin():
        stock.b := stock.a
    await_final(stock)
"#}, &["ReadCell(stock.a)"], &["ReadCell(stock)"])]
#[case::nested_field(indoc! {r#"
    stock: Cell({a: {x: Int, y: Int}, b: Int}) := (a=(x=1, y=2), b=3)
    with begin():
        stock.b := stock.a.x
    await_final(stock)
"#}, &["ReadCell(stock.a.x)"], &["ReadCell(stock.a)", "ReadCell(stock)"])]
#[case::two_regions(indoc! {r#"
    stock: Cell({a: Int, b: Int, c: Int}) := (a=1, b=2, c=3)
    with begin():
        stock.c := stock.a + stock.b
    await_final(stock)
"#}, &["ReadCell(stock.a)", "ReadCell(stock.b)"], &["ReadCell(stock)"])]
#[case::named_copy(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    with begin():
        snapshot = stock
        stock.b := snapshot.a
    await_final(stock)
"#}, &["ReadCell(stock.a)"], &["ReadCell(stock)"])]
#[case::copy_of_a_copy(indoc! {r#"
    stock: Cell({a: Int, b: Int, c: Int}) := (a=1, b=2, c=3)
    with begin():
        first = stock.a
        snapshot = stock
        again = snapshot
        stock.c := first + again.b
    await_final(stock)
"#}, &["ReadCell(stock.a)", "ReadCell(stock.b)"], &["ReadCell(stock)"])]
#[case::copy_used_whole(indoc! {r#"
    def total(p: {a: Int, b: Int}) => Int:
        p.a + p.b
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    with begin():
        snapshot = stock
        stock.b := snapshot.a + total(snapshot)
    await_final(stock)
"#}, &["ReadCell(stock)"], &["ReadCell(stock.a)"])]
#[case::unused_copy(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    with begin():
        snapshot = stock
        stock.b := 3
    await_final(stock)
"#}, &["ReadCell(stock)"], &[])]
#[case::copy_named_in_a_type(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update():
        snapshot = stock
        n: {Int where snapshot.a == snapshot.a} = snapshot.b
        stock.a := n
    with begin():
        update()
    await_final(stock)
"#}, &["ReadCell(stock)"], &["ReadCell(stock.b)"])]
#[case::place_declared_from_a_read(indoc! {r#"
    stock: Cell({a: Int, b: Int}) := (a=1, b=2)
    def update():
        local: Mut({a: Int, b: Int}) := stock
        stock.b := local.a
    with begin():
        update()
    await_final(stock)
"#}, &["ReadCell(stock)"], &["ReadCell(stock.a)"])]
#[case::checked_lookup(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    out: Feed(Option(Int))
    with begin():
        out << stock[1]
    out
"#}, &["ReadCell(stock[1])"], &["ReadCell(stock)"])]
#[case::key_read(indoc! {r#"
    stock: Cell(Map(Int, Int)) := box(map([(1, 2)]))
    key: Cell(Int) := 1
    out: Feed(Option(Int))
    with begin():
        out << stock[key]
    out
"#}, &["ReadCell(stock[*])", "ReadCell(key)"], &["ReadCell(stock)"])]
#[case::array_lookup(indoc! {r#"
    stock: Cell(Array(2, Int)) := [1, 2]
    with begin():
        stock[1] := stock[0]!
    await_final(stock)
"#}, &["ReadCell(stock[0])"], &["ReadCell(stock)"])]
#[case::entry_field(indoc! {r#"
    stock: Cell(Array(2, {a: Int, b: Int})) := [(a=1, b=2), (a=3, b=4)]
    out: Feed(Int)
    with begin():
        out << stock[0]!.b
    out
"#}, &["ReadCell(stock[0].b)"], &["ReadCell(stock[0])", "ReadCell(stock)"])]
#[case::stored_function(indoc! {r#"
    stock: Cell(Int => Int) := \x -> x + 1
    out: Feed(Int)
    with begin():
        out << stock(2)
    out
"#}, &["ReadCell(stock[2])"], &["ReadCell(stock)"])]
fn footprint_projected_value_reads(
    #[case] code: &str,
    #[case] expected: &[&str],
    #[case] absent: &[&str],
) {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::{Expr, TypedExprNode};
    fn blocks(e: &Expr, out: &mut Vec<String>) {
        if matches!(e.node, TypedExprNode::Begin { .. }) {
            out.push(e.capabilities.to_string());
        }
        e.walk_children(|c| blocks(c, out));
    }
    let inferred = compile_to(&cambra::ccl::load::LoadedProgram::test(code), Phase::Infer)
        .expect("program typechecks");
    let mut clauses = Vec::new();
    blocks(&inferred, &mut clauses);
    assert_eq!(clauses.len(), 1, "{clauses:?}");
    let clause = &clauses[0];
    for required in expected {
        assert!(clause.contains(required), "expected {required} in {clause}");
    }
    for broad in absent {
        assert!(!clause.contains(broad), "unexpected {broad} in {clause}");
    }
}

/// A read of a mutable variable is its mention's own capability, so it stays with the mention
/// wherever a pass moves it (`src/ccl/design/type-inference.md`, "Capabilities on every
/// expression").
#[test]
fn a_read_is_its_mentions_effect() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::{Expr, TypedExprNode};
    let code = indoc! {"
        n: Cell(Int) := 0
        for r in [1, 2]:
            with begin():
                n := n + r
        await_final(n)
    "};
    fn mentions_of_n(e: &Expr, out: &mut Vec<String>) {
        if let TypedExprNode::Var(name) = &e.node
            && name.base() == "n"
        {
            out.push(e.capabilities.to_string());
        }
        e.walk_children(|c| mentions_of_n(c, out));
    }
    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let expr = compile_to(&loaded, Phase::Infer).expect("the program compiles");
    let mut mentions = Vec::new();
    mentions_of_n(&expr, &mut mentions);
    assert_eq!(mentions, [" requires Transaction, ReadCell(n)", ""]);
}

/// Transactional capabilities are written in a `def`'s clauses naming the variable, and in a
/// trait's signature as the tops, since a signature names no variable.
#[rstest]
// No other module names a private variable, so the interface writes it as the module's own
// state.
#[case::a_def(
    indoc! {"
        stock: Cell(Int) := 10
        pub def take(n: Int) => Int requires ReadCell(stock) causes WriteCell(stock):
            n
    "},
    "pub take: Int => Int requires ReadCell(Module::*) causes WriteCell(Module::*)"
)]
#[case::a_trait_signature(
    indoc! {"
        type Box = Int
        trait Take(T):
            def take(t: T, n: Int) => Int requires ReadCell(*) causes WriteCell(*), RunTransaction
        instance Take(Box):
            def take(t, n):
                n
        pub def run_take(n: Int) => Int:
            summon(Take(Box))::take(Box::new(1), n)
    "},
    "pub run_take: Int => Int requires ReadCell(*) causes RunTransaction, WriteCell(*)"
)]
#[case::a_trait_signature_taking_a_reference(
    indoc! {"
        stock: Cell(Int) := 10
        type Box = Int
        trait Take(T):
            def take(t: T, s: Ref(Int), n: Int) => Int requires ReadCell(*) causes WriteCell(*), RunTransaction
        instance Take(Box):
            def take(t, s, n):
                with begin():
                    *s := *s - n
                n
        pub def run_take(n: Int) => Int:
            summon(Take(Box))::take(Box::new(1), ref(stock), n)
    "},
    "pub run_take: Int => Int requires ReadCell(*) causes RunTransaction, WriteCell(*)"
)]
fn transactional_capabilities_are_written(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(code);
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// The module that runs `helper`, whose `f` commits a write to its private `stock`, and passes
/// it to `lib`, whose parameter's entry for `f` is `entry`, above `root`.
fn passing_helper(entry: &str, root: &str) -> cambra::ccl::load::LoadedProgram {
    let main = indoc! {"
        run helper as h
        run lib(p=h) as l
    "};
    let lib = indoc! {"
        param p: Module{f: {entry}}
        pub def use_it(x: Int) => Int:
            p::f(x)
    "}
    .replace("{entry}", entry);
    program(
        &format!("{main}{root}"),
        &[
            ("lib", &lib),
            (
                "helper",
                indoc! {"
                    stock: Cell(Int) := 10
                    pub def f(x: Int) => Int:
                        with begin():
                            stock := stock - x
                        x
                "},
            ),
        ],
    )
}

/// A clause bounding what reaches a run's state names the run, `h::*`: `h`'s `stock` is within
/// it and within no other run's.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_run_written("h", None)]
#[case::another_run(
    "l",
    Some("this has `ReadCell(h::stock)`, which the definition's clause")
)]
fn a_runs_state_bounds_a_clause(#[case] run: &str, #[case] refused: Option<&str>) {
    let root = indoc! {"
        def g(x: Int) => Int requires only ReadCell({run}::*) causes only RunTransaction, WriteCell({run}::*):
            h::f(x)
        g(1)
    "}
    .replace("{run}", run);
    let entry =
        "Int => Int requires ReadCell(Module::*) causes WriteCell(Module::*), RunTransaction";
    match refused {
        None => super::helpers::check_program_scalar(&passing_helper(entry, &root), Value::int(1)),
        Some(needle) => super::modules::assert_refused(&passing_helper(entry, &root), needle),
    }
}

/// Checked on its own, a module's Module-typed parameter takes no run, so a call through it
/// reaches the parameter's state, `p::*`, which its interface writes.
#[test]
fn a_parameters_state_is_written_through_it() {
    let interface = interface_of(indoc! {"
        param p: Module{f: Int => Int requires ReadCell(Module::*) causes WriteCell(Module::*), RunTransaction}
        pub def use_it(x: Int) => Int:
            p::f(x)
    "});
    assert!(
        interface.lines().any(|l| l
            == "pub use_it: Int => Int requires ReadCell(p::*) causes RunTransaction, WriteCell(p::*)"),
        "{interface}"
    );
}

/// `Module::*` stands only in a Module type's entry, and `x::*` names a run.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::module_outside_a_module_type(
    indoc! {"
        def f(n: Int) causes WriteCell(Module::*):
            n
    "},
    "`Module::*` is the state of the module a Module type describes"
)]
#[case::a_qualifier_naming_no_module(
    indoc! {"
        def f(n: Int) causes WriteCell(q::*):
            n
    "},
    "`q` does not name a module here"
)]
fn a_runs_state_is_written_where_it_has_one(#[case] code: &str, #[case] needle: &str) {
    let errors = errors_of(code);
    assert!(errors.contains(needle), "{errors}");
}

/// A top in a clause stands for every capability of its direction, `Effect` or `Context`, or of
/// its family, `Write(*)`; `except` takes capabilities and families out of it and out of a
/// clause variable's bound; and a set holds each capability once, through the widest top
/// holding it (`docs/chl-spec.md`, "Writing requirements and effects", "Kinds and bounds").
#[rstest]
#[case::every_effect(
    "pub def apply(f: (Int => Int causes Effect), x: Int) => Int causes Effect:\n    f(x)\n",
    "pub apply: ((Int => Int causes Effect), Int) => Int causes Effect"
)]
#[case::inferred_after_a_value(
    "pub def apply(x: Int, f):\n    f(x)\n",
    "pub apply: forall (A, R <: Context, E <: Effect) (Int, (Int => A requires R causes E)) => A \
     requires R causes E"
)]
#[case::every_effect_after_a_value(
    "pub def apply(x: Int, f: (Int => Int causes Effect)) => Int causes Effect:\n    f(x)\n",
    "pub apply: (Int, (Int => Int causes Effect)) => Int causes Effect"
)]
#[case::every_write(
    "pub def apply(f: (Int => Int causes Write(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Write(*)), Int) => Int causes Write(*)"
)]
#[case::every_append(
    "pub def apply(f: (Int => Int causes Append(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Append(*)), Int) => Int causes Append(*)"
)]
#[case::every_read(
    "pub def apply(f: (Int => Int requires Read(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int requires Read(*)), Int) => Int requires Read(*)"
)]
#[case::two_families(
    "pub def apply(f: (Int => Int causes Write(*), Append(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Write(*), Append(*)), Int) => Int causes Write(*), Append(*)"
)]
#[case::a_family_within_effect(
    "pub def apply(f: (Int => Int causes Effect, Write(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Effect), Int) => Int causes Effect"
)]
#[case::a_family_taken_from_effect(
    "pub def apply(f: (Int => Int causes Effect except Write(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Effect except Write(*)), Int) => Int causes Effect except \
     Write(*)"
)]
#[case::reads_taken_from_context(
    "pub def apply(f: (Int => Int requires Context except Read(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int requires Context except Read(*)), Int) => Int requires Context \
     except Read(*)"
)]
#[case::one_top_holding_what_another_takes_away(
    indoc! {"
        pub def both(f: (Int => Int causes Effect except Write(*)), g: (Int => Int causes Write(*)), x: Int) => Int:
            f(x) + g(x)
    "},
    "pub both: ((Int => Int causes Effect except Write(*)), (Int => Int causes Write(*)), Int) => \
     Int causes Effect"
)]
#[case::a_variable_beside_a_top_taking_away_on_its_own(
    indoc! {"
        pub def both(E <: Effect, f: (Int => Int causes E), g: (Int => Int causes Effect except RunTransaction), x: Int) => Int:
            f(x) + g(x)
    "},
    "pub both: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes Effect except \
     RunTransaction), Int) => Int causes E, (Effect except RunTransaction)"
)]
#[case::a_variable_written_beside_every_write(
    indoc! {"
        pub def both(E <: Effect, f: (Int => Int causes E), g: (Int => Int causes Write(*)), x: Int) => Int:
            f(x) + g(x)
        pub h: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes Write(*)), Int) => Int causes E, Write(*) = both
    "},
    "pub h: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes Write(*)), Int) => Int \
     causes E, Write(*)"
)]
#[case::a_variable_taking_away(
    "pub def g(E <: Effect, f: (Int => Int causes E except RunTransaction), x: Int) => Int:\n    \
     f(x)\n",
    "pub g: forall (E <: Effect) ((Int => Int causes E except RunTransaction), Int) => Int causes \
     E except RunTransaction"
)]
#[case::a_variable_in_parentheses(
    "pub def g(E <: Effect, f: (Int => Int causes (E except AffectWorld)), x: Int) => Int:\n    \
     f(x)\n",
    "pub g: forall (E <: Effect) ((Int => Int causes E except AffectWorld), Int) => Int causes E \
     except AffectWorld"
)]
#[case::variables_taking_away_differently(
    indoc! {"
        pub def g(E <: Effect, F <: Effect, f: (Int => Int causes (E except RunTransaction), F), x: Int) => Int:
            f(x)
        pub h: forall (E <: Effect, F <: Effect) ((Int => Int causes (E except RunTransaction), F), Int) => Int causes (E except RunTransaction), F = g
    "},
    "pub h: forall (E <: Effect, F <: Effect) ((Int => Int causes (E except RunTransaction), F), \
     Int) => Int causes (E except RunTransaction), F"
)]
#[case::a_variable_taking_away_beside_a_top(
    indoc! {"
        pub def g(E <: Effect, f: (Int => Int causes E except RunTransaction), h: (Int => Int causes Write(*)), x: Int) => Int:
            f(x) + h(x)
    "},
    "pub g: forall (E <: Effect) ((Int => Int causes E except RunTransaction), (Int => Int causes \
     Write(*)), Int) => Int causes E, Write(*) except RunTransaction"
)]
#[case::a_clause_taking_from_its_variable_what_an_argument_does(
    "pub def apply(E <: Effect, f: (Int => Int causes E except RunTransaction), x: Int) => Int \
     causes only E except RunTransaction:\n    f(x)\n",
    "pub apply: forall (E <: Effect) ((Int => Int causes E except RunTransaction), Int) => Int \
     causes E except RunTransaction"
)]
#[case::a_top_in_parentheses(
    "pub def apply(f: (Int => Int requires (Context except ObserveWorld)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int requires Context except ObserveWorld), Int) => Int requires Context \
     except ObserveWorld"
)]
#[case::a_bounded_variable_within_a_top(
    "pub def apply(E <: Effect except RunTransaction, f: (Int => Int causes E), x: Int) => Int \
     causes only (Effect except RunTransaction):\n    f(x)\n",
    "pub apply: forall (E <: Effect except RunTransaction) ((Int => Int causes E), Int) => Int \
     causes Effect except RunTransaction"
)]
#[case::a_bound_taking_capabilities_away(
    "pub def apply(E <: Effect except (RunTransaction, AffectWorld), f: (Int => Int causes E), \
     x: Int) => Int causes only E:\n    f(x)\n",
    "pub apply: forall (E <: Effect except (RunTransaction, AffectWorld)) ((Int => Int causes E), \
     Int) => Int causes E"
)]
#[case::a_bound_taking_a_family_away(
    "pub def apply(E <: Effect except Write(*), f: (Int => Int causes E), x: Int) => Int causes \
     only E:\n    f(x)\n",
    "pub apply: forall (E <: Effect except Write(*)) ((Int => Int causes E), Int) => Int causes E"
)]
#[case::an_associated_bound_taking_capabilities_away(
    indoc! {"
        trait Act(T):
            Does <: Effect except RunTransaction
            def act(t: T) => Int causes Does
        type Box = Int
        instance Act(Box):
            def act(t):
                3
        pub def go(x: Int) => Int:
            summon(Act(Box))::act(Box::new(x))
    "},
    "pub go: Int => Int"
)]
#[case::returned_naming_no_variable(
    indoc! {"
        pub def maker(f: (Int => Int causes Effect except (Write(*), Append(*)))) => Int => Int causes Effect except (Write(*), Append(*)):
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "pub maker: (Int => Int causes Effect except (Write(*), Append(*))) => Int => Int causes \
     Effect except (Write(*), Append(*))"
)]
#[case::returned_naming_only_feeds(
    indoc! {"
        pub def maker(f: (Int => Int causes Append(*))) => Int => Int causes Append(*):
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "pub maker: (Int => Int causes Append(*)) => Int => Int causes Append(*)"
)]
#[case::a_loop_running_appends(
    indoc! {"
        def loop_over(f: (Int => Int causes Append(*)), xs):
            for x in xs:
                f(x)
            0
        pub def go(a, b) => Int:
            loop_over(\\y -> y, a ++ b)
    "},
    "pub go: forall (A, B) (A => Int, B => Int) => Int causes Append(*)"
)]
#[case::a_block_discharging_from_context(
    indoc! {"
        pub def apply(f: (Int => Int requires Context causes Effect except RunTransaction), x: Int) => Int:
            with begin():
                f(x)
            x
    "},
    "pub apply: ((Int => Int requires Context causes Effect except RunTransaction), Int) => Int \
     requires Context except Transaction causes Effect"
)]
#[case::a_top_level_requiring_context_but_a_transaction(
    "g: Int => Int requires Context except Transaction = \\x -> x\ny = g(1)\n",
    "run, since its top level requires `Context except Transaction`"
)]
#[case::every_raise(
    "pub def apply(f: (Int => Int causes Raise(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Raise(*)), Int) => Int causes Raise(*)"
)]
#[case::a_raise_within_every_raise(
    "pub def apply(f: (Int => Int causes Raise(Int), Raise(*)), x: Int) => Int:\n    f(x)\n",
    "pub apply: ((Int => Int causes Raise(*)), Int) => Int causes Raise(*)"
)]
#[case::a_raise_taken_from_every_raise(
    "pub def apply(f: (Int => Int causes Write(*), Raise(*) except Raise(Int)), x: Int) => Int:\n    \
     f(x)\n",
    "pub apply: ((Int => Int causes Write(*), Raise(*) except Raise(Int)), Int) => Int causes \
     Write(*), Raise(*) except Raise(Int)"
)]
#[case::a_variable_beside_a_raise_top_written_back(
    indoc! {"
        pub def both(E <: Effect, f: (Int => Int causes E), g: (Int => Int causes (Raise(*) except Raise(Int))), x: Int) => Int causes E, (Raise(*) except Raise(Int)):
            f(x) + g(x)
        pub h: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes Raise(*) except Raise(Int)), Int) => Int causes E, (Raise(*) except Raise(Int)) = both
    "},
    "pub h: forall (E <: Effect) ((Int => Int causes E), (Int => Int causes Raise(*) except \
     Raise(Int)), Int) => Int causes E, (Raise(*) except Raise(Int))"
)]
#[case::a_raise_held_by_a_wider_one(
    indoc! {"
        def thrower(x: Int) => Int:
            raise 5
        pub def both(E <: Effect, f: (Int => Int causes E), x: Int) => Int:
            f(x) + thrower(x)
        pub h: forall (E <: Effect) ((Int => Int causes E), Int) => Int causes E, Raise(Int) = both
    "},
    "pub h: forall (E <: Effect) ((Int => Int causes E), Int) => Int causes Raise(Int), E"
)]
#[case::raises_of_one_type_from_two_sites(
    "g: Int => Int causes Raise(Int) = \\x -> x\npub h: Int => Int causes Raise(Int) = g\n",
    "pub h: Int => Int causes Raise(Int)"
)]
#[case::raises_taken_from_effect_caught_by_type(
    indoc! {"
        pub def safe(f: (Int => Int causes Raise(Int), Effect except Raise(*)), x: Int) => Int:
            try:
                f(x)
            except Int:
                0
    "},
    "pub safe: ((Int => Int causes Raise(Int), Effect except Raise(*)), Int) => Int causes Effect \
     except Raise(*)"
)]
#[case::a_loop_running_effect_but_writes_and_raises(
    indoc! {"
        def loop_over(f: (Int => Int causes Effect except (Write(*), Raise(*))), xs):
            for x in xs:
                f(x)
            0
        pub def go(a, b) => Int:
            loop_over(\\y -> y, a ++ b)
    "},
    "pub go: forall (A, B) (A => Int, B => Int) => Int causes Effect except (Write(*), Raise(*))"
)]
#[case::returned_raising(
    indoc! {"
        pub def maker(f: (Int => Int causes Raise(*))) => Int => Int causes Raise(*):
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "pub maker: (Int => Int causes Raise(*)) => Int => Int causes Raise(*)"
)]
#[case::public_raising_beside_an_induction_variable(
    "cnt := 0\nfor x in [1, 2]:\n    cnt += x\npub g: Int => Int causes Raise(*) = \\x -> x\n",
    "pub g: Int => Int causes Raise(*)"
)]
fn a_top_is_written(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(code);
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// What a top holds is checked like any capability, and a clause or a bound taking away what
/// none of its tops holds, or naming what is not a capability, is refused.
#[rstest]
#[case::a_commit_the_type_takes_away(
    indoc! {"
        stock: Cell(Int) := 0
        def commits(x: Int) => Int:
            with begin():
                stock := x
            x
        pub def apply(f: (Int => Int causes Effect except RunTransaction), x: Int) => Int:
            f(x)
        pub def bad(x: Int) => Int:
            apply(commits, x)
    "},
    "this has `RunTransaction`, which the function type it must have does not state"
)]
#[case::a_transactional_write_beyond_every_write(
    indoc! {"
        stock: Cell(Int) := 0
        def commits(x: Int) => Int:
            with begin():
                stock := x
            x
        pub def apply(f: (Int => Int causes Write(*)), x: Int) => Int:
            f(x)
        pub def bad(x: Int) => Int:
            apply(commits, x)
    "},
    "this has `WriteCell(stock)`, which the function type it must have does not state"
)]
#[case::a_transaction_beyond_every_read(
    indoc! {"
        stock: Cell(Int) := 0
        def reads(x: Int) => Int requires Transaction:
            stock + x
        pub def apply(f: (Int => Int requires Read(*)), x: Int) => Int:
            f(x)
        pub def bad(x: Int) => Int:
            apply(reads, x)
    "},
    "this has `Transaction`, which the function type it must have does not state"
)]
#[case::a_commit_the_bound_takes_away(
    indoc! {"
        stock: Cell(Int) := 0
        def commits(x: Int) => Int:
            with begin():
                stock := x
            x
        pub def apply(E <: Effect except RunTransaction, f: (Int => Int causes E), x: Int) => Int causes only E:
            f(x)
        pub def bad(x: Int) => Int:
            apply(commits, x)
    "},
    "this has `RunTransaction`, which the bound of the clause variable it reaches takes away"
)]
#[case::a_write_the_bound_takes_away(
    indoc! {"
        cnt := 0
        for x in [1, 2]:
            cnt += x
        def bump(x: Int) => Int:
            cnt += x
            x
        def apply(E <: Effect except Write(*), f: (Int => Int requires Read(*) causes E), x: Int) => Int causes only E:
            f(x)
        y = apply(bump, 1)
    "},
    "this has `Write(cnt)`, which the bound of the clause variable it reaches takes away"
)]
#[case::a_variable_beyond_a_top_taking_away(
    "pub def apply(E <: Effect, f: (Int => Int causes E), x: Int) => Int causes only Effect except \
     RunTransaction:\n    f(x)\n",
    "this has `E`, which the definition's clause, bounded by `only` or `nothing`, does not list"
)]
#[case::a_variable_beyond_its_clause_taking_less(
    "pub def apply(E <: Effect, f: (Int => Int causes E except RunTransaction), x: Int) => Int \
     causes only (E except AffectWorld):\n    f(x)\n",
    "this has `E except RunTransaction`, which the definition's clause, bounded by `only` or \
     `nothing`, does not list"
)]
#[case::a_function_beyond_a_variable_taking_away(
    indoc! {"
        stock: Cell(Int) := 0
        def commits(x: Int) => Int:
            with begin():
                stock := x
            x
        def apply(E <: Effect, f: (Int => Int causes E except RunTransaction), x: Int) => Int:
            f(x)
        pub def bad(x: Int) => Int:
            apply(commits, x)
    "},
    "this has `RunTransaction`, which the function type it must have does not state"
)]
#[case::a_capability_in_parentheses(
    "pub def g(f: (Int => Int causes (RunTransaction except AffectWorld)), x: Int) => Int:\n    \
     f(x)\n",
    "parentheses give a top or a clause variable an `except` of its own"
)]
#[case::a_top_in_parentheses_taking_nothing(
    "pub def g(f: (Int => Int causes (Write(*) except RunTransaction)), x: Int) => Int:\n    f(x)\n",
    "`except RunTransaction` takes nothing away"
)]
#[case::except_with_nothing_to_take(
    "pub def f(x: Int) => Int causes RunTransaction except AffectWorld:\n    x\n",
    "`except` takes capabilities out of a clause's variables and its tops"
)]
#[case::except_taking_nothing_from_its_tops(
    "pub def f(g: (Int => Int causes Write(*) except RunTransaction), x: Int) => Int:\n    g(x)\n",
    "`except RunTransaction` takes nothing away: no top of this clause holds any of it"
)]
#[case::except_taking_effect(
    "pub def f(g: (Int => Int causes Effect except Effect), x: Int) => Int:\n    g(x)\n",
    "`except` takes capabilities away, such as `RunTransaction` or `Write(*)`, not a clause \
     variable, `Effect`, `Context` or `_`"
)]
#[case::except_naming_no_variable(
    "pub def f(g: (Int => Int causes Write(*) except Write(q)), x: Int) => Int:\n    g(x)\n",
    "`Write(q)` names no variable in scope of the kind it takes"
)]
#[case::every_read_in_causes(
    "pub def f(g: (Int => Int causes Read(*)), x: Int) => Int:\n    g(x)\n",
    "`Read` is not an effect"
)]
#[case::every_write_in_requires(
    "pub def f(g: (Int => Int requires Write(*)), x: Int) => Int:\n    g(x)\n",
    "`Read(x)`, the tops `Context`, `ReadCell(*)` and `Read(*)`, clause variables bounded by \
     `Context`"
)]
#[case::a_top_in_parentheses_taking_everything(
    indoc! {"
        pub def g(f: (Int => Int causes (Write(*) except Write(*))), x: Int) => Int:
            f(x)
    "},
    "this `except` takes away all of `Write(*)`, so it holds nothing"
)]
#[case::except_taking_everything_from_a_top(
    indoc! {"
        pub def g(f: (Int => Int causes Write(*), Append(*) except Write(*)), x: Int) => Int:
            f(x)
    "},
    "this `except` takes away all of `Write(*)`, so it holds nothing"
)]
#[case::an_associated_type_bound_taking_capabilities(
    indoc! {"
        trait Sized(T):
            Size <: Int except RunTransaction
            def size(t: T) => Size
    "},
    "`except` takes capabilities out of a bound of `Effect` or `Context`, and this bound is a type"
)]
#[case::a_block_around_effect(
    indoc! {"
        pub def apply(f: (Int => Int causes Effect), x: Int) => Int:
            with begin():
                f(x)
            x
    "},
    "transactions do not nest"
)]
#[case::a_top_level_requiring_context(
    "g: Int => Int requires Context = \\x -> x\ny = g(1)\n",
    "this requires `Transaction` outside a `with begin():` block"
)]
#[case::a_raise_the_type_takes_away(
    indoc! {"
        def thrower(x: Int) => Int:
            raise 5
        pub def apply(f: (Int => Int causes Effect except Raise(Int)), x: Int) => Int:
            f(x)
        pub def bad(x: Int) => Int:
            apply(thrower, x)
    "},
    "this has `Raise({Int where _ == 5})`, which the function type it must have does not state"
)]
#[case::an_instance_beyond_its_associated_bound(
    indoc! {"
        trait Act(T):
            Does <: Effect except Raise(*)
            def act(t: T) => Int causes Does
        type Box = Int
        instance Act(Box):
            def act(t):
                raise 3
    "},
    "this has `Raise({Int where _ == 3})`, which the bound of the clause variable it reaches takes \
     away"
)]
fn a_top_is_checked(#[case] code: &str, #[case] needle: &str) {
    let errors = errors_of(code);
    assert!(errors.contains(needle), "{errors}");
}

/// A capability that takes an argument takes a list, which is the capabilities it names
/// (`docs/chl-spec.md`, "Writing requirements and effects").
#[rstest]
#[case::writes(
    "causes RunTransaction, WriteCell(stock, orders)",
    "causes RunTransaction, WriteCell(stock), WriteCell(orders)"
)]
#[case::reads(
    "requires ReadCell(stock, orders)",
    "requires ReadCell(stock), ReadCell(orders)"
)]
#[case::taken_away(
    "causes Effect except WriteCell(stock, orders)",
    "causes Effect except (WriteCell(stock), WriteCell(orders))"
)]
fn a_capability_takes_a_list(#[case] list: &str, #[case] items: &str) {
    let code = |clause: &str| {
        indoc! {"
            stock: Cell(Int) := 10
            orders: Cell(Int) := 0
            pub def apply(f: (Int => Int {clause}), x: Int) => Int:
                f(x)
        "}
        .replace("{clause}", clause)
    };
    assert_eq!(interface_of(&code(list)), interface_of(&code(items)));
}

/// Each capability a list names is in its clause, so a body writing both variables meets `only`
/// with a list naming both.
#[test]
fn a_list_bounds_a_clause() {
    interface_of(indoc! {"
        stock: Cell(Int) := 10
        orders: Cell(Int) := 0
        pub def take(n: Int) => Int causes only RunTransaction, WriteCell(stock, orders):
            with begin():
                stock := stock - n
                orders := orders + n
            n
    "});
}

/// A top is written with `*`, so `_`, a hole in a clause, is refused as a capability's argument,
/// and a list naming a top beside what the top holds is refused.
#[rstest]
#[case::a_hole_for_a_top(
    "pub def f(g: (Int => Int causes Write(_)), x: Int) => Int:\n    g(x)\n",
    "`_` in a clause is a hole that inference fills, so a top is written with `*`: `Write(*)`"
)]
#[case::a_hole_for_a_runs_top(
    "pub def f(x: Int) => Int requires ReadCell(h::_):\n    x\n",
    "a top is written with `*`: `ReadCell(h::*)`"
)]
#[case::a_top_beside_what_it_holds(
    indoc! {"
        stock: Cell(Int) := 10
        pub def f(g: (Int => Int causes WriteCell(*, stock)), x: Int) => Int:
            g(x)
    "},
    "`WriteCell(*)` holds `WriteCell(stock)`, so this list names it twice"
)]
#[case::a_top_twice(
    "pub def f(g: (Int => Int causes Write(*, *)), x: Int) => Int:\n    g(x)\n",
    "`Write(*)` holds `Write(*)`, so this list names it twice"
)]
fn a_capability_list_is_checked(#[case] code: &str, #[case] needle: &str) {
    let errors = errors_of(code);
    assert!(errors.contains(needle), "{errors}");
}

/// A top holding writes or reads names every mutable variable, and one holding appends every
/// feed, so a function whose type holds one leaves no scope that binds what it names: a body
/// binding one, or a module whose top level binds an induction variable (`docs/chl-spec.md`,
/// "Discharging requirements and effects").
#[rstest]
#[case::effect_returned_from_a_body_binding_a_variable(
    indoc! {"
        def maker(f: (Int => Int causes Effect)) => Int => Int causes Effect:
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "which names every variable, a variable this function binds among them"
)]
#[case::every_write_returned_from_a_body_binding_a_variable(
    indoc! {"
        def maker(f: (Int => Int causes Write(*))) => Int => Int causes Write(*):
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "this returns a function that has `Write(*)`, which names every variable"
)]
#[case::every_read_returned_from_a_body_binding_a_variable(
    indoc! {"
        def maker(f: (Int => Int requires Read(*))) => Int => Int requires Read(*):
            c := 0
            for x in [1, 2]:
                c += x
            \\x -> f(x) + 1
    "},
    "this returns a function that has `Read(*)`, which names every variable"
)]
#[case::effect_public_beside_an_induction_variable(
    "cnt := 0\nfor x in [1, 2]:\n    cnt += x\npub g: Int => Int causes Effect = \\x -> x\n",
    "`g` is public and its type has `Effect`"
)]
#[case::every_write_public_beside_an_induction_variable(
    "cnt := 0\nfor x in [1, 2]:\n    cnt += x\npub g: Int => Int causes Write(*) = \\x -> x\n",
    "`g` is public and its type has `Write(*)`"
)]
#[case::an_annotation_naming_an_induction_variable(
    "cnt := 0\nfor x in [1, 2]:\n    cnt += x\npub g: Int => Int causes Write(cnt) = \\x -> x\n",
    "`g` is public and its type has `Write(cnt)`"
)]
fn a_top_names_every_variable(#[case] code: &str, #[case] needle: &str) {
    let errors = errors_of(code);
    assert!(errors.contains(needle), "{errors}");
}

/// A top holding what makes iterations interact orders a loop running it, so a call giving the
/// loop a concatenation is refused (`docs/chl-spec.md`, "Ordered loops").
#[rstest]
#[case::effect("Effect")]
#[case::every_write("Write(*)")]
#[case::every_raise("Raise(*)")]
fn a_top_orders_a_loop(#[case] top: &str) {
    let errors = errors_of(&format!(
        "def loop_over(f: (Int => Int causes {top}), xs):\n    for x in xs:\n        f(x)\n    \
         0\npub def go(a, b) => Int:\n    loop_over(\\y -> y, a ++ b)\n"
    ));
    assert!(
        errors.contains(&format!(
            "this call runs a loop in its source's position order, since the loop's body causes \
             `{top}`, but the source this call gives it has the positions of a concatenation"
        )),
        "{errors}"
    );
}

/// A clause variable bounded by `Effect` may hold `Raise(*)`, so a `try` around a call causing it
/// is refused as one around `Raise(*)` is, naming the variable, whatever a use passes
/// (`docs/chl-spec.md`, "Exceptions").
#[test]
fn a_try_around_a_raising_clause_variable_names_it() {
    let errors = errors_of(indoc! {"
        def recover(E <: Effect, f: (Int => Int causes E), x: Int) => Int causes E:
            try:
                f(x)
            except Int as e:
                e + 1
    "});
    assert!(
        errors.contains(
            "this `except Int` is around a call that may cause `E`, whose bound holds `Raise(*)`"
        ),
        "{errors}"
    );
}

/// `Effect` and `Raise(*)` raise every type: a `try` around either catches nothing, and a top
/// level calling either raises past the program (`docs/chl-spec.md`, "Exceptions").
#[rstest]
#[case::effect("Effect")]
#[case::every_raise("Raise(*)")]
fn a_top_raises_every_type(#[case] top: &str) {
    let errors = errors_of(&format!(
        "pub def safe(f: (Int => Int causes {top}), x: Int) => Int:\n    try:\n        f(x)\n    \
         except Int:\n        0\n"
    ));
    assert!(
        errors.contains(&format!(
            "this `except Int` is around a call that may cause `{top}`, which raises every type"
        )),
        "{errors}"
    );
    let errors = errors_of(&format!("g: Int => Int causes {top} = \\x -> x\ng(1)\n"));
    assert!(
        errors.contains(&format!("this raises `{top}`, which nothing catches")),
        "{errors}"
    );
}
