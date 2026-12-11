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

#[rstest]
#[case::exact(0, 0, None)]
#[case::wrong_effect(0, 1, Some("WriteCell(stock[0])"))]
#[case::wrong_context(1, 0, Some("ReadCell(stock[0])"))]
fn a_clause_family_reads_the_callback_contract_at_its_argument(
    #[case] read: u32,
    #[case] write: u32,
    #[case] error: Option<&str>,
) {
    let inferred = indoc! {"
        pub def invoke(f: ((k: Int) => Int requires _ causes _)):
            f(0)
    "};
    let interface = interface_of(inferred);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub invoke: "))
        .unwrap();
    assert_eq!(
        ty,
        "forall (R: Int => Context, E: Int => Effect) ((k: Int) => Int requires R(k) causes E(k)) => Int requires R(0) causes E(0)"
    );
    let declared = indoc! {"
        def invoke(R: Int => Context, E: Int => Effect,
                  f: ((k: Int) => Int requires R(k) causes E(k))) => Int requires R(0) causes E(0):
            f(0)
    "};
    let written = format!(
        indoc! {r"
        invoke: {} = \f -> f(0)
    "},
        ty
    );
    // An unnamed parameter can still supply its key. Pass it through a
    // second function so the outer call must substitute the key twice.
    let forwarded = indoc! {"
        pub def forward(f: (Int => Int requires _ causes _), x: Int):
            f(x)
    "};
    let handled = indoc! {"
        pub def forward(f: (Int => Int requires _ causes _), x: Int):
            try:
                f(x)
            except Int:
                7
    "};
    let annotate = |definition: &str| {
        let interface = interface_of(definition);
        let forward_ty = interface
            .lines()
            .find_map(|line| line.strip_prefix("pub forward: "))
            .unwrap();
        assert!(!forward_ty.contains("Join("), "{forward_ty}");
        format!(
            indoc! {"
            {}
            written: {} = forward
        "},
            definition, forward_ty
        )
    };
    let wrapper = indoc! {"
        def invoke(f: ((k: Int) => Int requires _ causes _)):
            forward(f, 0)
    "};
    let flipped = indoc! {"
        pub def forward(x: Int, f):
            f(x)
    "};
    // The first call uses the public argument. Its key remains known
    // even when the second callback receives an intermediate result.
    let composed = indoc! {r"
        def apply(f, g, x):
            g(f(x))
        def invoke(f: (Int => Int requires _ causes _)):
            apply(f, \k -> k, 0)
    "};
    let flipped_wrapper = wrapper.replace("forward(f, 0)", "forward(0, f)");
    let setup = indoc! {"
        stock: Cell(Map(Int, Int)) := box(map([(0, 1), (1, 2)]))
        def set_at(k: Int) => Int requires Transaction, ReadCell(stock[k]) causes only WriteCell(stock[k]):
            stock[k] := 7
            k
    "};
    for declaration in [
        inferred,
        declared,
        &written,
        composed,
        &format!("{forwarded}{wrapper}"),
        &format!("{flipped}{flipped_wrapper}"),
        &format!(
            "{}{}",
            annotate(flipped),
            flipped_wrapper.replace("forward(", "written(")
        ),
        &format!(
            "{}{}",
            annotate(forwarded),
            wrapper.replace("forward(", "written(")
        ),
        &format!(
            "{}{}",
            annotate(handled),
            wrapper.replace("forward(", "written(")
        ),
    ] {
        let uses = indoc! {"
            def outer() requires only Transaction, ReadCell(stock[READ]) causes only WriteCell(stock[WRITE]):
                invoke(set_at)
            with begin():
                outer()
            sum(await_final(stock))
        "}
        .replace("READ", &read.to_string())
        .replace("WRITE", &write.to_string());
        let source = format!("{setup}{declaration}{uses}");
        if let Some(message) = error {
            super::helpers::check_compile_error(&source, message);
        } else {
            check_scalar(&source, Value::int(9));
        }
    }
}

/// The second call writes to key 1. Losing its argument's exact value
/// must never turn permission for key 0 alone into a sufficient bound.
#[test]
fn a_composed_callback_accounts_for_the_second_calls_key() {
    let definition = indoc! {"
        pub def twice(f, x: Int) => Int:
            f(f(x))
    "};
    let interface = interface_of(definition);
    let signature = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub twice: "))
        .unwrap();
    let written = format!("written: {signature} = twice");
    for (call, annotation) in [("twice", ""), ("written", written.as_str())] {
        let source = indoc::formatdoc! {"
            stock: Cell(Map(Int, Int)) := box(map([(0, 1), (1, 2)]))
            def step(k: Int) => Int requires Transaction, ReadCell(stock[k]) causes only WriteCell(stock[k]):
                stock[k] := 7
                k ^+ 1
            {definition}
            {annotation}
            def outer() requires only Transaction, ReadCell(stock) causes only WriteCell(stock):
                {call}(step, 0)
            with begin():
                outer()
            sum(await_final(stock))
        "};
        check_scalar(&source, Value::int(14));
        for capability in ["ReadCell", "WriteCell"] {
            let limited = source.replace(
                &format!("{capability}(stock)"),
                &format!("{capability}(stock[0])"),
            );
            super::helpers::check_compile_error(
                &limited,
                &format!("this has `{capability}(stock["),
            );
        }
    }
}

#[test]
fn a_clause_family_checks_the_type_of_its_argument() {
    super::helpers::check_compile_error(
        indoc! {r#"
            def invoke(E: Int => Effect, f: ((k: Int) => Int causes E(k))) => Int causes E("wrong"):
                f(0)
            invoke(\k -> k)
        "#},
        "an argument of the clause family `E`: expected Int, found String",
    );
}

#[rstest]
#[case::same_domain("a", "b", "E: Int => Effect", "causes E(a), E(b)")]
#[case::different_domains(
    "0",
    "1",
    "E: {Int where _ == 0} => Effect, R1: {Int where _ == 1} => Context, E1: {Int where _ == 1} => Effect",
    "causes E(0), E1(1)"
)]
fn a_shared_clause_family_needs_one_index_domain(
    #[case] first: &str,
    #[case] second: &str,
    #[case] domains: &str,
    #[case] calls: &str,
) {
    let interface = interface_of(&indoc::formatdoc! {"
        pub def invoke(f, a: Int, b: Int):
            f({first})
            f({second})
            0
    "});
    assert!(interface.contains(domains), "{interface}");
    assert!(interface.contains(calls), "{interface}");
}

#[test]
fn a_wildcard_clause_index_covers_an_exact_index() {
    let source = indoc! {"
        pub def invoke(E: Int => Effect, f: ((k: Int) => Int causes E(k))) => Int causes only E(_):
            f(0)
    "};
    interface_of(source);
    let wrong = source.replace("only E(_)", "only E(1)");
    assert!(errors_of(&wrong).contains("this has `E(0)`"));
}

#[test]
fn a_clause_family_exclusion_uses_the_callback_argument() {
    super::helpers::check_compile_error(
        indoc! {"
            stock: Cell(Map(Int, Int)) := box(map([(0, 1), (1, 2)]))
            def set_at(k: Int) => Int requires Transaction causes only WriteCell(stock[k]):
                stock[k] := 7
                k
            def invoke(E: Int => Effect,
                       f: ((k: Int) => Int requires Transaction causes E(k) except WriteCell(stock[k]))) => Int:
                f(0)
            with begin():
                invoke(set_at)
        "},
        "this has `WriteCell(stock[k])`, which the function type it must have does not state",
    );
}

#[test]
fn a_written_and_an_inferred_callback_contribute_independent_effects() {
    let definitions = indoc! {"
        stock: Cell(Int) := 0
        def commits(x: Int) => Int:
            with begin():
                stock := x
            x
        def apply(E <: Effect except RunTransaction, f: (Int => Int causes E), g, x: Int) => Int:
            g(f(x))
    "};
    check_scalar(
        &format!("{definitions}apply(\\x -> x, commits, 7)"),
        Value::int(7),
    );
    super::helpers::check_compile_error(
        &format!("{definitions}apply(commits, \\x -> x, 7)"),
        "which the bound of the clause variable it reaches takes away",
    );
    let limited = indoc! {"
        def limited(x: Int) => Int causes nothing:
            apply(\\z -> z, commits, x)
        limited(7)
    "};
    super::helpers::check_compile_error(&format!("{definitions}{limited}"), "does not list");
}

#[rstest]
#[case::pure("Square", false)]
#[case::raises("Circle", true)]
fn effect_of_a_result_selected_trait(#[case] result: &str, #[case] raises: bool) {
    let definitions = indoc! {"
        pub type Circle = Int
        pub type Square = Int
        pub trait Make(T):
            Does <: Effect
            def make(n: Int) => T causes Does
        instance Make(Circle):
            def make(n):
                if n > 0:
                    Circle::new(n)
                else:
                    raise \"nonpositive\"
        instance Make(Square):
            def make(n):
                Square::new(n)
        pub def f(n: Int) => Int causes nothing:
            x: RESULT = summon(Make(_))::make(n)
            x.extract()
        f(0)
    "};
    let source = definitions.replace("RESULT", result);
    if raises {
        super::helpers::check_compile_error(&source, "this has `Raise(");
    } else {
        check_scalar(&source, Value::int(0));
    }
}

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

#[rstest]
#[case::excluded("Int", true)]
#[case::admitted("String", false)]
fn a_wildcard_excludes_the_raised_type_at_each_call(#[case] ty: &str, #[case] excluded: bool) {
    let source = format!(
        "{}pub def call(x: {ty}) => Int:\n    apply(thrower, x)\n",
        indoc! {"
        def thrower(x: Int) => Int:
            raise 5
        def apply(T, f: (Int => Int causes Effect except Raise(T)), x: T) => Int:
            f(1)
    "}
    );
    if excluded {
        let errors = errors_of(&source);
        assert!(errors.contains("this has `Raise({Int where _ == 5})`, which the function type it must have does not state"), "{errors}");
    } else {
        interface_of(&source);
    }
}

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
fn an_interface_names_written_and_inferred_effect_parameters_separately() {
    let interface = interface_of(indoc! {"
        pub def apply(E <: Effect, f: (Int => Int causes E), g, x: Int) => Int:
            g(f(x))
    "});
    assert!(
        interface.contains(
            "pub apply: forall (E <: Effect, R: Int => Context, E1: Int => Effect) \
             ((Int => Int causes E), ((x: Int) => Int requires R(x) causes E1(x)), Int) => Int \
             requires R(_) causes E, E1(_)"
        ),
        "{interface}"
    );
}

/// Printing and reading a higher-order type preserves each clause even when the
/// definition never calls its argument. Test the inferred and written calls independently.
#[rstest]
#[case::pure("causes nothing", "", &[])]
#[case::integer_exceptions("causes Raise(Int)", " causes Raise(Int)", &["fail"])]
#[case::effects("causes _", " causes _", &["fail", "fail_string"])]
#[case::requirements("requires _", " requires _", &["read_stock"])]
#[case::both("requires _ causes _", " requires _ causes _", &["fail", "fail_string", "read_stock"])]
fn an_unused_callbacks_clauses_round_trip(
    #[case] annotation: &str,
    #[case] printed: &str,
    #[case] allowed: &[&str],
) {
    let definition = format!("pub def ignore(f: (Int => Int {annotation})):\n    7\n");
    let interface = interface_of(&definition);
    let ty = interface
        .lines()
        .find_map(|l| l.strip_prefix("pub ignore: "))
        .unwrap();
    assert_eq!(ty, format!("(Int => Int{printed}) => {{Int where _ == 7}}"));
    let callbacks = indoc! {"
        stock: Cell(Int) := 0
        def pure(x: Int) => Int:
            x
        def fail(x: Int) => Int:
            raise x
        def fail_string(x: Int) => Int:
            raise \"failed\"
        def read_stock(x: Int) => Int:
            stock
    "};
    for (binding, call) in [
        ("".to_owned(), "ignore"),
        (format!("alias: {ty} = \\f -> 7\n"), "alias"),
    ] {
        for (callback, diagnostic) in [
            ("pure", ""),
            ("fail", "Raise(Int)"),
            (
                "fail_string",
                if annotation == "causes Raise(Int)" {
                    "Type mismatch for the exception type the written function type lists: expected Int, found String"
                } else {
                    "Raise({String"
                },
            ),
            ("read_stock", "Transaction"),
        ] {
            let program_text = format!("{definition}{callbacks}{binding}{call}({callback})\n");
            if callback == "pure" || allowed.contains(&callback) {
                check_scalar(&program_text, Value::int(7));
            } else {
                let errors = super::modules::compile_errors(&program(&program_text, &[]));
                assert!(
                    errors.contains(diagnostic)
                        && errors.contains(&format!("{call}({callback})"))
                        && errors.contains("required here"),
                    "{errors}"
                );
            }
        }
    }
}

#[test]
fn a_nested_callback_keeps_its_own_open_clause() {
    let interface = interface_of(indoc! {"
        pub def ignore(f: ((Int => Int causes _) => Int)):
            7
    "});
    assert!(
        interface.contains("pub ignore: ((Int => Int causes _) => Int) =>"),
        "{interface}"
    );
}

#[test]
fn a_filtered_callback_input_checks_the_call_after_round_trip() {
    let definition = indoc! {"
        pub def ignore(E <: Effect, f: (Int => Int causes E except Raise(String))):
            7
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub ignore: "))
        .unwrap();
    assert_eq!(
        ty,
        "forall (E <: Effect) (Int => Int causes E except Raise(String)) => {Int where _ == 7}"
    );
    for (binding, call) in [
        (String::new(), "ignore"),
        (format!("alias: {ty} = \\f -> 7\n"), "alias"),
    ] {
        let good = indoc! {"
            def fail(n: Int) => Int:
                raise n
        "};
        let bad = indoc! {"
            def fail(n: Int) => Int:
                raise \"failed\"
        "};
        check_scalar(
            &format!("{definition}{binding}{good}{call}(fail)\n"),
            Value::int(7),
        );
        let errors = errors_of(&format!("{definition}{binding}{bad}{call}(fail)\n"));
        assert!(
            errors.contains("Raise({String") && errors.contains("required here"),
            "{errors}"
        );
    }
}

#[rstest]
#[case::one(
    indoc! {"
        pub def forward(f: (Int => Int causes _), x: Int) => Int:
            f(x)
    "},
    "forward",
    "pure, 7",
    &["fail, x"],
)]
#[case::inferred_return(
    indoc! {"
        pub def forward(f: ((n: Int) => _ causes _), x: Int) => Int:
            f(x)
    "},
    "forward",
    "pure, 7",
    &["fail, x"],
)]
#[case::inferred_callback(
    indoc! {"
        pub def forward(f, x: Int) => Int:
            f(x)
    "},
    "forward",
    "pure, 7",
    &["fail, x"],
)]
#[case::independent(TWO_CALLBACKS, "both", "pure, pure, 7", &["fail, pure, x", "pure, fail, x"])]
fn forwarding_callbacks_preserves_the_callers_bound(
    #[case] definition: &str,
    #[case] name: &str,
    #[case] allowed: &str,
    #[case] refused: &[&str],
) {
    let interface = interface_of(definition);
    let exported = format!("pub {name}: ");
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix(&exported))
        .unwrap();
    let callbacks = indoc! {"
        def pure(x: Int) => Int:
            x
        def fail(x: Int) => Int:
            raise x
    "};
    for (binding, call) in [
        (String::new(), name),
        (format!("written: {ty} = {name}\n"), "written"),
    ] {
        let prefix = format!("{definition}\n{callbacks}{binding}");
        check_scalar(&format!("{prefix}{call}({allowed})\n"), Value::int(7));
        for args in refused {
            let application = indoc::formatdoc! {"
                def bounded(x: Int) => Int causes nothing:
                    {call}({args})
                bounded(7)
            "};
            let errors = errors_of(&format!("{prefix}{application}"));
            assert!(
                errors.contains("Raise(Int)") && errors.contains("does not list"),
                "{errors}"
            );
        }
    }
}

#[test]
fn a_callback_with_a_record_result_round_trips() {
    use cambra::ccl::load::{InMemory, LoadedProgram, RootFile};

    let definition = indoc! {"
        pub def forward(f, x: Int) => {value: Int}:
            f(x)
    "};
    let declared = LoadedProgram::load(
        RootFile {
            path: "wrapper.cambra".to_owned(),
            module: None,
            text: definition.to_owned(),
        },
        &mut InMemory::default(),
    );
    let interface = check_program(&mut GlobalContext::default(), &declared).unwrap();
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub forward: "))
        .unwrap();
    assert!(!ty.contains(" where ["), "{ty}");
    // The interface spells local labels in the defining module's scope.
    // Check both exports from a client, where the same label needs its qualifier.
    let wrapper = indoc::formatdoc! {"
        {definition}
        pub written: {ty} = \\f, x -> forward(f, x)
    "};
    let modules = [("wrapper", wrapper.as_str())];
    for name in ["forward", "written"] {
        let good = indoc::formatdoc! {"
            import wrapper
            wrapper::{name}(\\x -> (wrapper::value=x), 7).wrapper::value
        "};
        super::helpers::check_program_scalar(&program(&good, &modules), Value::int(7));
        let bad = indoc::formatdoc! {r#"
            import wrapper
            wrapper::{name}(\x -> (wrapper::value="no"), 7).wrapper::value
        "#};
        let errors = super::modules::compile_errors(&program(&bad, &modules));
        assert!(
            errors.contains("String") && errors.contains("Int"),
            "{errors}"
        );
        let wrong_label = indoc::formatdoc! {"
            import wrapper
            wrapper::{name}(\\x -> (value=x), 7).wrapper::value
        "};
        let errors = super::modules::compile_errors(&program(&wrong_label, &modules));
        assert!(errors.contains("No field .wrapper::value"), "{errors}");
    }
}

#[test]
fn a_generic_callback_contract_keeps_its_dependent_result_after_round_trip() {
    let definition = indoc! {"
        pub def call(f, x):
            f(x)
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub call: "))
        .unwrap();
    let callbacks = indoc! {"
        def increment(x: Int):
            x ^+ 1
        def fail(x: Int) => Int:
            raise x
    "};
    for (binding, call) in [
        (String::new(), "call"),
        (format!("written: {ty} = call\n"), "written"),
    ] {
        let prefix = format!("{definition}{callbacks}{binding}");
        let allowed = indoc! {"
            result: {Int where _ == 8} = {call}(increment, 7)
            result
        "}
        .replace("{call}", call);
        check_scalar(&format!("{prefix}{allowed}"), Value::int(8));
        let wrong_result = allowed.replace("_ == 8", "_ == 9");
        let errors = errors_of(&format!("{prefix}{wrong_result}"));
        assert!(errors.contains("Annotation mismatch"), "{errors}");
        let refused = indoc! {"
            def bounded(x: Int) => Int causes nothing:
                {call}(fail, x)
            bounded(7)
        "}
        .replace("{call}", call);
        let errors = errors_of(&format!("{prefix}{refused}"));
        assert!(
            errors.contains("Raise(Int)") && errors.contains("does not list"),
            "{errors}"
        );
    }
}

#[test]
fn a_refined_exception_handler_checks_the_same_calls_after_round_trip() {
    let definition = indoc! {"
        pub def recover(f: (Int => Int causes _), x: Int) => Int:
            try:
                f(x)
            except {Int where _ == 1}:
                7
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub recover: "))
        .unwrap();
    let callbacks = indoc! {"
        def narrow(x: Int) => Int:
            raise 1
        def broad(x: Int) => Int:
            raise x
    "};
    for (binding, call) in [
        (String::new(), "recover"),
        (format!("written: {ty} = recover\n"), "written"),
    ] {
        let prefix = format!("{definition}{callbacks}{binding}");
        check_scalar(&format!("{prefix}{call}(narrow, 7)\n"), Value::int(7));
        let errors = errors_of(&format!("{prefix}{call}(broad, 7)\n"));
        assert!(
            errors.contains("this call fails its `CatchableBy` bound"),
            "{errors}"
        );
    }
}

#[test]
fn an_independent_hole_beside_a_declared_effect_stays_open() {
    let interface = interface_of(indoc! {"
        pub def unused(E <: Effect, f: (Int => Int causes E, _), g: (Int => Int causes E)):
            7
    "});
    assert!(
        interface.contains("((Int => Int causes E, _), (Int => Int causes E))"),
        "{interface}"
    );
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
// A loop body runs where the loop stands, and so does a comprehension's element.
#[case(
    indoc! {"
        events: Feed(Int)
        pub def report_all(xs):
            for x in xs:
                events << x
    "},
    "report_all",
    "requires r: Iterable(T1), r::Elements <: _ |=> Int causes Append(events)"
)]
#[case(
    indoc! {"
        pub def take_listed(xs):
            [take(x) for x in xs]
    "},
    "take_listed",
    "requires r: Iterable(T1), r::Elements <: _ |=> Int, ReadCell(Module::*) causes RunTransaction, \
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
    "requires r: Iterable(T1), forall (G: Codomain(r::Elements)) (r1: Addable(Int, G), \
     r1::Output <: Int), \
     forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), Write(*))"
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
    "requires r: Iterable(T1), r::Elements <: _ |=> Int"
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
    "requires r: Iterable(T1), forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), Write(*))"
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

#[test]
fn calls_to_a_writer_share_the_element_type_of_its_feed() {
    let writer = indoc! {"
        out: Feed(_)
        def report_all(xs):
            for x in xs:
                out << x
        report_all([1, 2])
    "};
    check_scalar(
        &format!("{writer}report_all([3])\nsum(out)\n"),
        Value::int(6),
    );
    let errors = super::modules::compile_errors(&program(
        &format!("{writer}report_all([\"x\"])\nout\n"),
        &[],
    ));
    assert!(
        errors.contains("Int") && errors.contains("String"),
        "{errors}"
    );
}

#[test]
fn a_collection_contributes_its_effects_at_construction() {
    check_scalar(
        indoc! {"
            out: Feed(_)
            def report(n: Int) => Int:
                out << n
                n
            def build(x: Int):
                [report(x), report(x + 1)]
            def read(xs: _ |=> Int) => Int causes nothing:
                sum(xs)
            out << 0
            ys = build(1)
            read(ys) * 100 + sum(out)
        "},
        Value::int(303),
    );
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

#[test]
fn a_closed_comparison_in_an_annotation_round_trips() {
    let definition = indoc! {"
        pub def limit(n: {Int where _ < 10}) => Int:
            n
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub limit: "))
        .unwrap();
    assert_eq!(ty, "{Int where _ < 10} => Int");
    for (binding, name) in [
        (String::new(), "limit"),
        (format!("written: {ty} = limit\n"), "written"),
    ] {
        check_scalar(&format!("{definition}{binding}{name}(3)"), Value::int(3));
        errors_of(&format!("{definition}{binding}{name}(12)"));
    }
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
    assert_eq!(
        errors
            .matches("which is part of a type and causes nothing")
            .count(),
        1,
        "{errors}"
    );
    assert!(!errors.contains("no compact contract"), "{errors}");
}

const TWO_CALLBACKS: &str = indoc! {"
    pub def both(f: (Int => Int causes _), g: (Int => Int causes _), x: Int):
        g(f(x))
"};

const COMPOSE: &str = indoc! {r"
    pub def compose(f, g):
        \x -> g(f(x))
"};

/// A function whose capabilities are what a function argument's are is polymorphic in them, and
/// its contract names each part a written clause leaves open (`docs/chl-spec.md`, "Writing
/// requirements and effects").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_hole_in_a_written_parameter_type(
    indoc! {"
        pub def call_with(f: (Int => Int causes _), x: Int):
            f(x)
    "},
    "pub call_with: forall (E: Int => Effect) (f: ((x: Int) => Int causes E(x)), x: Int) => Int causes E(x)"
)]
#[case::a_parameter_called_twice(
    indoc! {"
        pub def twice(f, x: Int) => Int:
            f(f(x))
    "},
    "pub twice: forall (T3, R: Int => Context, E: Int => Effect, R1: T3 => Context, E1: T3 => Effect, T1) \
     (f: T1, x: Int) => Int requires T1 <: ((x: Int) => T3 requires R(x) causes E(x)), \
     T1 <: ((x: T3) => Int requires R1(x) causes E1(x)), R(x), R1(_) causes E(x), E1(_)"
)]
#[case::a_parameter_never_called(
    indoc! {"
        pub def keep(f, x: Int):
            x
    "},
    "pub keep: forall (T1) (T1, Int) => Int"
)]
#[case::a_returned_function(
    COMPOSE,
    "pub compose: forall (T5, T8, T7, R: T5 => Context, E: T5 => Effect, R1: T7 => Context, E1: T7 => Effect) \
     (((x1: T5) => T7 requires R(x1) causes E(x1)), ((x1: T7) => T8 requires R1(x1) causes E1(x1))) \
     => (x: T5) => T8 requires R(x), R1(_) causes E(x), E1(_)"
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
    "pub recover: forall (E <: Effect) ((Int => Int causes Raise(Int), E), Int) => Int \
     requires E <: CatchableBy(Int) causes E"
)]
#[case::a_raised_parameter(
    indoc! {"
        pub def f(x):
            raise x
    "},
    "pub f: forall (T1, T2) T1 => T2 causes Raise(T1)"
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
#[case::two_callback_effects(
    TWO_CALLBACKS,
    "pub both: forall (E: Int => Effect, E1: Int => Effect) \
     (f: ((x: Int) => Int causes E(x)), g: ((x: Int) => Int causes E1(x)), x: Int) => Int \
     causes E(x), E1(_)"
)]
fn a_contract_names_the_effects_an_argument_brings(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(code);
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

/// A printed contract is an annotation a program can write: a function type with clauses in a
/// tuple is parenthesized, so the comma after it ends its clause.
#[rstest]
#[case::one_callback(
    "call_with",
    indoc! {"
        pub def call_with(f: (Int => Int causes _), x: Int):
            f(x)
    "},
    "annotated(\\y -> y + 1, 4)",
    5,
    None,
)]
#[case::two_callbacks(
    "both",
    TWO_CALLBACKS,
    "annotated(\\y -> y + 1, \\y -> y * 2, 4)",
    10,
    None
)]
#[case::a_returned_function(
    "compose",
    COMPOSE,
    indoc! {"
        def positive(n: Int) => Bool:
            n > 0
        def choose(b: Bool) => Int:
            7 if b else 9
        annotated(positive, choose)(42)
    "},
    7,
    Some("requires R(x), R1(_) causes E(x), E1(_)"),
)]
#[case::a_callback_inside_try(
    "recover",
    indoc! {"
        pub def recover(g: (Int => Int causes _), x: Int) => Int:
            try:
                g(x)
            except Int:
                7
    "},
    indoc! {"
        def toss(x: Int) => Int:
            raise x
        annotated(toss, 4)
    "},
    7,
    Some("requires E(x) <: CatchableBy(Int) causes E(x) except Raise(Int)"),
)]
#[case::a_callback_at_a_local_value(
    "recover",
    indoc! {"
        pub def recover(g: (Int => Int causes _), x: Int) => Int:
            y = x + 1
            try:
                g(y)
            except Int:
                7
    "},
    indoc! {"
        def toss(x: Int) => Int:
            raise x
        annotated(toss, 4)
    "},
    7,
    Some("requires E(_) <: CatchableBy(Int) causes E(_) except Raise(Int)"),
)]
#[case::a_callback_with_a_bypass(
    "choose",
    indoc! {"
        pub def choose(g: (Int => Int causes _), x: Int, handled: Bool) => Int:
            if handled:
                try:
                    g(x)
                except Int:
                    7
            else:
                g(x)
    "},
    indoc! {"
        def toss(x: Int) => Int:
            raise x
        try:
            annotated(toss, 4, False)
        except Int as n:
            n
    "},
    4,
    Some("requires E(x) <: CatchableBy(Int) causes E(x)"),
)]
#[case::a_handler_with_a_generic_alternative(
    "recover",
    indoc! {"
        pub def recover(g: (Int => Int causes _), x: Int, fallback):
            try:
                g(x)
            except Int:
                fallback
    "},
    indoc! {"
        def toss(x: Int) => Int:
            raise x
        annotated(toss, 4, 7)
    "},
    7,
    Some("E(x) <: CatchableBy(Int) causes E(x) except Raise(Int)"),
)]
fn a_printed_contract_annotates_its_definition(
    #[case] name: &str,
    #[case] definition: &str,
    #[case] call: &str,
    #[case] expected: i64,
    #[case] clauses: Option<&str>,
) {
    let interface = interface_of(definition);
    let prefix = format!("pub {name}: ");
    let contract = interface
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .expect("the interface declares the function");
    if let Some(clauses) = clauses {
        assert!(contract.ends_with(clauses), "{contract}");
    }
    check_scalar(
        &format!(
            indoc! {"
                {}
                annotated: {} = {}
                {}
            "},
            definition, contract, name, call,
        ),
        Value::int(expected),
    );
}

#[rstest]
#[case::matching("E(x)", None)]
#[case::any_argument("E(_)", None)]
#[case::wrong_argument("E(y)", Some("whose bound holds `Raise(*)`"))]
#[case::bad_domain(
    "E(\"wrong\")",
    Some("an argument of the clause family `E`: expected Int, found String")
)]
#[case::unapplied("E", Some("`E` takes 1 family argument"))]
fn a_catch_bound_checks_the_callbacks_argument(#[case] effect: &str, #[case] error: Option<&str>) {
    let source = format!(
        indoc! {r#"
        def recover(E: Int => Effect, f: ((k: Int) => Int causes E(k)), x: Int, y: Int) => Int requires {effect} <: CatchableBy(Int):
            try:
                f(x)
            except Int:
                y
        def toss(x: Int) => Int:
            raise x
        recover(toss, 0, 7)
    "#},
        effect = effect
    );
    match error {
        Some(message) => super::helpers::check_compile_error(&source, message),
        None => check_scalar(&source, Value::int(7)),
    }
}

#[test]
fn a_forwarded_catch_bound_keeps_the_argument_of_each_call() {
    let definition = indoc! {"
        def recover(f: (Int => Int causes _), x: Int) => Int:
            try:
                f(x)
            except Int:
                7
        pub def twice(f: (Int => Int causes _), n: Int):
            recover(f, n)
            recover(f, 0)
    "};
    let interface = interface_of(definition);
    let contract = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub twice: "))
        .unwrap();
    for key in ["n", "0"] {
        assert!(
            contract.contains(&format!("E({key}) <: CatchableBy(Int)")),
            "{interface}"
        );
    }
    // A bound for the constant call alone cannot justify the call at n.
    let missing = contract.replace("E(n) <: CatchableBy(Int)", "E(0) <: CatchableBy(Int)");
    super::helpers::check_compile_error(
        &format!(
            indoc! {"
                {}
                wrong: {} = twice
                0
            "},
            definition, missing
        ),
        "whose bound holds `Raise(*)`",
    );
    check_scalar(
        &format!(
            indoc! {"
                {}
                written: {} = twice
                def toss(n: Int) => Int:
                    raise n
                written(toss, 3)
            "},
            definition, contract
        ),
        Value::int(7),
    );
}

#[rstest]
#[case::covered("Int", false)]
#[case::disjoint("String", false)]
#[case::partial("{Int where _ > 0}", true)]
#[case::first_handler_covers("Int, {Int where _ > 0}", false)]
#[case::first_handler_partly_covers("{Int where _ > 0}, Int", true)]
fn a_written_catchable_bound_checks_the_call(#[case] handler: &str, #[case] partial: bool) {
    let source = format!(
        indoc! {"
            def forward(E <: Effect, g: (Int => Int causes E), x: Int) => Int requires E <: CatchableBy({handler}) causes E:
                g(x)
            def toss(x: Int) => Int causes Raise(Int):
                raise x
            try:
                forward(toss, 4)
            except Int as n:
                n
        "},
        handler = handler,
    );
    if partial {
        super::helpers::check_compile_error(&source, "this call fails its `CatchableBy` bound");
    } else {
        check_scalar(&source, Value::int(4));
    }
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
    "pub s: forall (E <: Effect, E1 <: Effect) ((Int => Int causes E), \
     (Int => Int causes E1), Int) => Int requires E1 <: E causes E"
)]
fn a_hole_reaching_a_bounded_clause_takes_its_bound(#[case] code: &str, #[case] line: &str) {
    let interface = interface_of(&format!("{PRELUDE}\n{code}"));
    assert!(interface.lines().any(|l| l == line), "{interface}");
}

#[test]
fn a_callback_in_a_parameter_bound_round_trips() {
    let definition = indoc! {"
        out: Feed(_)
        pub def apply(E <: Effect, F <: (Int => Int causes E), f: F, x: Int) => Int causes only E:
            f(x)
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub apply: "))
        .unwrap();
    assert_eq!(
        ty,
        "forall (E <: Effect, F <: (Int => Int causes E)) (F, Int) => Int causes E"
    );
    let callbacks = indoc! {"
        def pure(x: Int) => Int:
            x
        def append(x: Int) => Int:
            out << x
            x
        out << 0
    "};
    for (binding, call) in [
        (String::new(), "apply"),
        (format!("written: {ty} = apply\n"), "written"),
    ] {
        let prefix = format!("{definition}{callbacks}{binding}");
        check_scalar(&format!("{prefix}{call}(pure, 7)\n"), Value::int(7));
        check_scalar(
            &format!("{prefix}n = {call}(append, 7)\nn + sum(out)\n"),
            Value::int(14),
        );
        let denied = indoc::formatdoc! {"
            def denied(n: Int) causes nothing:
                {call}(append, n)
            denied(7)
        "};
        let errors = super::modules::compile_errors(&program(&format!("{prefix}{denied}"), &[]));
        assert!(errors.contains("Append(out)"), "{errors}");
    }
}

#[rstest]
#[case::nothing("nothing", false)]
#[case::append("only Append(out)", true)]
fn a_fixed_callback_bound_checks_the_same_calls_after_round_trip(
    #[case] bound: &str,
    #[case] allows_append: bool,
) {
    let definition = indoc::formatdoc! {"
        out: Feed(_)
        pub def apply(f: (Int => Int causes _), x: Int) => Int causes {bound}:
            f(x)
    "};
    let interface = interface_of(&definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub apply: "))
        .unwrap();
    let callbacks = indoc! {"
        def pure(x: Int) => Int:
            x
        def append(x: Int) => Int:
            out << x
            x
        def fail(x: Int) => Int:
            raise x
    "};
    for (binding, call) in [
        (String::new(), "apply"),
        (format!("written: {ty} = apply\n"), "written"),
    ] {
        let seed = indoc! {"
            out << 0
        "};
        let prefix = format!("{definition}{callbacks}{binding}{seed}");
        check_scalar(&format!("{prefix}{call}(pure, 7)\n"), Value::int(7));
        if allows_append {
            let application = indoc::formatdoc! {"
                n = {call}(append, 7)
                n + sum(out)
            "};
            check_scalar(&format!("{prefix}{application}"), Value::int(14));
        } else {
            let errors = super::modules::compile_errors(&program(
                &format!("{prefix}{call}(append, 7)\n"),
                &[],
            ));
            assert!(errors.contains("Append(out)"), "{errors}");
            assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
        }
        let errors =
            super::modules::compile_errors(&program(&format!("{prefix}{call}(fail, 7)\n"), &[]));
        assert!(
            errors.contains("Raise(Int)") && errors.contains("does not state"),
            "{errors}"
        );
        assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    }
}

#[test]
fn an_effect_parameter_bound_checks_the_same_calls_after_round_trip() {
    let definition = indoc! {"
        out: Feed(_)
        stock: Cell(Int) := 0
        pub def apply(E <: Effect except RunTransaction, f: (Int => Int causes E), x: Int) => Int causes only E:
            f(x)
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub apply: "))
        .unwrap();
    let callbacks = indoc! {"
        def append(x: Int) => Int:
            out << x
            x
        def commit(x: Int) => Int:
            with begin():
                stock := x
            x
    "};
    for (binding, call) in [
        (String::new(), "apply"),
        (format!("written: {ty} = apply\n"), "written"),
    ] {
        let positive = indoc::formatdoc! {"
            n = {call}(append, 7)
            n + sum(out)
        "};
        check_scalar(
            &format!("{definition}{callbacks}{binding}{positive}"),
            Value::int(14),
        );
        let errors = super::modules::compile_errors(&program(
            &format!("{definition}{callbacks}{binding}{call}(commit, 7)\n"),
            &[],
        ));
        assert!(
            errors.contains("RunTransaction") && errors.contains("bound"),
            "{errors}"
        );
        assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    }
}

#[test]
fn a_callback_checked_against_another_callbacks_effects_cannot_widen_them() {
    let definition = indoc! {"
        out: Feed(_)
        pub def apply(E <: Effect, g: (Int => Int causes E), f: (Int => Int causes _), x: Int) => Int causes only E:
            g(f(x))
    "};
    let interface = interface_of(definition);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub apply: "))
        .unwrap();
    let callbacks = indoc! {"
        def pure(x: Int) => Int:
            x
        def append(x: Int) => Int:
            out << x
            x
        out << 0
    "};
    let inline = "forall (E <: Effect, F <: E) ((Int => Int causes E), (Int => Int causes F), Int) => Int causes E";
    let reversed = "forall (F <: Effect, E <: Effect) ((Int => Int causes E), (Int => Int causes F), Int) => Int requires F <: E causes E";
    for (binding, call) in [
        (String::new(), "apply"),
        (format!("written: {ty} = apply\n"), "written"),
        (format!("inline: {inline} = apply\n"), "inline"),
        (format!("reversed: {reversed} = apply\n"), "reversed"),
    ] {
        let prefix = format!("{definition}{callbacks}{binding}");
        let allowed = indoc::formatdoc! {"
            first = {call}(append, append, 7)
            second = {call}(pure, pure, 3)
            third = {call}(append, pure, 2)
            first + second + third + sum(out)
        "};
        check_scalar(&format!("{prefix}{allowed}"), Value::int(28));
        let errors = super::modules::compile_errors(&program(
            &format!("{prefix}{call}(pure, append, 7)\n"),
            &[],
        ));
        assert!(errors.contains("Append(out)"), "{errors}");
        assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
    }
}

#[test]
fn a_polymorphic_annotation_cannot_determine_its_effect_from_the_initializer() {
    let source = indoc! {"
        out: Feed(_)
        def append(x: Int) => Int:
            out << x
            x
        written: forall (E <: Effect) Int => Int causes E = \\x -> append(x)
        out << 0
        sum(out)
    "};
    let errors = super::modules::compile_errors(&program(source, &[]));
    assert!(
        errors.contains("Append(out)") && errors.contains("the function type it must have"),
        "{errors}"
    );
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
    let consumer: Box<dyn cambra::interpreter::Consumer> = Box::new(|| {});
    let Err(errors) = cambra::ccl::context::compile_program(
        &mut GlobalContext::default(),
        &cambra::ccl::load::LoadedProgram::test(code),
        consumer,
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

/// An expression statement before its block's last statement, or anywhere in a loop body, is
/// evaluated only for what it causes, so one that causes nothing is refused (`docs/chl-spec.md`,
/// "4.9 Expression statement"), in every module of the program.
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
fn an_expression_statement_that_causes_nothing_is_refused(#[case] root: &str, #[case] lib: &str) {
    let modules: &[(&str, &str)] = if lib.is_empty() { &[] } else { &[("lib", lib)] };
    let errors = super::modules::compile_errors(&program(root, modules));
    assert!(
        errors.contains("this statement causes nothing and its value is discarded"),
        "{errors}"
    );
}

/// The root's last statement is the program's value, so `cambra check` keeps it, as running the
/// program does.
#[test]
fn a_roots_last_statement_is_its_value() {
    interface_of(indoc! {"
        x = 1
        x + 1
    "});
}

/// A statement calling a function parameter does what the function each use passes does,
/// which the definition does not know, so the definition does not refuse it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_statement_calling_a_parameter_is_kept() {
    super::helpers::check_program_scalar(
        &program(
            indoc! {"
                def each(f, x):
                    f(x)
                    x
                each(\\y -> y + 1, 2)
            "},
            &[],
        ),
        Value::int(2),
    );
}

/// A statement calling a parameter whose type writes `causes _` does what each use passes.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_statement_calling_an_open_clause_parameter_is_kept() {
    super::helpers::check_program_scalar(
        &program(
            indoc! {"
                def each(f: (Int => Int causes _), x: Int):
                    f(x)
                    x
                each(\\y -> y + 1, 2)
            "},
            &[],
        ),
        Value::int(2),
    );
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
    type Parcel = Int

    trait Take(T):
        Writes <: Effect
        def take(t: T, n: Int) => Int causes RunTransaction, Writes

    instance Take(Parcel):
        def take(t, n):
            mark(n)

    def generic(T, a: T, n: Int) requires t: Take(T) causes only RunTransaction, t::Writes:
        t::take(a, n)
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
        pub type Parcel = Int
        pub trait Take(T):
            Writes <: Effect except RunTransaction
            def take(t: T, n: Int) => Int causes RunTransaction, Writes
        instance Take(Parcel):
            def take(t, n):
                mark(n)
        pub def generic(T, a: T, n: Int) requires t: Take(T):
            t::take(a, n)
    "});
    assert_eq!(
        interface,
        indoc! {"
            module main
            pub type Parcel = Int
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

/// An unnamed requirement's associated effect type is named through a binder printing picks, so
/// two requirements of one trait keep their members apart (`docs/chl-spec.md`, "Effects in
/// traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_checked_module_names_each_unnamed_requirement() {
    let interface = interface_of(indoc! {"
        pub type Parcel = Int
        pub trait Act(T):
            Does <: Effect
            def act(t: T) => Int causes Does
        instance Act(Parcel):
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
            summon(Take(Parcel))::take(Parcel::new(1), n)
    "},
    "this has `AffectWorld`, which the definition's clause"
)]
#[case::a_call_through_a_requirement(
    indoc! {"
        def through(n: Int) causes only RunTransaction:
            generic(Parcel::new(1), n)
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
            inferred(Parcel::new(1), n)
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

#[rstest]
#[case::direct("d: Dispatch", "Parcel", None, true)]
#[case::deferred("d", "Parcel", None, true)]
#[case::pure("d", "Pure", None, false)]
#[case::caught("d", "Parcel", Some("Int"), false)]
#[case::other_exception("d", "Parcel", Some("String"), true)]
fn a_method_checks_the_effect_of_its_selected_requirement(
    #[case] receiver: &str,
    #[case] argument: &str,
    #[case] catches: Option<&str>,
    #[case] raises: bool,
    #[values(" => Int", "")] result: &str,
) {
    let call = "summon(Take(_))::take(a)";
    let body = match catches {
        Some(ty) => format!("try:\n        {call}\n    except {ty}:\n        0"),
        None => call.to_string(),
    };
    let definitions = indoc::formatdoc! {"
        type Pure = Int
        type Parcel = Int
        type Dispatch = Int
        trait Take(T):
            Does <: Effect except RunTransaction
            def take(t: T) => Int causes Does
        instance Take(Pure):
            def take(t):
                0
        instance Take(Parcel):
            def take(t):
                raise 1
        def Dispatch::go(self, a){result}:
            {body}
        def known(d: Dispatch) => Int:
            0
    "};
    let program = format!(
        "{definitions}pub def via({receiver}) => Int causes nothing:\n    y = d.go({argument}::new(1))\n    known(d) + y\n"
    );
    if raises {
        let errors = errors_of(&program);
        assert!(
            errors.contains("this has `Raise(") && errors.contains("which the definition's clause"),
            "{errors}"
        );
    } else {
        interface_of(&program);
    }
}

#[test]
fn a_handler_cannot_catch_an_exception_excluded_by_the_trait() {
    let errors = errors_of(indoc! {"
        trait Probe(T):
            Does <: Effect except Raise(Int)
            def read(t: T) => Int causes Does
        type Token = Int
        instance Probe(Token):
            def read(t):
                0
        pub def recover(a):
            try:
                summon(Probe(_))::read(a)
            except Int:
                0
    "});
    assert!(
        errors.contains("this `except Int` catches nothing"),
        "{errors}"
    );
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

#[test]
fn repeated_calls_share_the_associated_effect_of_their_requirement() {
    let definitions = indoc! {"
        pub type Pure = Int
        pub trait Take(T):
            Writes <: Effect
            def take(t: T, s: Mut(Int), n: Int) => Int causes Writes
        instance Take(Pure):
            def take(t, s, n):
                n
        pub def twice(a, s: Mut(Int), n: Int):
            first = summon(Take(_))::take(a, &s, n)
            summon(Take(_))::take(a, &s, first)
    "};
    let interface = interface_of(definitions);
    let (param, signature) = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub twice: forall ("))
        .and_then(|signature| signature.split_once(") "))
        .unwrap_or_else(|| panic!("{interface}"));
    assert_eq!(
        signature,
        format!("({param}, Mut(Int), Int) => Int requires r: Take({param}) causes r::Writes")
    );
    let calls = indoc! {"
        state: Mut(Int) := 1
        twice(Pure::new(0), &state, 1)
    "};
    check_scalar(&format!("{definitions}{calls}"), Value::int(1));
}

/// A requirement inference adds to a definition states a member for each associated effect type
/// of its trait, as a written one does, so the interface shows that a call does what the instance
/// it selects does (`docs/chl-spec.md`, "Effects in traits").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_inferred_requirement_states_its_associated_effect_types() {
    let interface = interface_of(INFERRED_LIB);
    let contract = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub inferred: "))
        .expect("an exported contract for inferred");
    assert!(
        contract.contains("requires r: Take(") && contract.ends_with("causes r::Writes"),
        "{contract}"
    );
}

/// Each use of a definition with an inferred requirement does what the instance it selects
/// does, and no other instance's effects: a use selecting the instance that does nothing stays
/// under `causes only WriteCell(stock)`, and one selecting the committing instance does not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::the_pure_instance("lib::Pure::new(1)", None)]
#[case::the_committing_instance(
    "Parcel::new(1)",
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
            type Parcel = Int
            instance lib::Take(Parcel):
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

/// A program calling an instance whose function causes an associated effect, directly and through a
/// requirement, compiles and runs.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::directly("summon(Take(Parcel))::take(Parcel::new(1), 3)")]
#[case::through_a_requirement("generic(Parcel::new(1), 3)")]
fn a_trait_with_an_associated_effect_runs(#[case] call: &str) {
    super::helpers::check_program_scalar(
        &program(&format!("{TAKE}\n{call}\n"), &[]),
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
        type Parcel = Int
        trait Take(T):
            def take(t: T, n: Int) => Int causes WriteCell(*)
        instance Take(Parcel):
            def take(t, n):
                commit(n)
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
        type Parcel = Int
        trait Take(T):
            def take(t: T, n: Int) => Int
        instance Take(Parcel):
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
fn footprint_written_callback_captures_wrong_key(#[case] code: &str, #[case] needle: &str) {
    super::helpers::check_compile_error(code, needle);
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
        stock[int_to_uint(1)] := stock[int_to_uint(0)]!
    await_final(stock)
"#}, &["ReadCell(stock[*])"], &["ReadCell(stock)"])]
#[case::entry_field(indoc! {r#"
    stock: Cell(Array(2, {a: Int, b: Int})) := [(a=1, b=2), (a=3, b=4)]
    out: Feed(Int)
    with begin():
        out << stock[int_to_uint(0)]!.b
    out
"#}, &["ReadCell(stock[*].b)"], &["ReadCell(stock[*])", "ReadCell(stock)"])]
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
        type Parcel = Int
        trait Take(T):
            def take(t: T, n: Int) => Int requires ReadCell(*) causes WriteCell(*), RunTransaction
        instance Take(Parcel):
            def take(t, n):
                n
        pub def run_take(n: Int) => Int:
            summon(Take(Parcel))::take(Parcel::new(1), n)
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
    let lib = indoc! {"
        param p: Module{f: Int => Int requires ReadCell(Module::*) causes WriteCell(Module::*), RunTransaction}
        pub def use_it(x: Int) => Int:
            p::f(x)
    "};
    let interface = interface_of(lib);
    let ty = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub use_it: "))
        .unwrap();
    assert_eq!(
        ty,
        "Int => Int requires ReadCell(p::*) causes RunTransaction, WriteCell(p::*)"
    );
    let annotated = format!("{lib}pub alias: {ty} = use_it\n");
    let interface = interface_of(&annotated);
    assert_eq!(
        interface
            .lines()
            .find_map(|line| line.strip_prefix("pub alias: ")),
        Some(ty),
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
    "pub apply: forall (T3: Int => Type, R: Int => Context, E: Int => Effect) \
     (x: Int, f: ((x1: Int) => T3(x1) requires R(x1) causes E(x1))) => T3(x) requires R(x) causes E(x)"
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
        type Parcel = Int
        instance Act(Parcel):
            def act(t):
                3
        pub def go(x: Int) => Int:
            summon(Act(Parcel))::act(Parcel::new(x))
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
    "pub go: (_ |=> Int, _ |=> Int) => Int causes Append(*)"
)]
#[case::a_block_discharging_from_context(
    indoc! {"
        pub def apply(f: (Int => Int requires Context causes Effect except RunTransaction), x: Int) => Int:
            with begin():
                f(x)
            x
    "},
    "pub apply: ((Int => Int requires Context causes Effect except RunTransaction), Int) => Int \
     requires Context except Transaction(*) causes Effect"
)]
#[case::a_top_level_requiring_context_but_a_transaction(
    "g: Int => Int requires Context except Transaction(*) = \\x -> x\ny = g(1)\n",
    "run, since its top level requires `Context except Transaction(*)`"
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
    "pub go: (_ |=> Int, _ |=> Int) => Int causes Effect except (Write(*), Raise(*))"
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
        type Parcel = Int
        instance Act(Parcel):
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

/// A top holding what makes iterations interact orders a loop running it, so a loop over a
/// concatenation is refused (`docs/chl-spec.md`, "Ordered loops").
#[rstest]
#[case::effect("Effect", "the loop's body causes `Effect`")]
#[case::every_write("Write(*)", "the loop may write a variable bound outside it")]
#[case::every_raise("Raise(*)", "the loop's body causes `Raise(*)`")]
fn a_top_orders_a_loop(#[case] top: &str, #[case] reason: &str) {
    let errors = errors_of(&format!(
        "def loop_over(f: (Int => Int causes {top}), xs):\n    for x in xs:\n        f(x)\n    \
         0\npub def go(a, b) => Int:\n    loop_over(\\y -> y, a ++ b)\n"
    ));
    assert!(
        errors.contains(&format!(
            "this call runs a loop in its source's position order, since {reason}, but the source \
             this call gives it has the positions of a concatenation, which puts neither part first"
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
