//! Programs of several modules: an imported module's public members reached
//! through its import name, and labels that belong to a module
//! (`docs/chl-spec.md`, "9. Modules").

use std::collections::BTreeSet;
use std::panic::{self, AssertUnwindSafe};
use std::time::Duration;

use cambra::ccl::context::GlobalContext;
use cambra::ccl::load::{InMemory, LoadedProgram, RootFile};
use cambra::ccl::lower::modules::lower_program;
use cambra::ccl::{Home, TypedExprNode};
use cambra::interpreter::Value;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::*;
use super::panic_message::panic_message;

/// The program rooted at `root`, with `modules` as its other modules' files, by
/// module path.
pub(crate) fn program(root: &str, modules: &[(&str, &str)]) -> LoadedProgram {
    let mut files = modules
        .iter()
        .fold(InMemory::default(), |files, (path, text)| {
            files.with(path, *text)
        });
    let root = RootFile {
        path: "main.cambra".to_owned(),
        module: None,
        text: root.to_owned(),
    };
    LoadedProgram::load(root, &mut files)
}

/// The rendered errors of a program that does not compile.
pub(crate) fn compile_errors(program: &LoadedProgram) -> String {
    let result = panic::catch_unwind(AssertUnwindSafe(|| run_program(program)));
    let Err(payload) = result else {
        panic!("expected the program not to compile");
    };
    panic_message(&*payload)
}

/// The number of reports `errors`, as [`compile_errors`] renders them, holds: each report's
/// first line starts with `Error:`, which a message may also contain.
pub(crate) fn report_count(errors: &str) -> usize {
    errors
        .lines()
        .filter(|line| line.starts_with("Error:"))
        .count()
}

pub(crate) fn assert_refused(program: &LoadedProgram, needle: &str) {
    let errors = compile_errors(program);
    assert!(errors.contains(needle), "expected {needle:?} in:\n{errors}");
}

const CATALOG: &str = indoc! {"
    pub limit = 10
    pub def double(x):
        x * 2
    pub def id(x):
        x
    hidden = 3
    pub def item(p):
        (price=p, cost=1)
    pub def cost_of(r):
        r.cost
"};

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_qualified_reference_reaches_a_public_member() {
    check_program_scalar(
        &program(
            indoc! {"
                import catalog
                catalog::double(catalog::limit) + 1
            "},
            &[("catalog", CATALOG)],
        ),
        Value::int(21),
    );
}

/// A generic member keeps its polymorphism through a qualified reference
/// (`docs/chl-spec.md`, "9.6 Qualified references").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_qualified_generic_member_keeps_its_polymorphism() {
    check_program_scalar(
        &program(
            indoc! {"
                import catalog
                catalog::id(3) if catalog::id(True) else 0
            "},
            &[("catalog", CATALOG)],
        ),
        Value::int(3),
    );
}

/// `import a::b as c` binds `c`, and a module reaches the modules it imports.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_import_binds_its_alias_and_a_module_imports_another() {
    check_program_scalar(
        &program(
            indoc! {"
                import shop::pricing as p
                import base
                p::plus(base::n)
            "},
            &[
                ("base", "pub n = 5\n"),
                (
                    "shop::pricing",
                    indoc! {"
                        import base
                        pub def plus(x):
                            x + base::n
                    "},
                ),
            ],
        ),
        Value::int(10),
    );
}

/// `use` binds a member unqualified, under its own name or an alias, and a
/// generic member keeps its polymorphism (`docs/chl-spec.md`, "9.2 Imports").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_use_item_binds_a_member_unqualified() {
    check_program_scalar(
        &program(
            indoc! {"
                import catalog use id, double as twice
                twice(id(3)) if id(True) else 0
            "},
            &[("catalog", CATALOG)],
        ),
        Value::int(6),
    );
}

/// A `use` name is in scope throughout its module, above its `import` too.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_use_name_is_in_scope_above_its_import() {
    check_program_scalar(
        &program(
            indoc! {"
                four = double(2)
                import catalog use double
                four
            "},
            &[("catalog", CATALOG)],
        ),
        Value::int(4),
    );
}

/// A local binder shadows a `use` name, a parameter and a binding in a `def`
/// alike (`docs/chl-spec.md`, "9.6 Qualified references").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_local_shadows_a_use_name() {
    check_program_scalar(
        &program(
            indoc! {"
                import catalog use double, limit
                def by_parameter(double):
                    double + 1
                def by_binding(x):
                    limit = x + 100
                    limit
                by_parameter(1) + by_binding(1) + double(limit)
            "},
            &[("catalog", CATALOG)],
        ),
        Value::int(2 + 101 + 20),
    );
}

/// An imported module's own `use` names resolve within it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_imported_module_uses_a_member_of_another() {
    check_program_scalar(
        &program(
            indoc! {"
                import pricing use plus
                plus(1)
            "},
            &[
                ("base", "pub n = 5\n"),
                (
                    "pricing",
                    indoc! {"
                        import base use n
                        pub def plus(x):
                            x + n
                    "},
                ),
            ],
        ),
        Value::int(6),
    );
}

#[rstest]
#[case::private_member(
    "import catalog use hidden\n",
    "`hidden` is private to module `catalog`"
)]
#[case::missing_member(
    "import catalog use missing\n",
    "module `catalog` has no member `missing`"
)]
#[case::missing_type_member(
    "import catalog use Item\n",
    "module `catalog` has no type member `Item`"
)]
#[case::bound_by_a_member(
    indoc! {"
        import catalog use limit
        limit = 1
    "},
    "`limit` is a `use` name, so no member of its module takes it"
)]
#[case::bound_by_a_def(
    indoc! {"
        import catalog use double
        def double(x):
            x
    "},
    "`double` is a `use` name, so no member of its module takes it"
)]
#[case::an_import_name(
    indoc! {"
        import other
        import catalog use limit as other
    "},
    "`other` is an import name, so no binder in its module takes it"
)]
#[case::bound_twice(
    "import catalog use limit, double as limit\n",
    "`limit` is already a `use` name"
)]
#[case::bound_by_two_imports(
    indoc! {"
        import catalog use limit
        import other use x as limit
    "},
    "`limit` is already a `use` name"
)]
#[case::a_builtin("import catalog use double as sum\n", "`sum` is a builtin")]
#[timeout(Duration::from_secs(10))]
fn a_misused_use_item_is_refused(#[case] root: &str, #[case] needle: &str) {
    assert_refused(
        &program(
            &format!("{root}1\n"),
            &[("catalog", CATALOG), ("other", "pub x = 1\n")],
        ),
        needle,
    );
}

/// A `use` name spelled like a registered source is refused: the source resolves by its
/// spelling before scope is consulted, so the name would never reach its member.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_use_name_spelled_like_a_source_is_refused() {
    use cambra::ccl::{BaseType, Type};
    use cambra::interpreter::{Extent, TestDataSource};
    let mut ctx = GlobalContext::default();
    ctx.register_source(TestDataSource::new(
        "orders",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    ));
    let program = program(
        indoc::indoc! {r#"
            import catalog use double as orders
            1
            "#},
        &[("catalog", CATALOG)],
    );
    let result = panic::catch_unwind(AssertUnwindSafe(|| {
        run_program_with_ctx(&mut ctx, &program)
    }));
    let Err(payload) = result else {
        panic!("expected the program not to compile");
    };
    let errors = panic_message(&*payload);
    assert!(
        errors.contains("`orders` is a registered source"),
        "{errors}"
    );
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_private_member_is_refused_with_its_declaration() {
    let errors = compile_errors(&program(
        indoc! {"
            import catalog
            catalog::hidden
        "},
        &[("catalog", CATALOG)],
    ));
    assert!(
        errors.contains("`hidden` is private to module `catalog`"),
        "{errors}"
    );
    assert!(errors.contains("declared here without `pub`"), "{errors}");
    assert!(errors.contains("catalog.cambra"), "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_missing_member_is_refused() {
    assert_refused(
        &program(
            indoc! {"
                import catalog
                catalog::missing
            "},
            &[("catalog", CATALOG)],
        ),
        "module `catalog` has no member `missing`",
    );
}

/// A module's type aliases, as `shapes` declares them: `Small` names a
/// refinement over the private `cap`, `Pair` a record, and `Hidden` is private.
const SHAPES: &str = indoc! {"
    cap = 10
    pub Small = {Int where _ < cap}
    pub Pair = {left: Int, right: Int}
    Hidden = Int
    pub def first(p: Pair) => Int:
        p.left
"};

/// An imported alias names the type its module declares, by qualified name and
/// through `use`, under its own name or an alias (`docs/chl-spec.md`, "9.2
/// Imports").
#[rstest]
#[case::qualified(indoc! {"
    import shapes
    x: shapes::Small = 5
    x
"})]
#[case::used(indoc! {"
    import shapes use Small
    x: Small = 5
    x
"})]
#[case::used_under_an_alias(indoc! {"
    import shapes use Small as Tiny
    x: Tiny = 5
    x
"})]
#[timeout(Duration::from_secs(10))]
fn an_imported_alias_names_its_modules_type(#[case] root: &str) {
    check_program_scalar(&program(root, &[("shapes", SHAPES)]), Value::int(5));
}

/// An imported alias's predicate reads the bindings its declaration sees, so
/// the importer's own `cap` does not capture it, and a value it rejects is
/// rejected wherever the alias is used.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_imported_alias_is_closed_over_its_module() {
    let importer = |value: i64| {
        formatdoc! {"
            import shapes
            cap = 100
            x: shapes::Small = {value}
            x + cap
        "}
    };
    check_program_scalar(
        &program(&importer(5), &[("shapes", SHAPES)]),
        Value::int(105),
    );
    let errors = compile_errors(&program(&importer(50), &[("shapes", SHAPES)]));
    assert!(
        errors.contains("annotated as {Int where _ < shapes::cap}"),
        "{errors}"
    );
}

/// An imported alias whose refinement reads no value is a term of the
/// importer's own, beside the one its module's own uses hold.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_imported_alias_used_by_its_module_is_a_term_of_its_own() {
    check_program_scalar(
        &program(
            indoc! {"
                import positive
                x: positive::Pos = 3
                x
            "},
            &[(
                "positive",
                indoc! {"
                    pub Pos = {Int where _ > 0}
                    pub def keep(c: Pos) => Pos:
                        c
                "},
            )],
        ),
        Value::int(3),
    );
}

/// An imported record alias is the record type its module writes, labels and
/// all, so the importer builds it with that module's labels.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_imported_record_alias_carries_its_modules_labels() {
    check_program_scalar(
        &program(
            indoc! {"
                import shapes use Pair
                p: Pair = (shapes::left=1, shapes::right=2)
                shapes::first(p) + p.shapes::right
            "},
            &[("shapes", SHAPES)],
        ),
        Value::int(3),
    );
}

/// An alias may be built from another module's alias, and carries its type.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_alias_is_built_from_another_modules_alias() {
    check_program_scalar(
        &program(
            indoc! {"
                import sizes use Medium
                x: Medium = 5
                x
            "},
            &[
                ("shapes", SHAPES),
                (
                    "sizes",
                    indoc! {"
                        import shapes
                        pub Medium = shapes::Small
                    "},
                ),
            ],
        ),
        Value::int(5),
    );
}

#[rstest]
#[case::private(
    indoc! {"
        import shapes
        x: shapes::Hidden = 1
        x
    "},
    "`Hidden` is private to module `shapes`"
)]
#[case::private_through_use(
    indoc! {"
        import shapes use Hidden
        1
    "},
    "`Hidden` is private to module `shapes`"
)]
#[case::bound_by_an_alias(
    indoc! {"
        import shapes use Small
        Small = Int
        1
    "},
    "`Small` is a `use` name, so no member of its module takes it"
)]
#[case::bound_by_a_nominal_type(
    indoc! {"
        import shapes use Small
        type Small:
            a
            b
        1
    "},
    "`Small` is a `use` name, so no member of its module takes it"
)]
#[case::a_builtin_type(indoc! {"
    import shapes use Small as Int
    1
"}, "`Int` is a built-in type")]
#[timeout(Duration::from_secs(10))]
fn a_misused_type_member_is_refused(#[case] root: &str, #[case] needle: &str) {
    assert_refused(&program(root, &[("shapes", SHAPES)]), needle);
}

/// A label written in a module is that module's: the library's `price` is
/// `catalog::price` to the root, and the root's own `price` is another label.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_label_belongs_to_the_module_that_writes_it() {
    let root = |body: &str| {
        formatdoc! {"
            import catalog
            {body}
        "}
    };
    check_program_scalar(
        &program(
            &root("catalog::item(5).catalog::price"),
            &[("catalog", CATALOG)],
        ),
        Value::int(5),
    );
    check_program_scalar(
        &program(
            &root("catalog::cost_of((catalog::cost=3))"),
            &[("catalog", CATALOG)],
        ),
        Value::int(3),
    );
    assert_refused(
        &program(&root("catalog::item(5).price"), &[("catalog", CATALOG)]),
        "No field .price: {catalog::cost: {Int where _ == 1}, catalog::price: {Int where _ == 5}}",
    );
    assert_refused(
        &program(&root("catalog::cost_of((cost=3))"), &[("catalog", CATALOG)]),
        "No field .catalog::cost: {cost: {Int where _ == 3}}",
    );
}

/// `this::` spells the current module's own label.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn this_qualifies_the_current_modules_label() {
    check_program_scalar(&program("(this::a=1).a\n", &[]), Value::int(1));
}

/// `Option` is one type in every module, so a library's lookup result matches the
/// root's `Option::some`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn option_is_one_type_in_every_module() {
    check_program_scalar(
        &program(
            indoc! {"
                import prices
                match prices::find(1):
                    case Option::some(v):
                        v
                    case Option::none:
                        0
            "},
            &[(
                "prices",
                indoc! {"
                    table = map([(1, 10), (2, 20)])
                    pub def find(k):
                        table[k]
                "},
            )],
        ),
        Value::int(10),
    );
}

/// A module whose parameters an import passes: `scale` has no default.
const SCALED: &str = indoc! {"
    param scale: Int
    param offset: Int = 0
    pub def by(x):
        x * scale + offset
"};

/// An import passes its arguments to the module's parameters, and a parameter
/// without one takes its default (`docs/chl-spec.md`, "9.2 Imports").
#[rstest]
#[case::an_argument(indoc! {"
    import scaled(scale=3)
    scaled::by(2)
"}, 6)]
#[case::overriding_a_default(indoc! {"
    import scaled(scale=3, offset=1)
    scaled::by(2)
"}, 7)]
#[case::a_negative_literal(indoc! {"
    import scaled(scale=-3)
    scaled::by(2)
"}, -6)]
#[case::a_boolean(indoc! {"
    import flag(on=True)
    flag::n
"}, 1)]
#[case::through_use(indoc! {"
    import scaled(scale=3) use by
    by(2)
"}, 6)]
#[case::two_sets_of_arguments(indoc! {"
    import scaled(scale=2)
    import nine
    scaled::by(1) + nine::v
"}, 11)]
#[timeout(Duration::from_secs(10))]
fn an_imports_arguments_reach_its_modules_parameters(#[case] root: &str, #[case] expected: i64) {
    check_program_scalar(
        &program(
            root,
            &[
                ("scaled", SCALED),
                (
                    "flag",
                    indoc! {"
                        param on: Bool
                        pub n = 1 if on else 0
                    "},
                ),
                (
                    "nine",
                    indoc! {"
                        import scaled(scale=3)
                        pub v = scaled::by(3)
                    "},
                ),
            ],
        ),
        Value::int(expected),
    );
}

/// The shared imports `program` lowers, by their homes: each `let` its chains bind
/// stands on the spine above the root's.
pub(crate) fn shared_imports(program: &LoadedProgram) -> BTreeSet<String> {
    shared_import_order(program).into_iter().collect()
}

/// The shared imports `program` lowers, by their homes, in the order their chains
/// stand on the spine, outermost first.
pub(crate) fn shared_import_order(program: &LoadedProgram) -> Vec<String> {
    let mut ctx = GlobalContext::default();
    let lowered = lower_program(program, ctx.lowering_ctx());
    assert!(lowered.errors.is_empty(), "{:?}", lowered.errors);
    let tree = lowered.value.expect("the program lowers");
    let mut homes: Vec<String> = Vec::new();
    let mut at = &tree;
    loop {
        match &at.node {
            TypedExprNode::Let { binding, body, .. } => {
                if let Some(Home::Import(shared)) = binding.name.home() {
                    let home = shared.to_string();
                    if homes.last() != Some(&home) {
                        homes.push(home);
                    }
                }
                at = body;
            }
            TypedExprNode::MutDecl { body, .. } | TypedExprNode::ExprStmt { body, .. } => {
                at = body;
            }
            _ => return homes,
        }
    }
}

/// Imports of one module with equal arguments reach one shared import, whichever
/// order they write them in, and imports with different arguments reach two
/// (`docs/chl-spec.md`, "9.2 Imports").
#[rstest]
#[case::equal_arguments("import scaled(scale=3)", "import scaled(scale=3)", &["scaled(scale=3)"])]
#[case::in_another_order(
    "import scaled(offset=1, scale=3)",
    "import scaled(scale=3, offset=1)",
    &["scaled(offset=1, scale=3)"]
)]
#[case::different_arguments(
    "import scaled(scale=2)",
    "import scaled(scale=3)",
    &["scaled(scale=2)", "scaled(scale=3)"]
)]
#[timeout(Duration::from_secs(10))]
fn an_import_reaches_one_shared_import_per_set_of_arguments(
    #[case] root: &str,
    #[case] other: &str,
    #[case] expected: &[&str],
) {
    assert_shared_imports(root, other, expected);
}

/// An omitted argument is its parameter's default, so an import that omits it
/// and one that passes the default reach one shared import (`docs/chl-spec.md`,
/// "9.2 Imports", **[Planned]**). Until link-time constants exist, arguments
/// are compared as written, and the two reach two shared imports (`docs/modules.md`,
/// "Imports"). This pins that gap.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_omitted_argument_and_its_default_reach_two_shared_imports() {
    assert_shared_imports(
        "import scaled(scale=3)",
        "import scaled(scale=3, offset=0)",
        &["scaled(scale=3)", "scaled(offset=0, scale=3)"],
    );
}

/// Assert that a program whose root imports `scaled` with the statement `root`,
/// and imports `nine`, which imports it with `other`, lowers the shared imports of
/// `scaled` in `expected`.
fn assert_shared_imports(root: &str, other: &str, expected: &[&str]) {
    let program = program(
        &formatdoc! {"
            {root}
            import nine
            scaled::by(1) + nine::v
        "},
        &[
            ("scaled", SCALED),
            (
                "nine",
                &formatdoc! {"
                    {other}
                    pub v = scaled::by(3)
                "},
            ),
        ],
    );
    let expected: BTreeSet<String> = expected.iter().map(|s| s.to_string()).collect();
    let mut shared = shared_imports(&program);
    shared.remove("nine");
    assert_eq!(shared, expected);
}

#[rstest]
#[case::missing(
    indoc! {"
        import scaled
        1
    "},
    "this import passes no argument for the parameter `scale`, which has no default"
)]
#[case::unknown(
    indoc! {"
        import scaled(scale=1, nope=2)
        1
    "},
    "module `scaled` has no parameter `nope`"
)]
#[case::twice(
    indoc! {"
        import scaled(scale=1, scale=2)
        1
    "},
    "the parameter `scale` already has an argument"
)]
#[case::not_a_literal(
    indoc! {"
        import scaled(scale=1 + 2)
        1
    "},
    "an argument to an import's value parameter is supported only as a literal or an import name \
     for now"
)]
#[case::a_type_for_a_value(
    indoc! {"
        import scaled(scale=Int)
        1
    "},
    "`scale` takes a value, and a type is an argument only to a type parameter, whose name is \
     capitalized"
)]
#[case::not_a_literal_with_a_use_name(
    indoc! {"
        import scaled(scale=1 + 2) use by
        by(1)
    "},
    "an argument to an import's value parameter is supported only as a literal"
)]
#[case::mistyped(indoc! {r#"
    import scaled(scale="x")
    scaled::by(1)
"#}, "annotated as Int")]
#[timeout(Duration::from_secs(10))]
fn a_misused_import_argument_is_refused(#[case] root: &str, #[case] needle: &str) {
    assert_refused(&program(root, &[("scaled", SCALED)]), needle);
}

#[rstest]
#[case::feed("pub events: Feed(Int)")]
#[case::inferred_feed("pub events: Feed(_)")]
#[case::mut_var("pub count := 0")]
#[case::transactional_mut_var("pub count: Cell(Int) := 0")]
fn public_place_declarations_are_refused(#[case] declaration: &str) {
    let errors = compile_errors(&program("run producer", &[("producer", declaration)]));
    assert!(
        errors.contains("a place declaration cannot be public"),
        "{errors}"
    );
}

#[test]
fn stdin_is_importable_without_observing_world() {
    check_program_scalar(&program("import std::io::stdin\n1\n", &[]), Value::int(1));
}

#[test]
fn a_library_can_export_a_function_that_acquires_stdin() {
    check_program_scalar(
        &program(
            "import reader\n1\n",
            &[(
                "reader",
                "import std::io::stdin\npub def input():\n    stdin::lines()\n",
            )],
        ),
        Value::int(1),
    );
}

#[test]
fn stdin_is_not_a_prelude_call() {
    let errors = compile_errors(&program("import std::io::stdin as input\nstdin()\n", &[]));
    assert!(errors.contains("Unbound variable: 'stdin'"), "{errors}");
}

/// Importing a module whose top level requires or causes what none of its scopes discharges is
/// an error at the `import`, pointing at the statement that does (`docs/chl-spec.md`,
/// "Shareable modules"): writing a sink, reading a source, declaring a root
/// cell, or declaring a public feed.
#[rstest]
#[case::a_sink(indoc! {r#"
    import std::io::stdout
    stdout::writeln("hi")
"#}, "its top level causes `AffectWorld`", "stdout::writeln(\"hi\")")]
#[case::a_source(indoc! {"
    import std::io::stdin
    pub xs = stdin::lines()
"}, "its top level requires `ObserveWorld`", "stdin::lines()")]
#[case::a_transactional_variable(indoc! {"
    stock: Cell(Int) := 0
    pub n = 1
"}, "its top level causes `WriteCell(stock)`", "stock: Cell(Int) := 0")]
#[case::a_route(indoc! {"
    run std::http::serve(port=\"8080\", method=\"GET\", path=\"/x\") as server
    pub n = 1
"}, "it runs another module", "run std::http")]
#[timeout(Duration::from_secs(10))]
fn importing_a_module_that_is_run_is_refused(
    #[case] library: &str,
    #[case] why: &str,
    #[case] site: &str,
) {
    let errors = compile_errors(&program(
        indoc! {"
            import inventory
            1
        "},
        &[("inventory", library)],
    ));
    assert!(
        errors.contains(&format!(
            "module `inventory` is run, since {why}, so importing it is an error: run it instead"
        )),
        "{errors}"
    );
    assert!(errors.contains("this makes it a run"), "{errors}");
    assert!(errors.contains(site), "{errors}");
}

/// A module whose only state is induction variables and private feeds is imported: its top
/// level's end discharges what they cause (`docs/chl-spec.md`, "Shareable modules").
/// Its top level may loop and branch, each set of arguments gets a shared import
/// of its own, and two modules importing it with one set share one.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_with_only_induction_state_is_imported() {
    let tally = indoc! {"
        param n: Int = 1
        total := 0
        evens: Feed(_)
        for x in [1, 2, 3, 4]:
            total += x * n
            if x > 2:
                evens << x
        bonus := 0
        if n > 2:
            bonus += 1000
        else:
            bonus += 0
        pub sum = total + sum(evens) + bonus
    "};
    let mid = indoc! {"
        import tally(n=2)
        pub got = tally::sum
    "};
    let root = indoc! {"
        import tally(n=2)
        import tally(n=3) as three
        import mid
        tally::sum + three::sum * 10000 + mid::got * 100
    "};
    // `tally(n=2)` sums to 27, and `tally(n=3)` to 1037.
    check_program_scalar(
        &program(root, &[("tally", tally), ("mid", mid)]),
        Value::int(27 + 1037 * 10000 + 27 * 100),
    );
}

/// A module of functions over the caller's state is imported: a call to its
/// function with a `Mut` parameter takes the curried shape the function lowers
/// to, by qualified name and through `use` (`docs/chl-spec.md`, "9.6 Qualified
/// references").
#[rstest]
#[case::qualified("import bank\n", "bank::draw", "bank::transfer")]
#[case::used("import bank use draw, transfer\n", "draw", "transfer")]
#[timeout(Duration::from_secs(10))]
fn an_imported_function_writes_the_callers_state(
    #[case] import: &str,
    #[case] draw: &str,
    #[case] transfer: &str,
) {
    let bank = indoc! {"
        pub def draw(p: Mut(Int), amt: Int):
            p := p - amt
        pub def transfer(src: Mut(Int), dst: Mut(Int), amt):
            src := src - amt
            dst := dst + amt
    "};
    let root = formatdoc! {"
        {import}a: Cell(Int) := 100
        b: Cell(Int) := 0
        with begin():
            {draw}(&a, 10)
        with begin():
            {transfer}(&a, &b, 30)
        await_final(a) * 1000 + await_final(b)
    "};
    check_program_scalar(&program(&root, &[("bank", bank)]), Value::int(60_030));
}

/// An imported function transacts on the cells its caller passes by reference, by qualified
/// name and through `use`.
#[rstest]
#[case::qualified("import bank\n", "bank::draw", "bank::transfer")]
#[case::used("import bank use draw, transfer\n", "draw", "transfer")]
#[timeout(Duration::from_secs(10))]
fn an_imported_function_transacts_on_the_callers_references(
    #[case] import: &str,
    #[case] draw: &str,
    #[case] transfer: &str,
) {
    let bank = indoc! {"
        pub def draw(p: Ref(Int), amt: Int):
            with begin():
                *p := *p - amt
        pub def transfer(src: Ref(Int), dst: Ref(Int), amt):
            with begin():
                *src := *src - amt
                *dst := *dst + amt
    "};
    let root = formatdoc! {"
        {import}a: Cell(Int) := 100
        b: Cell(Int) := 0
        {draw}(ref(a), 10)
        {transfer}(ref(a), ref(b), 30)
        await_final(a) * 1000 + await_final(b)
    "};
    check_program_scalar(&program(&root, &[("bank", bank)]), Value::int(60_030));
}

/// A module's function with a `Feed` parameter takes the curried shape too, and one that feeds
/// an unannotated parameter the tupled one: a call by qualified name and through `use` feeds the
/// caller's feed.
#[rstest]
#[case::qualified("import logs\n", "logs::note", "logs::note_twice")]
#[case::used("import logs use note, note_twice\n", "note", "note_twice")]
#[timeout(Duration::from_secs(10))]
fn an_imported_function_feeds_the_callers_feed(
    #[case] import: &str,
    #[case] note: &str,
    #[case] note_twice: &str,
) {
    let logs = indoc! {"
        pub def note(o: Feed(Int), x: Int):
            o << x
        pub def note_twice(o: Feed(_), x):
            o << x
            o << x * 10
    "};
    let root = formatdoc! {"
        {import}out: Feed(_)
        {note}(&out, 1)
        {note_twice}(&out, 2)
        sum(out)
    "};
    check_program_scalar(&program(&root, &[("logs", logs)]), Value::int(23));
}

/// A loop passes its induction variable to another module's functions with a `Mut`
/// parameter, by qualified name and through `use` (`docs/chl-spec.md`, "9.7 Importing
/// asserts a shareable module").
#[rstest]
#[case::qualified("import counter\n", "counter::bump", "counter::add")]
#[case::used("import counter use bump, add\n", "bump", "add")]
#[timeout(Duration::from_secs(10))]
fn an_imported_function_writes_the_callers_induction_variable(
    #[case] import: &str,
    #[case] bump: &str,
    #[case] add: &str,
) {
    let counter = indoc! {"
        pub def bump(c: Mut(Int)):
            c := c + 1
        pub def add(c: Mut(Int), x: Int):
            c := c + x
    "};
    let root = formatdoc! {"
        {import}cnt: Mut(Int) := 0
        for x in [1, 2, 3]:
            {bump}(&cnt)
            {add}(&cnt, x)
        cnt
    "};
    check_program_scalar(&program(&root, &[("counter", counter)]), Value::int(9));
}

#[rstest]
#[case::module_as_a_value(indoc! {"
    import catalog
    catalog
"}, "`catalog` names a module")]
#[case::import_name_rebound(
    indoc! {"
        import catalog
        catalog = 1
        catalog
    "},
    "`catalog` is an import name, so no binder in its module takes it"
)]
#[case::import_name_as_a_parameter(
    indoc! {"
        import catalog
        def f(catalog):
            1
        f(2)
    "},
    "`catalog` is an import name"
)]
#[case::missing_type_member(
    indoc! {"
        import catalog
        x: catalog::Item = 1
        x
    "},
    "module `catalog` has no type member `Item`"
)]
#[case::type_member_as_a_value(
    indoc! {"
        import catalog
        catalog::Item
    "},
    "`catalog::Item` is a type, not a value"
)]
#[case::value_member_as_a_type(
    indoc! {"
        import catalog
        x: catalog::limit = 1
        x
    "},
    "`catalog::limit` is a value, not a type"
)]
#[case::unknown_qualifier("(nope::a=1).a\n", "`nope` does not name a module here")]
#[case::value_qualified_by_this("this::a\n", "`this` qualifies a label or a tag")]
#[case::through_a_value_member(
    indoc! {"
        import catalog
        catalog::limit::x
    "},
    "module `catalog` has no member `limit` bound to a module"
)]
#[case::second_import_of_a_name(
    indoc! {"
        import catalog
        import other as catalog
        1
    "},
    "`catalog` is already an import name"
)]
#[timeout(Duration::from_secs(10))]
fn a_misused_module_name_is_refused(#[case] root: &str, #[case] needle: &str) {
    assert_refused(
        &program(root, &[("catalog", CATALOG), ("other", "pub x = 1\n")]),
        needle,
    );
}

/// A statement an imported module may not hold is refused there: one that does nothing, and a
/// second binding of a public name.
#[rstest]
#[case::expression_statement(indoc! {"
    pub x = 1
    x + 1
"}, "this statement causes nothing and its value is discarded, so it does nothing")]
#[case::public_name_bound_twice(
    indoc! {"
        pub x = 1
        x = 2
    "},
    "`x` is public, so it is bound exactly once at its module's top level"
)]
#[timeout(Duration::from_secs(10))]
fn a_misused_library_statement_is_refused(#[case] library: &str, #[case] needle: &str) {
    assert_refused(
        &program(
            indoc! {"
                import lib
                1
            "},
            &[("lib", library)],
        ),
        needle,
    );
}

/// A reference or a `use` item into a module with errors of its own reports
/// nothing more: the module's errors account for it, and so does a method call on a value
/// read from it.
#[rstest]
#[case::qualified(indoc! {"
    import lib
    lib::missing
"})]
#[case::used(indoc! {"
    import lib use missing
    missing
"})]
#[case::method_call(indoc! {"
    import lib
    lib::missing.missing()
"})]
#[timeout(Duration::from_secs(10))]
fn a_reference_into_a_module_with_errors_adds_no_error(#[case] root: &str) {
    let errors = compile_errors(&program(root, &[("lib", "pub x = = 1\n")]));
    assert!(!errors.contains("has no member"), "{errors}");
    assert!(!errors.contains("missing"), "{errors}");
}

/// Unavailable `use` names are bound at placeholders in imported modules as in the root.
#[rstest]
#[case::parse("pub x = = 1")]
#[case::lower("pub x: Mut(Int) = 3")]
#[timeout(Duration::from_secs(10))]
fn a_use_of_a_module_with_errors_adds_no_error_below_the_root(#[case] lib: &str) {
    let mid = indoc! {"
        import lib use x
        pub v = x + 1
    "};
    let root = indoc! {"
        import mid
        mid::v
    "};
    let errors = compile_errors(&program(root, &[("mid", mid), ("lib", lib)]));
    assert!(!errors.contains("Unbound variable"), "{errors}");
    assert_eq!(report_count(&errors), 1, "{errors}");
}

/// A reference into a module lowering failed in hides no root inference error. The module
/// retains its interface and linked chain, including placeholders for failed definitions
/// (`src/ccl/design/type-inference.md`, "An error stops its statement, not the pass").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_reference_into_a_module_lowering_failed_in_hides_no_root_inference_error() {
    let root = indoc! {r#"
        import lib
        z = [1, "a"]
        (lib::y, z)
    "#};
    let errors = compile_errors(&program(
        root,
        &[(
            "lib",
            indoc! {"
            pub x: Mut(Int) = 3
            pub y = x + 1
        "},
        )],
    ));
    assert!(
        errors.contains("introduces a mutable with the immutable"),
        "{errors}"
    );
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

/// A module whose own check fails hides no error of the root's: the program is inferred all
/// the same, and an error naming the module's code is left to its check
/// (`docs/modules.md`, "Checking a module on its own").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_whose_check_fails_hides_no_error_of_the_root() {
    let library = indoc! {r#"
        pub def f(x):
            (x + 1, x + "s")
    "#};
    let root = indoc! {r#"
        import lib
        z = [2, "b"]
        (lib::f(1), z)
    "#};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(
        errors.contains("No type satisfies every requirement"),
        "{errors}"
    );
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_import_cycle_keeps_root_inference_without_lowering_dependencies() {
    let root = indoc! {r#"
        import a
        import c
        missing = c::nope
        v = [1, "a"]
        (missing, v)
    "#};
    let a = indoc! {"
        import b
        pub v = b::u
    "};
    let b = indoc! {"
        import a
        pub u = 1
    "};
    let errors = compile_errors(&program(
        root,
        &[("a", a), ("b", b), ("c", r#"pub bad = [1, "a"]"#)],
    ));
    assert!(errors.contains("cycle"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_root_error_after_a_clean_run_has_no_copy_failure_label() {
    let root = indoc! {r#"
        run a
        v = [1, "a"]
        v
    "#};
    let a = indoc! {"
        pub y = 1
        visits: Cell(Int) := 0
    "};
    let errors = compile_errors(&program(root, &[("a", a)]));
    assert_eq!(report_count(&errors), 1, "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert!(!errors.contains("whose copy fails"), "{errors}");
}

/// A module that does not load hides no error of the root's: it is a module with errors of
/// its own, so a reference into it, a value, a type or a constructor, reports nothing more.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_that_does_not_load_hides_no_error_of_the_root() {
    let root = indoc! {r#"
        import nothere
        import gone use f
        x: nothere::T = 3
        z = nothere::x + f(1)
        s = nothere::Shape::circle(1)
        v = [1, "a"]
        (x, z, s, v)
    "#};
    let errors = compile_errors(&program(root, &[]));
    assert!(errors.contains("no module `nothere`"), "{errors}");
    assert!(errors.contains("no module `gone`"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 3, "{errors}");
}

#[rstest]
#[case::import("import nothere use Shape as Form, T as Item, f as make, sub")]
#[case::run("run nothere use Shape as Form, T as Item, f as make, sub")]
#[timeout(Duration::from_secs(10))]
fn unavailable_use_members_recover_without_guessing_their_kind(#[case] statement: &str) {
    let root = formatdoc! {r#"
        {statement}
        x: Item = make(1)
        y: Item(Int) = 2
        s = Form::circle(1)
        q = sub::f(1)
        v = [1, "a"]
        (x, y, s, q, v)
    "#};
    let errors = compile_errors(&program(&root, &[]));
    assert!(errors.contains("no module `nothere`"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[case::import("import nothere use Area as Measure", "Measure")]
#[case::run("run nothere use Area as Measure", "Measure")]
#[case::qualified("import nothere", "nothere::Area")]
#[timeout(Duration::from_secs(10))]
fn an_unavailable_trait_skips_its_instance_and_checks_the_rest_of_the_module(
    #[case] statement: &str,
    #[case] head: &str,
) {
    let root = formatdoc! {r#"
        {statement}
        instance {head}(Int):
            def area(s):
                1 + "skipped"
        v = [1, "a"]
        v
    "#};
    let errors = compile_errors(&program(&root, &[]));
    assert!(errors.contains("no module `nothere`"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[case::used("import nothere use Shape as Form", "Form")]
#[case::qualified("import nothere", "nothere::Shape")]
#[timeout(Duration::from_secs(10))]
fn an_unavailable_constructor_pattern_recovers_its_statement(
    #[case] statement: &str,
    #[case] ty: &str,
) {
    let root = formatdoc! {r#"
        {statement}
        x = 1
        match x:
            case {ty}::circle(r):
                r
        v = [1, "a"]
        v
    "#};
    let errors = compile_errors(&program(&root, &[]));
    assert!(errors.contains("no module `nothere`"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[test]
fn an_unavailable_trait_requirement_recovers_its_function() {
    let root = indoc! {r#"
        import nothere use Area
        def area(s: Int) requires Area(Int):
            s
        v = [1, "a"]
        (area(1), v)
    "#};
    let errors = compile_errors(&program(root, &[]));
    assert!(errors.contains("no module `nothere`"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[case::lowering(indoc! {"
    pub type Broken:
        broken(x: Unknown)
"}, "unknown type annotation", false)]
#[case::cycle(indoc! {"
    import lib
    pub known = 1
"}, "cycle", true)]
#[timeout(Duration::from_secs(10))]
fn use_members_of_a_module_with_no_usable_lowering_remain_unavailable(
    #[case] library: &str,
    #[case] cause: &str,
    #[case] inferred: bool,
) {
    let root = indoc! {r#"
        import lib use Area, Shape
        instance Area(Int):
            def area(s):
                1 + "skipped"
        s = Shape::circle(1)
        v = [1, "a"]
        (s, v)
    "#};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(errors.contains(cause), "{errors}");
    assert_eq!(
        errors.contains("The values that meet here have no common type"),
        inferred,
        "{errors}"
    );
    assert_eq!(report_count(&errors), 1 + usize::from(inferred), "{errors}");
}

#[rstest]
#[case::constructor("s = Shape::circle(1)", "is not a nominal type")]
#[case::instance(indoc! {"
    instance Shape(Int):
        def area(s):
            s
"}, "names no trait")]
#[timeout(Duration::from_secs(10))]
fn a_known_use_member_keeps_its_declaration_kind(#[case] use_: &str, #[case] expected: &str) {
    let root = formatdoc! {"
        import lib use Shape
        {use_}
        1
    "};
    let errors = compile_errors(&program(&root, &[("lib", "pub Shape = Int")]));
    assert!(errors.contains(expected), "{errors}");
    assert_eq!(report_count(&errors), 1, "{errors}");
}

/// A module with lowering errors of its own reports its type errors too: its check reads the
/// remaining statements, and importers retain the module's declared constraints.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_with_lowering_errors_reports_its_type_errors() {
    let library = indoc! {r#"
        pub x: Mut(Int) = 3
        pub def g(a: Int) => String:
            a
        pub w = [1, "c"]
    "#};
    let root = indoc! {r#"
        import lib
        z = [2, "b"]
        (lib::g(1), z)
    "#};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(errors.contains("introduces a mutable"), "{errors}");
    assert!(
        errors.contains("annotated as String, but inferred as Int"),
        "{errors}"
    );
    assert_eq!(
        errors
            .matches("The values that meet here have no common type")
            .count(),
        2,
        "{errors}"
    );
    assert_eq!(report_count(&errors), 4, "{errors}");
}

/// A module two others import is evaluated once: its bindings stand once in the
/// linked tree, ahead of both importers' (`docs/chl-spec.md`, "9.7 Importing
/// asserts a shareable module").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_imported_module_is_linked_once() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::symbolic::symbolic;
    let program = program(
        indoc! {"
            import left
            import right
            left::n + right::n
        "},
        &[
            ("base", "pub shared = 7\n"),
            (
                "left",
                indoc! {"
                    import base
                    pub n = base::shared + 1
                "},
            ),
            (
                "right",
                indoc! {"
                    import base
                    pub n = base::shared + 2
                "},
            ),
        ],
    );
    let tree = symbolic(&compile_to(&program, Phase::Lower).expect("compiles"));
    assert_eq!(tree.matches("let base::shared =").count(), 1, "{tree}");
    let order: Vec<usize> = [
        "let base::shared =",
        "let left::n = base::shared + 1",
        "let right::n = base::shared + 2",
    ]
    .iter()
    .map(|binding| {
        tree.find(binding)
            .unwrap_or_else(|| panic!("{binding} in {tree}"))
    })
    .collect();
    assert!(order.windows(2).all(|w| w[0] < w[1]), "link order: {tree}");
    check_program_scalar(&program, Value::int(17));
}

/// A type alias among a module's top-level statements leaves the members below
/// it top-level, so they carry their module too.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_member_below_a_type_alias_carries_its_module() {
    let errors = compile_errors(&program(
        indoc! {"
            import lib
            x: {Int where _ > lib::limit} = 5
            x
        "},
        &[(
            "lib",
            indoc! {"
                Small = Int
                pub limit: Small = 10
            "},
        )],
    ));
    assert!(
        errors.contains("annotated as {Int where _ > lib::limit}"),
        "{errors}"
    );
}

/// An imported member renders with its module, so a diagnostic names
/// `catalog::limit` rather than a bare `limit` (`docs/modules.md`, "Names carry
/// their home").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_diagnostic_qualifies_an_imported_member() {
    let errors = compile_errors(&program(
        indoc! {"
            import catalog
            x: {Int where _ > catalog::limit} = 5
            x
        "},
        &[("catalog", CATALOG)],
    ));
    assert!(
        errors.contains("annotated as {Int where _ > catalog::limit}"),
        "{errors}"
    );
}

/// The inspector's payload carries one file, so a program of several modules
/// gets the degraded payload, saying why.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn the_inspector_refuses_a_program_of_several_modules() {
    let payload = cambra::inspector_server::snapshot_body_pretty(
        &mut GlobalContext::default(),
        &program(
            indoc! {"
            import base
            base::n
        "},
            &[("base", "pub n = 1\n")],
        ),
    );
    assert!(payload.contains(r#""payloadKind": "failed""#), "{payload}");
    assert!(
        payload.contains("a program of several modules is not supported yet"),
        "{payload}"
    );
}

#[rstest]
#[case::an_unrelated_join(
    indoc! {r#"
        pub def f(x):
            x + 1
        pub bad = [1, "a"]
    "#},
    "The values that meet here have no common type",
)]
#[case::an_unrelated_unbound_name(
    indoc! {"
        pub def f(x):
            x + 1
        pub bad = nope
    "},
    "Unbound variable: 'nope'",
)]
#[timeout(Duration::from_secs(10))]
fn a_module_defect_and_a_bad_use_are_both_reported(#[case] library: &str, #[case] defect: &str) {
    let root = indoc! {r#"
        import lib
        x = lib::f("s")
        x
    "#};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(errors.contains(defect), "{errors}");
    assert!(
        errors.contains("No Addable instance for this call"),
        "{errors}"
    );
    assert!(errors.contains("required here"), "{errors}");
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_broken_function_keeps_its_declared_contract_for_bad_uses() {
    let library = indoc! {"
        pub def f(x: Int) => String:
            x
    "};
    let root = indoc! {"
        import lib
        lib::f(True)
    "};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(errors.contains("Annotation mismatch"), "{errors}");
    assert!(errors.contains("expected Int, found Bool"), "{errors}");
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_module_defect_does_not_hide_a_failure_inside_a_specialized_body() {
    let library = indoc! {r#"
        pub def f(c, a):
            a if c else "s"
        pub bad = [1, "a"]
    "#};
    let root = indoc! {"
        import lib
        lib::f(True, 1)
    "};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert_eq!(report_count(&errors), 2, "{errors}");
    assert!(errors.contains("main.cambra"), "{errors}");
}

#[rstest]
#[case::bounded_parameter(
    indoc! {r#"
        pub def f(x <: Int):
            [1, "a"]
    "#},
    "lib::f(True)",
)]
#[case::bounded_partial_parameters(
    indoc! {r#"
        pub def f(x <: {Int, ..}, y):
            [1, "a"]
    "#},
    "lib::f((True, 1), 1)",
)]
#[case::bounded_type_parameter(
    indoc! {r#"
        pub def f(T <: Int, x: T):
            [1, "a"]
    "#},
    "lib::f(True)",
)]
#[case::partial_parameters(
    indoc! {r#"
        pub def f(x: Int, y):
            [1, "a"]
    "#},
    "lib::f(True, 1)",
)]
#[case::partial_nested_parameter(
    indoc! {r#"
        pub def f(x: {Int, _}):
            [1, "a"]
    "#},
    "lib::f((True, 1))",
)]
#[case::result_only(
    indoc! {r#"
        pub def f(x) => Int:
            [1, "a"]
    "#},
    "answer: String = lib::f(1)",
)]
#[case::bounded_value(
    indoc! {r#"
        pub f <: Int = [1, "a"]
    "#},
    "answer: String = lib::f",
)]
#[timeout(Duration::from_secs(10))]
fn a_broken_definition_keeps_its_explicit_constraints(
    #[case] library: &str,
    #[case] caller: &str,
    #[values(false, true)] valid: bool,
) {
    let caller = if valid {
        caller
            .replace("True", "1")
            .replace("answer: String", "answer: Int")
    } else {
        caller.to_owned()
    };
    let root = indoc::formatdoc! {"
        import lib
        {caller}
        1
    "};
    let errors = compile_errors(&program(&root, &[("lib", library)]));
    assert!(errors.contains("lib.cambra:"), "{errors}");
    assert_eq!(report_count(&errors), if valid { 1 } else { 2 }, "{errors}");
    assert_eq!(errors.contains("main.cambra:2:"), !valid, "{errors}");
}

#[rstest]
#[timeout(Duration::from_secs(10))]
fn recovery_does_not_invent_constraints_for_unannotated_positions() {
    let library = indoc! {r#"
        pub def f(x: Int, y):
            [1, "a"]
    "#};
    let root = indoc! {r#"
        import lib
        a: String = lib::f(1, True)
        b: Int = lib::f(1, "s")
        1
    "#};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert_eq!(report_count(&errors), 1, "{errors}");
    assert!(errors.contains("lib.cambra:"), "{errors}");
}

#[rstest]
#[case::exact(":")]
#[case::bounded("<:")]
#[timeout(Duration::from_secs(10))]
fn a_failed_value_keeps_declared_components_and_freshens_unknown_ones(
    #[case] mode: &str,
    #[values(false, true)] valid: bool,
) {
    let library = indoc::formatdoc! {r#"
        pub f {mode} {{Int, _}} = [1, "a"]
    "#};
    let first = if valid { "Int" } else { "Bool" };
    let root = indoc::formatdoc! {r#"
        import lib
        a: {{{first}, String}} = lib::f
        b: {{Int, Bool}} = lib::f
        1
    "#};
    let errors = compile_errors(&program(&root, &[("lib", &library)]));
    assert_eq!(report_count(&errors), if valid { 1 } else { 2 }, "{errors}");
    assert!(errors.contains("lib.cambra:"), "{errors}");
    assert_eq!(errors.contains("main.cambra:2:"), !valid, "{errors}");
}

#[rstest]
#[case::only_rejected(false)]
#[case::valid_sibling_remains_checked(true)]
#[timeout(Duration::from_secs(20))]
fn a_rejected_outer_run_omits_its_nested_copies(#[case] invalid_sibling_use: bool) {
    let worker = indoc! {"
        param T <: Int
        param x: T
        visits := x
        visits := visits + 1
        pub n = 1
    "};
    let mid = indoc! {"
        param T <: Int
        param x: T
        run worker(T=T, x=x) as inner
        pub n = inner::n
    "};
    let use_ = if invalid_sibling_use {
        r#"good::n + "s""#
    } else {
        "1"
    };
    let root = formatdoc! {r#"
        run mid(T=String, x="s") as bad
        run mid(T=Int, x=1) as good
        {use_}
    "#};
    let errors = compile_errors(&program(&root, &[("worker", worker), ("mid", mid)]));
    assert_eq!(
        report_count(&errors),
        if invalid_sibling_use { 2 } else { 1 },
        "{errors}"
    );
    assert!(!errors.contains("worker.cambra:"), "{errors}");
}

#[rstest]
#[case::direct(false, false)]
#[case::nested(true, false)]
#[case::importer_stays_checked(false, true)]
#[case::nested_importer_stays_checked(true, true)]
#[timeout(Duration::from_secs(20))]
fn a_rejected_run_reports_nothing_from_its_nonbinding_statements(
    #[case] nested: bool,
    #[case] invalid_importer: bool,
) {
    let worker = indoc! {"
        param T <: Int
        param x: T
        visits := x
        visits := visits + 1
        visits := x + 1
        committed: Cell(Int) := 0
        pub n = 1
    "};
    let mid = indoc! {r#"
        run worker(T=String, x="s") as bad
        pub n = 1
    "#};
    let declaration = if nested {
        "run mid as bad"
    } else {
        r#"run worker(T=String, x="s") as bad"#
    };
    let use_ = if invalid_importer { r#"1 + "s""# } else { "1" };
    let root = formatdoc! {"
        {declaration}
        {use_}
    "};
    let errors = compile_errors(&program(&root, &[("worker", worker), ("mid", mid)]));
    assert_eq!(
        report_count(&errors),
        if invalid_importer { 2 } else { 1 },
        "{errors}"
    );
    assert!(!errors.contains("worker.cambra:"), "{errors}");
}

#[rstest]
#[case::exact("pub broken: Int = absent::value", r#"lib::broken + "t""#)]
#[case::bounded("pub broken <: Int = absent::value", r#"lib::broken + "t""#)]
#[case::partial("pub broken: {Int, _} = absent::value", r#"lib::broken.0 + "t""#)]
#[case::parse("pub broken: Int = 1 +// 2", r#"lib::broken + "t""#)]
#[case::function(indoc! {"
    pub def broken(a: Int) => String:
        absent::value
"}, r#"(lib::broken("t"), lib::broken(1) + 1)"#)]
#[timeout(Duration::from_secs(10))]
fn a_partial_module_preserves_usable_exports_and_declarations(
    #[case] declaration: &str,
    #[case] invalid_use: &str,
) {
    let library = formatdoc! {r#"
        {declaration}
        pub healthy = "s"
    "#};
    let root = formatdoc! {r#"
        import lib
        ({invalid_use}, lib::healthy + 1)
    "#};
    let errors = compile_errors(&program(&root, &[("lib", &library)]));
    assert!(!errors.contains("Unbound variable"), "{errors}");
    assert!(!errors.contains("has no member"), "{errors}");
    let expected = if declaration.contains("def broken") {
        4
    } else {
        3
    };
    assert_eq!(report_count(&errors), expected, "{errors}");
    assert!(errors.contains("No Addable instance"), "{errors}");
}

#[test]
fn a_partial_module_preserves_visibility_of_known_members() {
    let library = indoc! {"
        pub broken = 1 +// 2
        hidden = 1
    "};
    let root = indoc! {"
        import lib
        lib::hidden
    "};
    let errors = compile_errors(&program(root, &[("lib", library)]));
    assert!(errors.contains("private to module"), "{errors}");
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[case::import("import lib use Area, Shape")]
#[case::run("run lib use Area, Shape")]
#[timeout(Duration::from_secs(10))]
fn a_partial_interface_keeps_unknown_use_members_unavailable(#[case] statement: &str) {
    let root = formatdoc! {r#"
        {statement}
        instance Area(Int):
            def area(s):
                1 + "skipped"
        s = Shape::circle(1)
        v = [1, "a"]
        (s, v)
    "#};
    let errors = compile_errors(&program(&root, &[("lib", "pub broken = 1 +// 2")]));
    assert!(errors.contains("found '//'"), "{errors}");
    assert!(
        errors.contains("The values that meet here have no common type"),
        "{errors}"
    );
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[rstest]
#[case::alias(
    "pub Shape = Int",
    "Shape",
    "Shape::circle(1)",
    "is not a nominal type"
)]
#[case::known_trait(indoc! {"
    pub trait Area(S):
        def area(s: S) => Int
"}, "Area", "Area::area(1)", "a trait's functions are read from an instance")]
#[case::private_trait(indoc! {"
    trait Area(S):
        def area(s: S) => Int
"}, "Area", "1", "private to module")]
#[case::nominal(
    "pub type Shape = Int",
    "Shape",
    "Shape::circle(1)",
    "declares no constructor or function"
)]
#[timeout(Duration::from_secs(10))]
fn a_partial_interface_keeps_known_use_members_authoritative(
    #[case] declaration: &str,
    #[case] member: &str,
    #[case] use_: &str,
    #[case] expected: &str,
) {
    let library = formatdoc! {"
        pub broken = 1 +// 2
        {declaration}
    "};
    let root = formatdoc! {"
        import lib use {member}
        {use_}
    "};
    let errors = compile_errors(&program(&root, &[("lib", &library)]));
    assert!(errors.contains("found '//'"), "{errors}");
    assert!(errors.contains(expected), "{errors}");
    assert_eq!(report_count(&errors), 2, "{errors}");
}

#[test]
fn partial_interfaces_retain_constraints_through_diamond_imports() {
    let library = indoc! {"
        pub broken: Int = absent::value
        pub healthy = 2
    "};
    let left = indoc! {"
        import lib
        pub value = lib::healthy
    "};
    let right = indoc! {"
        import lib
        pub value = lib::healthy
    "};
    let root = indoc! {r#"
        import left
        import right
        a = left::value + "s"
        b = right::value + "t"
        (a, b)
    "#};
    let errors = compile_errors(&program(
        root,
        &[("lib", library), ("left", left), ("right", right)],
    ));
    assert_eq!(report_count(&errors), 3, "{errors}");
    assert_eq!(errors.matches("No Addable instance").count(), 2, "{errors}");
}

#[rstest]
#[case::value("Module{unknown: Int, healthy: Int}")]
#[case::type_member("Module{Unknown <: Int, healthy: Int}")]
#[case::nested_module("Module{unknown: Module{value: Int}, healthy: Int}")]
fn a_partial_module_argument_keeps_known_entries_and_stands_in_for_unknown_ones(
    #[case] module_type: &str,
) {
    let library = indoc! {"
        pub broken = 1 +// 2
        pub healthy = 2
    "};
    let client = formatdoc! {"
        param m: {module_type}
        pub value = m::healthy
    "};
    let root = indoc! {r#"
        import lib
        import client(m=lib) as c
        c::value + "s"
    "#};
    let errors = compile_errors(&program(root, &[("lib", library), ("client", &client)]));
    assert!(!errors.contains("has no member"), "{errors}");
    assert!(!errors.contains("has no public member"), "{errors}");
    assert!(errors.contains("No Addable instance"), "{errors}");
    assert_eq!(report_count(&errors), 2, "{errors}");
}

/// A root's parameters remain abstract in its own check after contained lowering errors.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_root_with_lowering_errors_checks_its_parameters() {
    let root = indoc! {"
        param T <: Int = Int
        x: Mut(Int) = 3
        def f(a: T) => T:
            a + 1
        f(1)
    "};
    let errors = compile_errors(&program(root, &[]));
    assert!(errors.contains("introduces a mutable"), "{errors}");
    assert!(
        errors.contains("annotated as T, but inferred as Int"),
        "{errors}"
    );
}
