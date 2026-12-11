//! A loop whose iterations interact runs in its source's position order, and its positions must
//! be orderable (`docs/chl-spec.md`, "Ordered loops").

use super::helpers::*;
use super::modules::program;
use super::type_parameters::printed_annotation;
use cambra::ccl::context::{GlobalContext, check_program};
use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

#[rstest]
#[case::a_list_by_index(indoc! {"
    s := 0
    for v in [3, 1, 2]:
        s := s * 10 + v
    s
"}, 312)]
#[case::a_map_by_key(indoc! {"
    m = map([3: 30, 1: 10, 2: 20])
    s := 0
    for v in m:
        s := s * 100 + v
    s
"}, 102030)]
#[case::two_generators_by_their_positions(indoc! {"
    s := 0
    for v in [x * y for x in [3, 1] for y in [1, 2]]:
        s := s * 10 + v
    s
"}, 3612)]
#[case::eleven_generators_by_position_not_by_name(indoc! {"
    last := 0
    for v in [a + b + c + d + e + f + g + h + i + j + k for a in [0] for b in [0] for c in [0] for d in [0] for e in [0] for f in [0] for g in [0] for h in [0] for i in [0] for j in [0, 100] for k in [1, 2]]:
        last := v
    last
"}, 102)]
#[case::a_polymorphic_definition_at_each_use(indoc! {"
    def lastof(c):
        last := 0
        for v in c:
            last := v
        last + 0
    lastof([1, 5, 2]) * 100 + lastof(map([2: 7, 1: 9]))
"}, 207)]
#[case::a_nominal_key_by_its_declarations_order(indoc! {"
    type Q = {zeta: Int, alpha: Int}
    instance Equatable(Q, Q)
    instance Orderable(Q, Q)
    m = map([Q::new((zeta=1, alpha=9)): 10, Q::new((zeta=2, alpha=0)): 20])
    s := 0
    for v in m:
        s := s * 100 + v
    s
"}, 1020)]
#[case::a_nominal_key_of_several_parameters(indoc! {"
    type P:
        new(zeta: Int, alpha: Int)
    instance Equatable(P, P)
    instance Orderable(P, P)
    m = map([P::new(2, 0): 20, P::new(1, 9): 10])
    s := 0
    for v in m:
        s := s * 100 + v
    s
"}, 1020)]
#[case::a_loop_that_only_feeds_needs_no_order(indoc! {"
    o: Feed(_)
    m = map([(a=1): 10, (a=2): 20])
    for v in m:
        o << v
    sum(o)
"}, 30)]
fn runs_in_position_order(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// `max`, `min` and `<` read the order an ordered loop runs in.
#[rstest]
#[case::max(indoc! {"
    q = max([Q::new((zeta=1, alpha=9)), Q::new((zeta=2, alpha=0))])
    match q:
        case Q::new(r):
            r.zeta
"}, 2)]
#[case::min(indoc! {"
    q = min([Q::new((zeta=1, alpha=9)), Q::new((zeta=2, alpha=0))])
    match q:
        case Q::new(r):
            r.zeta
"}, 1)]
#[case::less(indoc! {"
    if Q::new((zeta=1, alpha=9)) < Q::new((zeta=2, alpha=0)):
        1
    else:
        0
"}, 1)]
fn comparisons_agree(#[case] code: &str, #[case] expected: i64) {
    let q = indoc! {"
        type Q = {zeta: Int, alpha: Int}
        instance Equatable(Q, Q)
        instance Orderable(Q, Q)
    "};
    check_scalar(&format!("{q}{code}"), Value::int(expected));
}

/// A loop that must run in order is refused over positions with no order: record keys, a map's
/// whose key type the source's type states included, and a concatenation, whose parts have none
/// between them. The refusal says what orders the loop and what its source's positions are.
#[rstest]
#[case::record_keys(indoc! {"
    m = map([(a=1): 10, (a=2): 20])
    last := 0
    for v in m:
        last := v
    last
"}, "positions of type `{a: Int}`, which have no order")]
#[case::keys_a_parameter_states(indoc! {"
    def total(m: Map({a: Int}, Int)):
        t := 0
        for v in m:
            t += v
        t + 0
    total(box(map([(a=1): 10])))
"}, "keys of type `{a: Int}`, which have no order")]
#[case::a_concatenation(indoc! {"
    acc := 0
    for v in [1, 2] ++ [3]:
        acc := acc * 10 + v
    acc
"}, "the positions of a concatenation, which puts neither part first")]
#[case::a_bound_concatenation(indoc! {"
    xs = [1, 2] ++ [3]
    acc := 0
    for v in xs:
        acc += v
    acc
"}, "the positions of a concatenation, which puts neither part first")]
#[case::a_concatenation_around_a_nested_loop(indoc! {"
    total := 0
    for x in [1] ++ [2]:
        for y in [10, 20]:
            total := total * 100 + x * y
    total
"}, "the positions of a concatenation, which puts neither part first")]
#[case::a_counter_beside_a_block(indoc! {"
    hits: Cell(Int) := 0
    def f(a, b):
        n := 0
        for x in a ++ b:
            with begin():
                hits := hits + x
            n += 1
        n + 0
    f([1], [2])
"}, "the positions of a concatenation, which puts neither part first")]
fn positions_without_an_order_are_refused(#[case] code: &str, #[case] positions: &str) {
    check_compile_error(
        code,
        "this loop runs in its source's position order, since its body writes",
    );
    check_compile_error(code, &format!("but this source has {positions}"));
}

/// A transactional write orders no loop: a transaction's writes commit in commit order, not in
/// the source's position order, so a loop whose iterations only run transactions over root cells
/// needs no order of its positions, whether the block writes directly or through a call
/// (`docs/chl-spec.md`, "Ordered loops").
#[rstest]
#[case::over_a_concatenation(indoc! {"
    hits: Cell(Int) := 0
    pub def f(a: List(Int), b: List(Int)):
        for x in a ++ b:
            with begin():
                hits := hits + x
        0
"})]
#[case::over_a_set_of_records(indoc! {"
    hits: Cell(Int) := 0
    pub def f(s: Set({a: Int})):
        for r in s:
            with begin():
                hits := hits + 1
        0
"})]
#[case::through_a_call(indoc! {"
    hits: Cell(Int) := 0
    def bump(x):
        hits := hits + x
        x
    pub def f(a: List(Int), b: List(Int)):
        for x in a ++ b:
            with begin():
                bump(x)
        0
"})]
fn transactional_writes_order_no_loop(#[case] code: &str) {
    check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
}

/// A loop of blocks over a concatenation runs, each iteration one transaction.
#[test]
fn a_loop_of_blocks_over_a_concatenation_runs() {
    check_scalar(
        indoc! {"
            t: Cell(Int) := 0
            for y in [10] ++ [20]:
                with begin():
                    t := t + y
            await_final(t)
        "},
        Value::int(30),
    );
}

/// An exception escaping the body orders the loop, a block beside it or not.
#[test]
fn an_escaping_raise_orders_a_loop_of_blocks() {
    check_compile_error(
        indoc! {"
            hits: Cell(Int) := 0
            def f(a, b):
                for x in a ++ b:
                    with begin():
                        hits := hits + x
                    if x < 0:
                        raise x
                0
            r = try:
                    f([1], [2])
                except Int as e:
                    e
            r
        "},
        "since an exception may escape its body, but this source has the positions of a \
         concatenation",
    );
}

#[rstest]
#[case::a_list("[1, 2, 3]", false)]
#[case::a_concatenation("[1, 2] ++ [3]", true)]
#[case::a_map_with_record_keys("map([(a=1): 1, (a=2): 2])", true)]
fn a_raising_callback_requires_ordered_positions(#[case] source: &str, #[case] refused: bool) {
    let code = indoc! {"
        def each(f, xs):
            for x in xs:
                f(x)
            0
        def fail(x: Int) => Int:
            raise x
        try:
            each(fail, SOURCE)
        except Int as e:
            e
    "}
    .replace("SOURCE", source);
    if refused {
        check_compile_error(
            &code,
            "this call runs a loop in its source's position order",
        );
    } else {
        check_scalar(&code, Value::int(1));
    }
}

#[test]
fn a_generic_writer_requires_orderable_boxed_keys() {
    let definition = indoc! {"
        def inc(x: Mut(Int)):
            x += 1
        def counted(xs):
            c := 0
            for x in xs:
                inc(&c)
            c
    "};
    check_scalar(
        &format!("{definition}counted(box(map([2: 20, 1: 10])))"),
        Value::int(2),
    );
    check_compile_error(
        &format!("{definition}counted(box(map([(a=1): 10, (a=2): 20])))"),
        "runs a loop in its source's position order",
    );
}

#[test]
fn a_counter_needs_addition_independently_of_the_key() {
    let definition = indoc! {"
        pub def count(xs):
            n := 0
            for x in xs:
                n := n + 1
            n
    "};
    let signature = printed_annotation(definition, "count");
    let source = indoc::formatdoc! {"
        {definition}
        written: {signature} = count
        written([4, 5]) + written([])
    "};
    check_scalar(&source, Value::int(2));
}

#[test]
fn a_repeated_addition_can_use_its_accumulator_type() {
    let definition = indoc! {"
        pub def repeated(xs, y):
            n := 0
            for x in xs:
                n += y
            n
    "};
    let signature = printed_annotation(definition, "repeated");
    let source = indoc::formatdoc! {"
        {definition}
        written: {signature} = repeated
    "};
    check_scalar(&format!("{source}written([1, 2], 3)"), Value::int(6));
    for call in ["repeated", "written"] {
        check_compile_error(
            &format!(r#"{source}{call}([], "hello")"#),
            "No Addable instance",
        );
    }
}

#[test]
fn a_sum_uses_the_same_keys_for_addition_and_ordering() {
    let definition = indoc! {"
        pub def total(xs):
            n := 0
            for x in xs:
                n += x
            n
    "};
    let signature = printed_annotation(definition, "total");
    assert!(signature.contains("OrderableIfRequiredBy("), "{signature}");
    assert!(!signature.contains("Orderable("), "{signature}");
    let source = indoc::formatdoc! {"
        {definition}
        written: {signature} = total
    "};
    for call in ["total", "written"] {
        check_scalar(
            &format!("{source}{call}(box(map([2: 20, 1: 10])))"),
            Value::int(30),
        );
        check_compile_error(
            &format!("{source}{call}(box(map([(a=1): 10, (a=2): 20])))"),
            "runs a loop in its source's position order",
        );
        check_compile_error(
            &format!(r#"{source}{call}(["hello"])"#),
            "No Addable instance",
        );
    }
}

#[test]
fn a_written_ordering_condition_supplies_a_writers_order() {
    let definition = indoc! {"
        def inc(x: Mut(Int)):
            x += 1
        pub def counted(T, xs: T) => Int requires only r: Iterable(T), forall (source: r::Elements) OrderableIfRequiredBy(Keys(source), Write(*)):
            c := 0
            for x in xs:
                inc(&c)
            c
    "};
    check_scalar(&format!("{definition}counted([1, 2])"), Value::int(2));
    super::modules::assert_refused(
        &program(&format!("{definition}counted(box(map([(a=1): 10])))"), &[]),
        "have no order",
    );
    for condition in [
        "",
        ", OrderableIfRequiredBy(Int, Write(*))",
        ", forall (source: r::Elements) OrderableIfRequiredBy(Keys(source), nothing)",
    ] {
        let replaced = definition.replace(
            ", forall (source: r::Elements) OrderableIfRequiredBy(Keys(source), Write(*))",
            condition,
        );
        super::modules::assert_refused(
            &program(&format!("{replaced}counted([1, 2])"), &[]),
            "does not list",
        );
    }
}

const STRUCTURAL_WRITER: &str = indoc! {"
        def inc(x: Mut(Int)):
            x += 1
        pub def counted(xs: _ |=> Int):
            c := 0
            for x in xs:
                inc(&c)
            c
    "};

#[test]
fn a_structural_writer_can_be_given_a_less_precise_contract() {
    let code = indoc::formatdoc! {"
        {STRUCTURAL_WRITER}
        pub wider: forall (C <: _ |=> Int) C => Int requires forall (a: C) OrderableIfRequiredBy(Keys(a), Write(*)) causes Raise(Int) = counted
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    let wider = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub wider: "))
        .unwrap();
    assert!(wider.contains("causes Raise(Int)"), "{interface}");
    assert!(wider.contains("OrderableIfRequiredBy("), "{interface}");
}

#[test]
fn a_structural_writer_checks_the_collections_boxed_keys() {
    let definition = STRUCTURAL_WRITER;
    let interface =
        check_program(&mut GlobalContext::default(), &program(definition, &[])).unwrap();
    let signature = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub counted: "))
        .expect("the public member has a contract");
    assert_eq!(
        signature,
        "forall (T1 <: _ |=> Int) T1 => Int requires forall (c: T1) OrderableIfRequiredBy(Keys(c), Write(*))"
    );
    let code = indoc::formatdoc! {"
        {definition}
        pub checked: {signature} = counted
    "};
    let checked = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(
        checked
            .lines()
            .any(|l| l.strip_prefix("pub checked: ") == Some(signature)),
        "{checked}"
    );
    for invalid in [
        "forall (C <: _ |=> Int, D <: _ |=> Int) C => Int requires forall (a: D) OrderableIfRequiredBy(Keys(a), Write(*))".to_owned(),
        signature.replace("Write(*)", "nothing"),
        signature.split_once(" requires ").unwrap().0.to_owned(),
    ] {
        let source = format!("{definition}pub wrong: {invalid} = counted");
        let errors = check_program(&mut GlobalContext::default(), &program(&source, &[]))
            .expect_err("the ordering condition is required even without a call");
        assert!(
            errors
                .errors
                .iter()
                .any(|e| e.message().contains("OrderableIfRequiredBy(")),
            "{errors:?}"
        );
    }
    let renamed = "forall (C <: _ |=> Int) C => Int requires forall (source: C) OrderableIfRequiredBy(Keys(source), Write(*))";
    let code = indoc::formatdoc! {"
        {code}
        pub renamed: {renamed} = checked
    "};
    for name in ["counted", "checked", "renamed"] {
        check_scalar(
            &format!("{code}{name}(box(map([2: 20, 1: 10])))"),
            Value::int(2),
        );
        check_compile_error(
            &format!("{code}{name}(box(map([(a=1): 10, (a=2): 20])))"),
            "runs a loop in its source's position order",
        );
    }
}

#[test]
fn an_appending_callback_needs_no_ordered_positions() {
    check_scalar(
        indoc! {"
        out: Feed(_)
        def each(f, xs):
            for x in xs:
                f(x)
            0
        def push(x: Int):
            out << x
        each(push, [1, 2] ++ [3])
        sum(out)
    "},
        Value::int(6),
    );
}

#[test]
fn callback_ordering_is_checked_through_forwarding_and_per_use() {
    check_scalar(
        indoc! {"
        out: Feed(_)
        def each(f, xs):
            for x in xs:
                f(x)
            0
        def forward(f, xs):
            each(f, xs)
        def fail(x: Int) => Int:
            raise x
        def push(x: Int):
            out << x
        first = try:
                    forward(fail, [3, 2, 1])
                except Int as e:
                    e
        forward(push, [1, 2] ++ [3])
        sum(out) + first
    "},
        Value::int(9),
    );
}

#[test]
fn a_callback_uses_the_declared_order_of_map_keys() {
    let code = indoc! {"
        def each(f, xs):
            for x in xs:
                f(x)
            0
        pub def each_map(K, xs: Map(K, Int)) requires Orderable(K, K):
            def fail(x: Int) => Int:
                raise x
            try:
                each(fail, xs)
            except Int as e:
                e
    "};
    check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
}

#[test]
fn a_caught_callback_retains_the_inner_loop_requirement() {
    check_compile_error(
        indoc! {"
            def each(f, xs):
                for x in xs:
                    f(x)
                0
            def handled(f, xs):
                try:
                    each(f, xs)
                except Int as e:
                    e
            def fail(x: Int) => Int:
                raise x
            handled(fail, [1] ++ [2])
        "},
        "this call runs a loop in its source's position order",
    );
}

#[test]
fn catching_between_loops_keeps_the_outer_loop_unordered() {
    let code = indoc! {"
            out: Feed(_)
            def each(f, xs):
                for x in xs:
                    f(x)
                0
            def fail(x: Int) => Int:
                raise x
            for x in [1] ++ [2]:
                result = try:
                            each(fail, [3, 4])
                         except Int as e:
                            e
                out << result + x
        "};
    check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
}

#[test]
fn an_inferred_callback_contract_retains_orderable_if_required_by() {
    let code = indoc! {"
        pub def each(f, xs):
            for x in xs:
                f(x)
            0
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert_eq!(
        interface.matches("OrderableIfRequiredBy(").count(),
        1,
        "{interface}"
    );
    assert!(interface.contains("forall (c: r::Elements)"), "{interface}");
    assert!(interface.contains("Elements <: _ |=> "), "{interface}");
    assert!(!interface.contains("FunctionKind("), "{interface}");
    assert!(!interface.contains(": Capabilities at"), "{interface}");
    assert!(!interface.contains("?"), "{interface}");
}

#[test]
fn an_ordering_requirement_can_depend_on_a_joined_callback() {
    let library = indoc! {"
        def pure(y: Int) => Int:
            0
        pub def each(f, xs, enabled: Bool):
            act = f if enabled else pure
            for x in xs:
                act(x)
            0
    "};
    let caller = indoc! {"
        import library
        def fail(x: Int) => Int:
            raise x
        try:
            library::each(fail, [1] ++ [2], True)
        except Int as e:
            e
    "};
    super::modules::assert_refused(
        &program(caller, &[("library", library)]),
        "this call runs a loop in its source's position order",
    );
}

#[test]
fn a_written_callback_contract_states_orderable_if_required_by() {
    let code = indoc! {"
        pub def each(P, T, E <: Effect, f: (T => Int causes E), xs: P |=> T) requires only OrderableIfRequiredBy(P, E) causes E:
            for x in xs:
                f(x)
            0
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(interface.contains("OrderableIfRequiredBy("), "{interface}");
}

#[rstest]
#[case::ordered("Box(Array(2, Int))", "fail", true)]
#[case::unordered_but_pure("Box(FullMap({key: Int}, Int))", "pure", true)]
#[case::unordered_and_effectful("Box(FullMap({key: Int}, Int))", "fail", false)]
#[case::one_unordered_alternative("Box(Array(2, Int) | FullMap({key: Int}, Int))", "fail", false)]
fn a_quantified_ordering_requirement_checks_the_keys_of_its_collection(
    #[case] collections: &str,
    #[case] callback: &str,
    #[case] accepted: bool,
) {
    let library = format!(
        "pub def apply(E <: Effect, f: (Int => Int causes E)) => Int requires \
         forall (c: {collections}) OrderableIfRequiredBy(Keys(c), E) causes E:\n    f(1)\n"
    );
    let caller = if callback == "pure" {
        "import library\ndef pure(x: Int) => Int:\n    x\nlibrary::apply(pure)\n"
    } else {
        "import library\ndef fail(x: Int) => Int:\n    raise x\n\
         try:\n    library::apply(fail)\nexcept Int as e:\n    e\n"
    };
    let program = program(caller, &[("library", &library)]);
    if accepted {
        check_program_scalar(&program, Value::int(1));
    } else {
        super::modules::assert_refused(&program, "which have no order");
    }
}

#[rstest]
#[case::nominal_ordered("Bag::new(box([1, 2]))", true)]
#[case::structural_unordered("box(map([(key=1): 1, (key=2): 2]))", false)]
fn a_quantified_ordering_requirement_reads_an_iterable_member(
    #[case] source: &str,
    #[case] accepted: bool,
) {
    let library = indoc! {"
        pub def apply(C, E <: Effect, f: (Int => Int causes E), xs: C) => Int requires r: Iterable(C), forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), E) causes E:
            f(1)
    "};
    let caller = format!(
        "{}\n{}",
        indoc! {"
            import library
            type Bag = Box(Array(2, Int))
            instance Iterable(Bag):
                Elements = Box(Array(2, Int))
                def elements(b):
                    b.extract()
            def fail(x: Int) => Int:
                raise x
        "},
        format_args!("try:\n    library::apply(fail, {source})\nexcept Int as e:\n    e\n")
    );
    let program = program(&caller, &[("library", library)]);
    if accepted {
        check_program_scalar(&program, Value::int(1));
    } else {
        super::modules::assert_refused(&program, "which have no order");
    }
}

#[rstest]
#[case::ordered("Array(2, Int)", "fail", true)]
#[case::unordered_but_pure("FullMap({key: Int}, Int)", "pure", true)]
#[case::unordered_and_effectful("FullMap({key: Int}, Int)", "fail", false)]
fn a_nested_ordering_requirement_reads_the_outer_iterable_member(
    #[case] group: &str,
    #[case] callback: &str,
    #[case] accepted: bool,
) {
    let library = indoc! {"
        pub def apply(C, E: Int => Effect, f: ((x: Int) => Int causes E(x)), xss: C) => Int requires r: Iterable(C), forall (G: Codomain(r::Elements)) (s: Iterable(G), forall (c: s::Elements) OrderableIfRequiredBy(Keys(c), E(_))) causes E(1):
            f(1)
    "};
    let caller = indoc::formatdoc! {"
        import library
        def pure(x: Int) => Int:
            x
        def fail(x: Int) => Int:
            raise x
        pub def caller(groups: Box(Array(1, Box({group})))) => Int:
            library::apply({callback}, groups)
    "};
    let program = program(&caller, &[("library", library)]);
    if accepted {
        check_program(&mut GlobalContext::default(), &program)
            .unwrap_or_else(|errors| panic!("{errors:?}"));
    } else {
        let errors = check_program(&mut GlobalContext::default(), &program)
            .expect_err("an effectful callback needs ordered positions");
        assert!(
            format!("{errors:?}").contains("which have no order"),
            "{errors:?}"
        );
    }
}

#[test]
fn an_exact_callback_contract_must_retain_its_ordering_requirement() {
    let code = indoc! {"
        pub def each(P, T, E <: Effect, f: (T => Int causes E), xs: P |=> T) requires nothing causes E:
            for x in xs:
                f(x)
            0
    "};
    let errors = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .expect_err("an exact contract must retain its conditional requirement");
    assert!(
        format!("{errors:?}").contains("OrderableIfRequiredBy("),
        "{errors:?}"
    );
}

#[rstest]
#[case::source_collection("r::Elements", true)]
#[case::unrelated_collection("Box(Array(2, Int))", false)]
fn a_collection_key_requirement_can_annotate_the_loop_that_reads_them(
    #[case] collection: &str,
    #[case] accepted: bool,
) {
    let code = indoc! {"
        pub def each(C, E <: Effect, f: (Int => Int causes E), xs: C) => Int requires only r: Iterable(C), r::Elements <: _ |=> Int, forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), E) causes E:
            for x in xs:
                f(x)
            0
    "}.replace("(c: r::Elements)", &format!("(c: {collection})"));
    let checked = check_program(&mut GlobalContext::default(), &program(&code, &[]));
    if accepted {
        checked.unwrap_or_else(|errors| panic!("{errors:?}"));
    } else {
        let errors = checked.expect_err("an unrelated collection does not cover the loop");
        assert!(
            format!("{errors:?}").contains("does not list"),
            "{errors:?}"
        );
    }
}

#[rstest]
#[case::constant("0")]
#[case::loop_element("x")]
fn importing_a_callback_function_preserves_its_ordering_requirement(#[case] argument: &str) {
    let library = indoc! {"
        pub def each(f, xs):
            for x in xs:
                f(ARGUMENT)
            0
    "}
    .replace("ARGUMENT", argument);
    let caller = indoc! {"
        import library
        def fail(x: Int) => Int:
            raise x
        try:
            library::each(fail, [1] ++ [2])
        except Int as e:
            e
    "};
    super::modules::assert_refused(
        &program(caller, &[("library", &library)]),
        "this call runs a loop in its source's position order",
    );
}

#[rstest]
#[case::matching_domains("Int", true)]
#[case::wrong_quantified_domain("String", false)]
fn a_quantified_ordering_condition_uses_its_binders_in_both_operands(
    #[case] domain: &str,
    #[case] accepted: bool,
) {
    let source = indoc! {"
        pub def invoke(E: Int => Effect, f: ((k: Int) => Int causes E(k)), arg: Int) => Int requires forall (lo: Int, key: DOMAIN) OrderableIfRequiredBy({Int where _ >= lo}, E(key), E(arg)) causes E(0):
            f(0)
    "}
    .replace("DOMAIN", domain);
    let program = program(&source, &[]);
    let result = check_program(&mut GlobalContext::default(), &program);
    if accepted {
        let interface = result.unwrap_or_else(|errors| panic!("{errors:?}"));
        assert!(
            interface.contains("E(key)") && interface.contains("E(arg)"),
            "{interface}"
        );
        assert!(!interface.contains("E(_)"), "{interface}");
    } else {
        let errors = result.expect_err("an ordering effect has a wrong family argument");
        assert!(
            format!("{errors:?}").contains("argument of the clause family `E`"),
            "{errors:?}"
        );
    }
}

/// A loop's printed ordering contract, written back as an annotation of its function, is
/// accepted: the positions it requires to be orderable are its source's domain.
#[rstest]
#[case::a_callback_in_a_loop(
    "each",
    indoc! {"
        pub def each(f, xs):
            for x in xs:
                f(x)
            0
    "}
)]
#[case::a_callback_at_a_constant(
    "each",
    indoc! {"
        pub def each(f, xs):
            for x in xs:
                f(0)
            0
    "}
)]
#[case::a_writer_in_a_loop(
    "counted",
    indoc! {"
        def inc(x: Mut(Int)):
            x += 1
        pub def counted(xs):
            c := 0
            for x in xs:
                inc(&c)
            c
    "}
)]
fn a_printed_ordering_contract_can_annotate_its_definition(
    #[case] name: &str,
    #[case] definition: &str,
) {
    let interface = check_program(&mut GlobalContext::default(), &program(definition, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    let signature = interface
        .lines()
        .find_map(|line| line.strip_prefix(&format!("pub {name}: ")))
        .map(|line| {
            line.split_once("  # ")
                .map_or(line, |(signature, _)| signature)
        })
        .unwrap_or_else(|| panic!("{interface}"));
    let implementation = definition.replace(&format!("pub def {name}"), &format!("def {name}"));
    let code = format!("{implementation}\npub checked: {signature} = {name}\n");
    let checked = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}\n{interface}"));
    let exported = checked
        .lines()
        .find_map(|line| line.strip_prefix("pub checked: "))
        .expect("the checked alias has a contract");
    assert_eq!(exported, signature);
}

#[rstest]
#[case::integer_keys("box(map([2: 20, 1: 10]))")]
#[case::string_keys(r#"box(map(["b": 20, "a": 10]))"#)]
fn a_callback_requirement_accepts_orderable_map_keys(#[case] source: &str) {
    let code = indoc! {"
        def each(f, xs):
            for x in xs:
                f(x)
            0
        def fail(x: Int) => Int:
            raise x
        try:
            each(fail, SOURCE)
        except Int as e:
            e
    "}
    .replace("SOURCE", source);
    check_scalar(&code, Value::int(10));
}

#[test]
fn orderable_positions_discharge_a_conditional_requirement_in_an_exact_contract() {
    let code = indoc! {"
        pub def each(E <: Effect, f: (Int => Int causes E), xs: List(Int)) requires nothing causes E:
            for x in xs:
                f(x)
            0
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(!interface.contains("OrderableIfRequiredBy("), "{interface}");
}

#[test]
fn excluding_ordering_effects_discharges_a_conditional_requirement() {
    let code = indoc! {"
        pub def each(P, T, E <: Effect except (Write(*), Raise(*)), f: (T => Int causes E), xs: P |=> T) requires nothing causes E:
            for x in xs:
                f(x)
            0
    "};
    let interface = check_program(&mut GlobalContext::default(), &program(code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(!interface.contains("OrderableIfRequiredBy("), "{interface}");
}

#[test]
fn an_external_write_orders_each_enclosing_callback_loop() {
    check_compile_error(
        indoc! {"
            def each(f, xs):
                for x in xs:
                    f(x)
                0
            def outer(f, xs, ys):
                for x in xs:
                    each(f, ys)
                0
            def write(x: Int) => Int causes Write(*):
                x
            outer(write, [1] ++ [2], [3, 4])
        "},
        "this call runs a loop in its source's position order",
    );
}

#[test]
fn evaluating_an_inner_source_can_order_the_outer_loop() {
    check_compile_error(
        indoc! {"
            out: Feed(_)
            def source(x: Int) causes Raise(Int):
                [3] ++ [4]
            def outer(xs):
                for x in xs:
                    for y in source(x):
                        out << y
                0
            try:
                outer([1] ++ [2])
            except Int as e:
                e
        "},
        "this call runs a loop in its source's position order",
    );
}

#[rstest]
#[case::declaration(indoc! {"
    trait OrderableIfRequiredBy(P, E):
        def order(x: P) => P
"}, "requirement")]
#[case::instance(indoc! {"
    instance OrderableIfRequiredBy(Int, Int):
        def order(x):
            x
"}, "names no trait")]
#[case::summon("summon(OrderableIfRequiredBy(Int, Int))::order(1)", "is not a trait")]
fn conditional_ordering_has_no_user_instances(#[case] code: &str, #[case] expected: &str) {
    check_compile_error(code, expected);
}

#[rstest]
#[case::ordered("UInt", false)]
#[case::unordered("{k: Int}", true)]
fn a_written_ordering_requirement_is_checked_at_each_use(
    #[case] positions: &str,
    #[case] refused: bool,
) {
    let definition = indoc! {"
        def each(P, T, E <: Effect, f: (T => Int causes E), xs: P |=> T) requires only OrderableIfRequiredBy(P, E) causes E:
            for x in xs:
                f(x)
            0
        def fail(x: Int) => Int:
            raise x
    "};
    let caller = indoc! {"
        pub def caller(values: POSITIONS |=> Int) => Int:
            try:
                each(fail, values)
            except Int as e:
                e
    "}
    .replace("POSITIONS", positions);
    let code = format!("{definition}\n{caller}");
    let result = check_program(&mut GlobalContext::default(), &program(&code, &[]));
    if refused {
        result.expect_err("a raising callback requires orderable positions");
        // Once, at the call: the use's copies of the loop's requirement and of the written one
        // both fail there.
        let errors = super::modules::compile_errors(&program(&format!("{code}0\n"), &[]));
        assert_eq!(super::modules::report_count(&errors), 1, "{errors}");
        assert!(
            errors.contains("this call runs a loop in its source's position order")
                && errors.contains("each(fail, values)")
                && !errors.contains("for x in xs"),
            "{errors}"
        );
    } else {
        result.unwrap_or_else(|errors| panic!("{errors:?}"));
    }
}

#[rstest]
#[case::element(indoc! {"
        pub def nested(f, xss):
            for xs in xss:
                for x in xs:
                    f(x)
            0
    "}, 1)]
#[case::constant(indoc! {"
        pub def nested(f, xss):
            for xs in xss:
                for x in xs:
                    f(0)
            0
    "}, 1)]
#[case::three_loops(indoc! {"
        pub def nested(f, xsss):
            for xss in xsss:
                for xs in xss:
                    for x in xs:
                        f(x)
            0
    "}, 2)]
fn a_printed_nested_callback_contract_can_annotate_its_definition(
    #[case] definition: &str,
    #[case] nested_ranges: usize,
) {
    let interface = check_program(&mut GlobalContext::default(), &program(definition, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(!interface.contains('?'), "{interface}");
    let signature = interface
        .lines()
        .find_map(|line| line.strip_prefix("pub nested: "))
        .expect("the public member has a contract");
    assert!(signature.contains("Codomain(r::Elements)"), "{interface}");
    assert_eq!(
        signature.matches("Codomain(").count(),
        nested_ranges,
        "{interface}"
    );
    assert!(
        signature.contains("forall (c: r1::Elements)"),
        "{interface}"
    );
    let implementation = definition.replace("pub def nested", "def nested");
    let code = format!("{implementation}\npub checked: {signature} = nested\n");
    let checked = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .unwrap_or_else(|errors| panic!("{errors:?}\n{interface}"));
    let exported = checked
        .lines()
        .find_map(|line| line.strip_prefix("pub checked: "))
        .expect("the checked alias has a contract");
    assert_eq!(exported, signature);

    let wrong_range = signature.replace("forall (c: r1::Elements)", "forall (c: r::Elements)");
    let code = format!("{implementation}\npub checked: {wrong_range} = nested\n");
    let errors = check_program(&mut GlobalContext::default(), &program(&code, &[]))
        .expect_err("an order requirement on the outer collection cannot cover the inner one");
    assert!(format!("{errors:?}").contains("OrderableIfRequiredBy("));
}

#[rstest]
#[case::ordered(true, "[[1, 2]]", Some(1))]
#[case::unordered_pure(false, "[map([(key=1): 1])]", Some(0))]
#[case::unordered_effectful(true, "[map([(key=1): 1])]", None)]
fn a_written_nested_callback_contract_is_checked_in_its_body_and_at_calls(
    #[case] raises: bool,
    #[case] source: &str,
    #[case] result: Option<i64>,
) {
    let callback = if raises { "raise x" } else { "x" };
    let call = format!("nested(callback, {source})");
    let run = if raises {
        format!("try:\n    {call}\nexcept Int as e:\n    e")
    } else {
        call
    };
    let code = indoc::formatdoc! {"
        def nested(C, A, R: A => Context, E: A => Effect, f: ((x: A) => _ requires R(x) causes E(x)), xss: C) => Int requires r: Iterable(C), forall (G: Codomain(r::Elements)) (s: Iterable(G), s::Elements <: _ |=> A, forall (c: s::Elements) OrderableIfRequiredBy(Keys(c), E(_))), forall (c: r::Elements) OrderableIfRequiredBy(Keys(c), E(_)), R(_) causes E(_):
            for xs in xss:
                for x in xs:
                    f(x)
            0
        def callback(x: Int) => Int:
            {callback}
        {run}
    "};
    if let Some(result) = result {
        check_scalar(&code, Value::int(result));
    } else {
        super::modules::assert_refused(&program(&code, &[]), "which have no order");
    }
}
