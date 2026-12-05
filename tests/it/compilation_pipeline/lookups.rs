use indoc::indoc;

use super::helpers::{check_compile_error, check_scalar};

use cambra::interpreter::Value;

/// `int_to_uint`'s result is refined by `int_eq_uint` to equal its argument, so the solver
/// proves two conversions of one `Int` equal. CHL has no `UInt` literal, so the bound is a name.
#[test]
fn int_to_uint_result_equals_its_argument() {
    check_scalar(
        indoc! {r#"
z = int_to_uint(1)
y: {UInt where _ == z} = int_to_uint(1)
y == z
        "#},
        Value::Bool(true),
    )
}

#[test]
fn int_to_uint_of_a_different_int_is_not_equal() {
    check_compile_error(
        indoc! {r#"
z = int_to_uint(1)
y: {UInt where _ == z} = int_to_uint(2)
y
        "#},
        "Annotation mismatch",
    )
}

#[test]
fn int_to_uint_takes_an_int() {
    check_compile_error("int_to_uint(\"one\")", "Type mismatch")
}

#[test]
fn int_to_uint_takes_one_argument() {
    check_compile_error(
        "int_to_uint(1, 2)",
        "`int_to_uint` takes exactly one argument",
    )
}

/// No `UInt` equals a negative `Int`, so the conversion stops execution rather than produce a
/// value its refinement does not admit.
#[test]
#[should_panic(expected = "int_to_uint applied to the negative Int -1")]
fn int_to_uint_of_a_negative_int_panics() {
    check_scalar("int_to_uint(0 - 1)", Value::UInt(0))
}

/// No `UInt` equals an `Int` above `u64::MAX` either.
#[test]
#[should_panic(expected = "int_to_uint applied to the Int 18446744073709551616, above u64::MAX")]
fn int_to_uint_past_the_largest_uint_panics() {
    check_scalar("int_to_uint(2 ** 64)", Value::UInt(0))
}

/// A checked lookup's key is bounded by the range's base, `UInt`, so a key inside the range
/// answers `some`.
#[test]
fn list_lookup_checked_some() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(1)] == Option::some(2)
        "#},
        Value::Bool(true),
    )
}

/// A key outside the range types as a `UInt` and answers `none`.
#[test]
fn list_lookup_checked_negative() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(3)] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement entails the bound `__elem < 3`, so `{UInt | …} <: 0..3` holds.
#[test]
fn list_lookup_proven() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(1)]! == 2
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement refutes the bound, so the proven lookup is rejected. The key's type
/// is `int_to_uint`'s result at the argument `5`.
#[test]
fn list_lookup_rejected() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[int_to_uint(5)]! == 2
        "#},
        "Type mismatch for this call: expected {UInt where _ < 3}, found {UInt where 5 == _}",
    )
}

#[test]
fn deferred_checked_lookup_at_an_unannotated_collection_parameter() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(c, k):
                c[k]
            out = test_sink()
            out << (lookup([1, 2], int_to_uint(1)) == Option::some(2))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_matches_on_a_parameter_map() {
    super::helpers::check_sink(
        indoc! {r#"
            def look(m, k):
                match m[k]:
                    case Option::some(v): v
                    case Option::none: 0
            out = test_sink()
            out << look(map(["a": 1]), "a")
        "#},
        "[(): 1]",
    );
}

#[test]
fn deferred_checked_lookup_does_not_pin_a_later_write() {
    super::helpers::check_sink(
        indoc! {r#"
            xs := [1]
            old = xs[int_to_uint(0)]
            xs := [2]
            out = test_sink()
            out << old.unwrap_or(0) + xs[int_to_uint(0)].unwrap_or(0)
        "#},
        "[(): 3]",
    );
}

#[test]
fn deferred_checked_lookup_into_an_abstract_map() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(m: Map(Int, Int)):
                m[1]
            out = test_sink()
            out << (lookup(box(map([1: 10]))) == Option::some(10))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_rejects_a_wider_record_key() {
    check_compile_error(
        indoc! {r#"
            m = map([(x=1, y=2): 10])
            m[(x=1, y=2, z=3)]
        "#},
        "No Equatable instance",
    );
}

#[test]
fn deferred_checked_lookup_into_an_abstract_list() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(xs: List(Int)):
                xs[int_to_uint(1)]
            out = test_sink()
            out << (lookup(box([1, 2])) == Option::some(2))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_into_an_abstract_record_keyed_map() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(m: Map({x: Int, y: Int}, Int)):
                m[(x=1, y=2)]
            out = test_sink()
            out << (lookup(box(map([(x=1, y=2): 10]))) == Option::some(10))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_rejects_a_wider_abstract_map_key() {
    check_compile_error(
        indoc! {r#"
            def lookup(m: Map({x: Int, y: Int}, Int)):
                m[(x=1, y=2, z=3)]
            lookup(box(map([(x=1, y=2): 10])))
        "#},
        "No Equatable instance",
    );
}

#[test]
fn deferred_checked_lookup_into_a_bounded_map_parameter() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(m <: Map(Int, Int)):
                m[1]
            out = test_sink()
            out << (lookup(box(map([1: 10]))) == Option::some(10))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_through_a_nominal_instance() {
    super::helpers::check_sink(
        indoc! {r#"
            type Wrapped = List(Int)
            instance Indexable(Wrapped):
                Values = List(Int)
                def values(c):
                    c.extract()
            out = test_sink()
            w = Wrapped::new(box([4, 5]))
            out << (w[int_to_uint(1)] == Option::some(5))
        "#},
        "[(): true]",
    );
}

/// Not compiled yet: a proven lookup through a nominal type's `Indexable` instance. The proven
/// lookup applies the collection itself at the key and reads no `Values` (`lower_subscript`).
/// The answer is 5.
#[test]
fn a_proven_lookup_through_a_nominal_instance_does_not_compile_yet() {
    check_compile_error(
        indoc! {r#"
            type Pair = Array(2, Int)
            instance Indexable(Pair):
                Values = Array(2, Int)
                def values(c):
                    c.extract()
            w = Pair::new([4, 5])
            w[int_to_uint(1)]!
        "#},
        "Expected a function, found Pair",
    );
}

#[test]
fn deferred_checked_lookup_into_same_comparison_type_alternatives() {
    super::helpers::check_sink(
        indoc! {r#"
            def lookup(c: Bool):
                m = box(map([(x=1): 10])) if c else box(map([(x=2): 20]))
                m[(x=1)]
            out = test_sink()
            out << (lookup(True) == Option::some(10))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_does_not_join_alternative_key_shapes() {
    check_compile_error(
        indoc! {r#"
            def lookup(c: Bool):
                m = box(map([(x=1): 10])) if c else box(map([(x=1, y=2): 20]))
                m[(x=1)]
            lookup(True)
        "#},
        "No Equatable instance",
    );
}

/// An arbitrary Collection does not promise that its positions can be compared to a key.
#[test]
fn deferred_checked_lookup_requires_comparable_positions() {
    check_compile_error(
        indoc! {r#"
            def lookup(c: Collection(Int)):
                c[int_to_uint(0)]
            lookup(box([1, 2]))
        "#},
        "Cannot look up a key in Collection(Int): its positions are not known to be comparable \
         with a key",
    );
}

/// A concatenation's positions are tagged with the part they come from, so no key compares with
/// them.
#[test]
fn deferred_checked_lookup_rejects_concatenated_collections() {
    check_compile_error(
        indoc! {r#"
            c = [1, 2] ++ [3, 4]
            c[int_to_uint(0)]
        "#},
        "Cannot look up a key in a concatenation: its positions are tagged with the part they \
         come from, so no key compares with them",
    );
}

/// A proven lookup can still return a collection without constructing Option(Collection).
#[test]
fn proven_lookup_can_return_a_collection() {
    super::helpers::check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << xss[int_to_uint(1)]![int_to_uint(0)]!
        "#},
        "[(): 3]",
    );
}

/// A proven lookup in a function body, of a list the body binds.
#[test]
fn a_proven_lookup_in_a_function() {
    check_scalar(
        indoc! {r#"
            def go():
                r = [4, 5]
                r[int_to_uint(0)]! * 10 + r[int_to_uint(1)]!
            go()
        "#},
        Value::int(45),
    );
}

/// The lookup operator carries one scalar column as its `some` payload, so a checked lookup
/// whose value holds a collection is refused by inference, under `cambra check` as well.
#[rstest::rstest]
#[case::nested_lists(
    indoc! {r#"
        xss = [[1, 2], [3, 4]]
        xss[int_to_uint(1)]
    "#},
    "Array(2, Int)"
)]
#[case::boxed_values(
    indoc! {r#"
        m = map([1: box([1, 2])])
        m[2] == Option::some(box([1, 2]))
    "#},
    "Box(Array(2, Int))"
)]
fn a_checked_lookup_with_collection_values_is_not_converted(
    #[case] code: &str,
    #[case] value: &str,
) {
    check_compile_error(
        code,
        &format!(
            "a checked lookup whose value has type `{value}`, which holds a collection, is not \
             compiled yet"
        ),
    );
}

#[rstest::rstest]
#[case::same_values("[1, 2] == [1, 2]", true)]
#[case::different_values("[1, 2] == [1, 3]", false)]
#[case::different_domains("[1] != [1, 2]", true)]
#[case::maps("map([1: 10, 2: 20]) == map([2: 20, 1: 10])", true)]
#[case::different_map_keys("map([1: 10, 2: 20]) == map([2: 10, 3: 20])", false)]
#[case::nested("[[1, 2], [3, 4]] == [[1, 2], [3, 4]]", true)]
#[case::nested_mismatch("[[1, 2], [3, 4]] != [[1, 2], [3, 5]]", true)]
#[case::record("(a=1, b=[2, 3]) == (a=1, b=[2, 3])", true)]
#[case::boxed("box([1, 2]) == box([1, 2])", true)]
#[case::mixed("box([1, 2]) == [1, 2]", true)]
#[case::generic(indoc! {r#"
    def eq(a, b):
        a == b
    eq([1, 2], [1, 2])
"#}, true)]
#[case::abstract_list(indoc! {r#"
    def eq(a: List(Int), b: List(Int)):
        a == b
    eq(box([1, 2]), box([1, 2]))
"#}, true)]
#[case::options("Option::some(box([1, 2])) == Option::some(box([1, 2]))", true)]
#[case::streamed_options("Option::some([1, 2]) == Option::some([1, 2])", true)]
fn collection_equality_runtime(#[case] code: &str, #[case] expected: bool) {
    check_scalar(code, Value::Bool(expected));
}

#[rstest::rstest]
#[case::explicit_collection_requirement(indoc! {r#"
    def equal(T, U, a: List(T), b: List(U)) => Bool requires Equatable(List(T), List(U)):
        a == b
    equal(box([1, 2]), box([1, 2]))
"#})]
#[case::explicit_collection_parameter_requirement(indoc! {r#"
    def equal(T, U, a: List(T), b: U) => Bool requires Equatable(List(T), U):
        a == b
    equal(box([1, 2]), box([1, 2]))
"#})]
#[case::collection_as_map_key(indoc! {r#"
    xs = box([1, 2])
    m = map([xs: 10, box([3, 4]): 20])
    m[box([1, 2])] == Option::some(10)
"#})]
#[case::collection_key_stream(indoc! {r#"
    m = map([box([1, 2]): 10, box([3, 4]): 20])
    sum([m[k].unwrap_or(0) for k in [box([3, 4]), box([1, 2])]]) == 30
"#})]
#[case::collection_as_set_key(indoc! {r#"
    xs = [box([1, 2]), box([1, 2]), box([2, 3])]
    sum([1 for x in set(xs)]) == 2
"#})]
#[case::collection_values_per_row(indoc! {r#"
    sum([1 for row in [[1, 2], [1, 3], [1, 2]] if row == [1, 2]]) == 2
"#})]
#[case::map_literal_argument_matched_in_a_payload(indoc! {r#"
    def f(m):
        match Option::some(m):
            case Option::some(v): v
            case Option::none: m
    f(map([1: 10])) == map([1: 10])
"#})]
#[case::set_literal_argument_matched_in_a_payload(indoc! {r#"
    def f(m):
        match Option::some(m):
            case Option::some(v): v
            case Option::none: m
    f(set([1, 2])) == set([2, 1])
"#})]
#[case::an_option_of_a_list_written_as_a_type(indoc! {r#"
    def f(x: Option(List(Int))) => Bool:
        x.is_none()
    not f(Option::some(box([1, 2])))
"#})]
#[case::an_option_of_a_map_written_as_a_type(indoc! {r#"
    def f(x: Option(Map(Int, Int))) => Bool:
        x.is_none()
    not f(Option::some(box(map([1: 2]))))
"#})]
#[case::an_option_of_a_tuple_written_as_a_type(indoc! {r#"
    def f(x: Option({Int, Int})) => Bool:
        x.is_none()
    not f(Option::some((1, 2)))
"#})]
#[case::a_type_requiring_equality_of_a_list(indoc! {r#"
    type P(T) requires Equatable(T, T) = T
    def f(x: P(List(Int))) => Int:
        1
    f(P::new(box([1, 2]))) == 1
"#})]
fn collection_equality_additional_uses(#[case] code: &str) {
    check_scalar(code, Value::Bool(true));
}

/// Two `Option`s holding a map a function received compare by their entries, whether the map is
/// a literal argument, a let-bound map, or a boxed one.
#[rstest::rstest]
#[case::literal_argument("wrap(map([1: 10])) == wrap(map([1: 10]))")]
#[case::let_bound(indoc! {r#"
    a = map([1: 10])
    wrap(a) == wrap(a)
"#})]
#[case::boxed(indoc! {r#"
    a = box(map([1: 10]))
    wrap(a) == wrap(a)
"#})]
#[ignore = "aborts the test binary: `==`'s Equatable obligation carries the map's key-membership \
            refinement, which names the A-normalization temp of `wrap`'s argument, onto a \
            variable outside that temp's scope"]
fn options_of_a_map_argument_compare_by_entries(#[case] comparison: &str) {
    let wrap = indoc! {r#"
        def wrap(m):
            Option::some(m)
    "#};
    check_scalar(&format!("{wrap}{comparison}"), Value::Bool(true));
}

#[rstest::rstest]
#[case::singleton("box(map([box([1,2]): 10]))[box([1,2])].unwrap_or(0)", 10)]
#[case::different_lengths(
    "box(map([box([1]): 10, box([1,2]): 20]))[box([1,2])].unwrap_or(0)",
    20
)]
fn a_boxed_map_can_use_boxed_collections_as_keys(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// An `Option` holding a collection compared with `Option::none`.
///
/// No value reaches the payload of `Option::none`, so it takes the type of its position, which the
/// instance for `Option` compares with the other payload: the collection
/// (`src/ccl/design/type-inference.md`, "The type of a position"). The cases reach that position
/// through a binding, an annotation and a function's parameter.
#[rstest::rstest]
#[case::boxed_list("Option::some(box([1, 2])) == Option::none")]
#[case::list("Option::some([1, 2]) == Option::none")]
#[case::bound(indoc! {r#"
    x = Option::none
    y = Option::some(box([1, 2]))
    x == y
"#})]
#[case::annotated(indoc! {r#"
    x: Option(List(Int)) = Option::some(box([1, 2]))
    x == Option::none
"#})]
#[case::annotated_parameter(indoc! {r#"
    def f(o: Option(List(Int))) => Bool:
        o == Option::none
    f(Option::some(box([1, 2])))
"#})]
#[case::parameter(indoc! {r#"
    def f(o) => Bool:
        o == Option::none
    f(Option::some(box([1, 2])))
"#})]
#[case::payload_parameter(indoc! {r#"
    def f(o: List(Int)) => Bool:
        Option::some(o) == Option::none
    f(box([1, 2]))
"#})]
fn an_option_of_a_collection_compared_with_none(#[case] code: &str) {
    check_scalar(code, Value::Bool(false));
}

/// An `Option` holding a map compared with `Option::none`. Inference reads a capability variable
/// outside the run that minted it, and the assertion in `own_capability` panics while panicking,
/// which aborts the process.
#[test]
#[ignore = "aborts the test binary: a capability variable is read outside the run that minted it"]
fn an_option_of_a_map_compared_with_none() {
    check_scalar(
        "Option::some(map([1: 2])) == Option::none",
        Value::Bool(false),
    );
}

/// A conditional choosing between maps keyed by boxed lists is a sum whose candidates are
/// themselves refined sums: the key type of `map([box([1]): 10])` is one.
///
/// Inference accepts both reads. Realizing the conditional erases every determined `box` in an
/// arm, the keys' boxes included, while the leg keeps the site's joined key type, so the planned
/// tree fails its check. A conditional whose arms hold boxed lists as values fails the same way:
/// `if c: box([box([1])]) else: box([box([1, 2]), box([3])])`.
#[rstest::rstest]
#[case::looked_up("pick(1 == 2)[box([1, 2])].unwrap_or(0) == 20")]
#[case::iterated("sum([1 for kv in pick(1 == 2)]) == 2")]
#[should_panic(expected = "a plain collection reached a sum")]
fn a_conditional_choosing_maps_keyed_by_boxed_lists(#[case] read: &str) {
    let pick = indoc! {r#"
        def pick(c: Bool):
            if c:
                box(map([box([1]): 10]))
            else:
                box(map([box([1, 2]): 20, box([3]): 30]))
    "#};
    check_scalar(&format!("{pick}{read}"), Value::Bool(true));
}
