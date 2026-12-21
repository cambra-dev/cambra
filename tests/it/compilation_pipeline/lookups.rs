use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use super::helpers::{check_compile_error, check_scalar, check_sink};

use cambra::interpreter::Value;

/// A checked lookup's key is bounded by the range's base, `Int`, so a key inside the range
/// answers `some`.
#[test]
fn list_lookup_checked_some() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[1] == Option::some(2)
        "#},
        Value::Bool(true),
    )
}

/// A key past the range is an `Int` and answers `none`.
#[test]
fn list_lookup_checked_past_the_end() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[3] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// A negative key indexes no list, so it answers `none`.
#[test]
fn list_lookup_checked_negative() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[0 - 1] == Option::none
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement entails the bound `0 <= __elem and __elem < 3`, so `{Int | …} <: 0..3`
/// holds.
#[test]
fn list_lookup_proven() {
    check_scalar(
        indoc! {r#"
xs = [1,2,3]
xs[1]! == 2
        "#},
        Value::Bool(true),
    )
}

/// The key's refinement refutes the bound, so the unwrap, which handles no `Option::none`, is
/// rejected.
#[test]
fn list_lookup_rejected() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[5]! == 2
        "#},
        "Type mismatch for a value read with no case for `Option::none`: expected {Int where _ >= \
         0 and _ < 3}, found {Int where _ == 5}",
    )
}

/// A negative key refutes the bound's lower half.
#[test]
fn list_lookup_rejected_negative() {
    check_compile_error(
        indoc! {r#"
xs = [1,2,3]
xs[0 - 1]! == 2
        "#},
        "Type mismatch for a value read with no case for `Option::none`: expected {Int where _ >= \
         0 and _ < 3}",
    )
}

#[test]
fn deferred_checked_lookup_at_an_unannotated_collection_parameter() {
    check_sink(
        indoc! {r#"
            def lookup(c, k):
                c[k]
            out = test_sink()
            out << (lookup([1, 2], 1) == Option::some(2))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_matches_on_a_parameter_map() {
    check_sink(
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
    check_sink(
        indoc! {r#"
            xs := [1]
            old = xs[0]
            xs := [2]
            out = test_sink()
            out << old.unwrap_or(0) + xs[0].unwrap_or(0)
        "#},
        "[(): 3]",
    );
}

#[test]
fn deferred_checked_lookup_into_an_abstract_map() {
    check_sink(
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
    check_sink(
        indoc! {r#"
            def lookup(xs: List(Int)):
                xs[1]
            out = test_sink()
            out << (lookup(box([1, 2])) == Option::some(2))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_into_an_abstract_record_keyed_map() {
    check_sink(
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
    check_sink(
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
    check_sink(
        indoc! {r#"
            type Wrapped = List(Int)
            instance Indexable(Wrapped):
                Values = List(Int)
                def values(c):
                    c.extract()
            out = test_sink()
            w = Wrapped::new(box([4, 5]))
            out << (w[1] == Option::some(5))
        "#},
        "[(): true]",
    );
}

/// A proven lookup through a nominal type's `Indexable` instance.
#[test]
fn a_proven_lookup_through_a_nominal_instance() {
    check_scalar(
        indoc! {r#"
            type Pair = Array(2, Int)
            instance Indexable(Pair):
                Values = Array(2, Int)
                def values(c):
                    c.extract()
            w = Pair::new([4, 5])
            w[1]!
        "#},
        Value::int(5),
    );
}

#[test]
fn deferred_checked_lookup_into_same_comparison_type_alternatives() {
    check_sink(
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
                c[0]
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
            c[0]
        "#},
        "Cannot look up a key in a concatenation: its positions are tagged with the part they \
         come from, so no key compares with them",
    );
}

/// A proven lookup can extract a collection from its option.
#[test]
fn proven_lookup_can_return_a_collection() {
    check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << xss[1]![0]!
        "#},
        "[(): 3]",
    );
}

/// A proven lookup in a function body, of a list the body binds or of its parameter.
#[rstest::rstest]
#[case::of_a_bound_list(indoc! {r#"
    def go():
        r = [4, 5]
        r[0]! * 10 + r[1]!
    go()
"#}, 45)]
#[case::of_a_parameter(indoc! {r#"
    def go(r):
        r[0]! * 10 + r[1]!
    go([4, 5])
"#}, 45)]
fn a_proven_lookup_in_a_function(#[case] program: &str, #[case] expected: i64) {
    check_scalar(program, Value::int(expected));
}

/// Ordinary unwrap preserves the collection domain under the next lookup's parameter.
#[test]
fn lookup_membership_nested_ordinary_unwrap() {
    check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << ((xss[1])![0])!
        "#},
        "[(): 3]",
    );
}

#[test]
fn checked_lookup_matches_a_collection_payload() {
    check_sink(
        indoc! {r#"
            def read(xs, key):
                match xs[key]:
                    case Option::some(values):
                        sum(values)
                    case Option::none:
                        -1

            xs = [[1, 2], [3, 4]]
            out = test_sink()
            out << [read(xs, k) for k in [1, 9, -1]]
        "#},
        "[(): [7, -1, -1]]",
    );
}

#[test]
fn checked_lookup_matches_a_record_with_a_collection_field() {
    check_sink(
        indoc! {r#"
            records = [(count=2, values=[1, 2, 3]), (count=3, values=[4, 5, 6])]
            def read(key):
                match records[key]:
                    case Option::some(record):
                        record.count + sum(record.values)
                    case Option::none:
                        0
            out = test_sink()
            out << read(1)
        "#},
        "[(): 18]",
    );
}

#[test]
fn checked_lookup_returns_the_collection_at_each_pairs_key() {
    check_sink(
        indoc! {r#"
            def read(matrix, key):
                match matrix[key]:
                    case Option::some(values):
                        sum(values)
                    case Option::none:
                        -1

            matrices = [[[1, 2], [3, 4]], [[5, 6], [7, 8]]]
            out = test_sink()
            out << [read(m, 1) for m in matrices]
        "#},
        "[(): [7, 15]]",
    );
}

#[test]
fn checked_lookup_answers_a_variant_payload() {
    check_sink(
        indoc! {r#"
            type Shape:
                circle(Int)
                square(Int)
            m = map([1: Shape::circle(2), 2: Shape::square(3)])
            def size(s: Shape) => Int:
                match s:
                    case Shape::circle(r):
                        r
                    case Shape::square(w):
                        w * w
            def read(k: Int) => Int:
                match m[k]:
                    case Option::some(s):
                        size(s)
                    case Option::none:
                        -1
            out = test_sink()
            out << [read(k) for k in [1, 2, 3]]
        "#},
        "[(): [2, 9, -1]]",
    );
}

/// Each row reads its own boxed map, whose values are boxed lists.
#[test]
fn checked_lookup_answers_a_collection_payload_from_a_boxed_map_per_row() {
    check_sink(
        indoc! {r#"
            def get(m: Map(Int, List(Int)), k: Int) => Int:
                match m[k]:
                    case Option::some(vs):
                        sum(vs)
                    case Option::none:
                        -1
            m1 = box(map([1: box([1, 2])]))
            m2 = box(map([1: box([3]), 2: box([4, 5])]))
            out = test_sink()
            out << [get(m1 if b else m2, k) for b in [True, False] for k in [1, 2]]
        "#},
        "[(): [(_0: 0, _1: 0): 3, (_0: 0, _1: 1): -1, (_0: 1, _1: 0): 3, (_0: 1, _1: 1): 9]]",
    );
}

/// A checked lookup into a map whose values are boxed lists answers the boxed list at a present
/// key and `none` at an absent one.
#[rstest::rstest]
#[case::present("m[1] == Option::some(box([1, 2]))", true)]
#[case::absent("m[2] == Option::some(box([1, 2]))", false)]
fn a_checked_lookup_answers_a_boxed_value(#[case] comparison: &str, #[case] expected: bool) {
    let program = formatdoc! {"
        m = map([1: box([1, 2])])
        {comparison}"};
    check_scalar(&program, Value::Bool(expected));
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
#[case::list_and_map("[1, 2] == map([0: 1, 1: 2])", true)]
#[case::list_and_shifted_map("[1, 2] == map([1: 1, 2: 2])", false)]
#[case::list_key_of_a_map("map([box([1]): 10])[box(map([0: 1]))] == Option::some(10)", true)]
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

/// `unwrap_or` with a collection fallback, on a lookup into a map whose values are boxed lists of
/// differing lengths. Both programs answer 3, the sum of the list at key 2. Conversion receives a
/// conditional it has no operator for.
#[rstest::rstest]
#[case::literal("sum(map([1: box([1, 2]), 2: box([3])])[2].unwrap_or(box([0])))")]
#[case::chosen_by_a_conditional(indoc! {r#"
    def pick(c: Bool):
        if c:
            box(map([1: box([1])]))
        else:
            box(map([1: box([1, 2]), 2: box([3])]))
    sum(pick(1 == 2)[2].unwrap_or(box([0])))
"#})]
#[should_panic(expected = "is not yet supported in operator_conversion")]
fn a_lookup_of_a_boxed_list_unwrapped_with_a_list_fallback(#[case] code: &str) {
    check_scalar(code, Value::int(3));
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
#[case::map("Option::some(map([1: 2])) == Option::none")]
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

/// A conditional choosing between maps keyed by boxed lists is a sum whose candidates are
/// themselves refined sums: the key type of `map([box([1]): 10])` is one.
///
/// A key is a value of the list the map is grouped from, so realization keeps its `box`
/// (`src/ccl/design/type-inference.md`, "Which `Case` a site realizes, and what a leg
/// instantiates").
#[rstest::rstest]
#[case::looked_up("pick(1 == 2)[box([1, 2])].unwrap_or(0) == 20")]
#[case::iterated("sum([1 for kv in pick(1 == 2)]) == 2")]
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

#[test]
fn paired_lookup_uses_a_collection_key_in_its_rows_map() {
    check_scalar(
        indoc! {r#"
            def get(m, k):
                m[k].unwrap_or(0)
            m1 = box(map([box([1, 2]): 10]))
            m2 = box(map([box([3, 4]): 20]))
            keys = [[1, 2], [3, 4]]
            sum([get(m1 if b else m2, k) for b in [True, False] for k in keys])
        "#},
        Value::int(30),
    );
}

#[test]
fn lookup_membership_unwraps_a_known_list_position() {
    check_scalar(
        indoc! {r#"
            xs = [1,2,3]
            answer = xs[1]
            answer!
        "#},
        Value::int(2),
    );
}

#[test]
fn lookup_membership_rejects_an_absent_list_position() {
    check_compile_error(
        indoc! {r#"
            xs = [1,2,3]
            answer = xs[5]
            answer!
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_membership_unwrap_bounds_a_lambda_key() {
    check_scalar(
        indoc! {r#"
            xs = [1, 2, 3]
            f = \i -> (xs[i])!
            f(1)
        "#},
        Value::int(2),
    );
}

#[test]
fn lookup_membership_unwrap_rejects_an_absent_lambda_key() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            f = \i -> (xs[i])!
            f(5)
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_membership_unwraps_a_mutable_list_lookup() {
    check_sink(
        indoc! {r#"
            xs := [1, 2, 3]
            out = test_sink()
            out << (xs[1])!
        "#},
        "[(): 2]",
    );
}

#[test]
fn lookup_membership_unwraps_a_nested_collection() {
    check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << sum((xss[1])!)
        "#},
        "[(): 7]",
    );
}

#[test]
fn lookup_membership_guard_unwrap() {
    check_scalar(
        indoc! {r#"
            def f(xs: List(Int), k: Int):
                r = xs[k]
                match r:
                    case Option::some(_): r!
                    case Option::none: 0
            f(box([1, 2, 3]), 1)
        "#},
        Value::int(2),
    );
}

/// A guard bounding the key on both sides proves the lookup in its true arm, whether it is
/// written in the conditional or bound to a name first.
#[rstest::rstest]
#[case::in_the_conditional(indoc! {r#"
    def get(k: Int):
        xs[k]! if 0 <= k and k < 3 else 0
    get(1)
"#})]
#[case::bound_to_a_name(indoc! {r#"
    def get(k: Int):
        ok = 0 <= k and k < 3
        xs[k]! if ok else 0
    get(1)
"#})]
fn lookup_membership_uses_a_range_guard(#[case] code: &str) {
    let program = formatdoc! {"
        xs = [1, 2, 3]
        {code}"};
    check_scalar(&program, Value::int(2));
}

/// A guard supplies a fact only to its own arm, and only when it is a term
/// (`src/ccl/design/collections.md`, "Which guards supply a fact"). An `else` arm is not given
/// the negation of the guard before it, and `r.is_none()` in a guard is a call to the method's
/// function, not a term, so none of these proves its unwrap. Nor does an upper bound alone: a
/// list's keys are at least 0, and the key is any `Int`.
#[rstest::rstest]
#[case::negated_into_the_else_arm(indoc! {r#"
    def get(k: Int):
        0 if k < 0 or k >= 3 else xs[k]!
"#})]
#[case::a_bound_result_tested_by_a_method(indoc! {r#"
    def get(k: Int):
        r = xs[k]
        r! if not r.is_none() else 0
"#})]
#[case::the_lookup_tested_by_a_method(indoc! {r#"
    def get(k: Int):
        xs[k]! if not xs[k].is_none() else 0
"#})]
#[case::an_upper_bound_alone(indoc! {r#"
    def get(k: Int):
        xs[k]! if k < 3 else 0
"#})]
fn a_guard_that_is_not_a_fact_of_its_arm_leaves_the_unwrap_unproven(#[case] get: &str) {
    let program = formatdoc! {"
        xs = [1, 2, 3]
        {get}
        get(1)
    "};
    check_compile_error(&program, "expected {Int where _ >= 0 and _ < 3}, found Int");
}

/// A proven lookup into a map bound to a name, as an element of a list literal: 10 + 5. Inlining
/// moves `m`'s definition into the element, and a type may not state it, so inlining drops what
/// the types stated of `m` (`subst::forget_in_types`) and the check after inlining accepts the
/// tree. Op-conversion then refuses the element, as it refuses every element constant folding
/// does not reduce to a value (`sum([sum([1, 2]), 5])`, `sum([m[1].unwrap_or(0), 5])`): it
/// compiles a list literal to one table.
#[rstest::rstest]
#[case::directly("sum([m[1]!, 5])")]
#[case::through_a_name(indoc! {r#"
    x = m[1]!
    sum([x, 5])
"#})]
#[case::returned_by_a_function(indoc! {r#"
    def f(k):
        [m[1]!, k]
    sum(f(5))
"#})]
#[should_panic(expected = "a list element has to be a value here")]
fn a_proven_map_lookup_in_a_list_literal(#[case] read: &str) {
    let program = formatdoc! {"
        m = map([1: 10])
        {read}"};
    check_scalar(&program, Value::int(15));
}

/// A rejected unwrap names the domain at the key's type.
#[test]
fn a_rejected_unwrap_names_the_domain_at_the_key_s_type() {
    check_compile_error(
        indoc! {r#"
            m = map([1:10, 2:20])
            def get(k: Int):
                r = m[k]
                0 if r.is_none() else r!
            get(3)
        "#},
        "expected {Int where _ in [1, 2]}, found Int",
    );
}

#[rstest::rstest]
#[case::source_value(indoc! {r#"
    c = [1, 1, 2]
    g = groupby(c, \v -> v)
    sum([sum(g[x]!) for x in c])
"#}, 6)]
#[case::computed_source(indoc! {r#"
    def total(n: Int):
        c = [n, n + 1, n]
        g = groupby(c, \v -> v)
        sum([sum(g[x]!) for x in c])
    total(3)
"#}, 16)]
#[case::projected_key(indoc! {r#"
    c = [(a=1,b=2), (a=2,b=3)]
    g = groupby(c, \r -> r.a)
    sum([sum([y.b for y in g[r.a]!]) for r in c])
"#}, 5)]
fn lookup_membership_proves_keys_produced_from_the_source(#[case] code: &str, #[case] sum: i64) {
    check_scalar(code, Value::int(sum));
}

#[rstest::rstest]
#[case::named_key(indoc! {r#"
    k = \v -> v + 1
    c = [1, 1, 2]
    g = groupby(c, k)
    sum([sum(g[k(x)]!) for x in c])
"#})]
#[case::key_function_consumes_a_group(indoc! {r#"
    keep = \v -> v
    c = [1, 1, 2]
    g = groupby(c, keep)
    sum([sum(keep(g[keep(x)]!)) for x in c])
"#})]
fn lookup_membership_keeps_a_named_key_function_in_scope(#[case] code: &str) {
    check_scalar(code, Value::int(6));
}

#[test]
fn lookup_membership_resolves_shadowed_key_functions() {
    check_scalar(
        indoc! {r#"
            c = [1, 1, 2]
            k = \v -> v + 1
            g = groupby(c, k)

            def total():
                k = \v -> v - v
                h = groupby(c, k)
                sum([sum(h[k(x)]!) for x in c])

            sum([sum(g[k(x)]!) for x in c]) * 100 + total()
        "#},
        Value::int(612),
    );
}

#[test]
fn lookup_membership_rejects_values_from_a_different_source() {
    check_compile_error(
        indoc! {r#"
            c = [1, 1, 2]
            d = [4, 4, 5]
            g = groupby(c, \v -> v)
            sum([sum(g[x]!) for x in d])
        "#},
        "not provably total",
    );
}

#[test]
fn lookup_membership_rejects_a_guard_that_includes_an_absent_key() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            def get(k: Int):
                xs[k]! if 0 <= k and k <= 3 else 0
            get(3)
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_membership_proves_a_literal_map_key() {
    check_scalar("map([1:10, 2:20])[1]!", Value::int(10));
    check_compile_error("map([1:10, 2:20])[3]!", "Type mismatch");
}

#[test]
fn lookup_membership_proves_literal_map_keys_at_two_calls() {
    check_scalar(
        indoc! {r#"
            def get(c, k):
                c[k]!
            a = get(map([1:10, 2:20]), 1)
            rows = [1:30, 3:40]
            b = get(map(rows), 1)
            a * 10 + b
        "#},
        Value::int(130),
    );
}

#[test]
fn lookup_membership_rejects_the_call_whose_map_lacks_the_key() {
    let report = super::helpers::compile_panic(indoc! {r#"
        def get(c, k):
            c[k]!
        a = get(map([1:10, 2:20]), 1)
        b = get(map([2:30, 3:40]), 1)
        a + b
    "#});
    assert!(report.contains("[<test>:4:5]"), "{report}");
    assert!(report.contains("where _ in [2, 3]"), "{report}");
    assert!(!report.contains("[<test>:3:"), "{report}");
}

#[test]
fn lookup_membership_proves_a_literal_string_map_key() {
    check_scalar(r#"map(["a":10, "b":20])["a"]!"#, Value::int(10));
    check_compile_error(
        r#"map(["a":10, "b":20])["c"]!"#,
        "so this lookup is not provably total",
    );
}

#[test]
fn lookup_membership_preserves_empty_and_escaped_string_keys() {
    check_scalar(
        indoc! {r#"
            m = map(["": 10, "é\"\n\\": 20, "\\u{0}": 30, "\0": 40])
            m[""]! + m["é\"\n\\"]! + m["\\u{0}"]! * 10 + m["\0"]!
        "#},
        Value::int(370),
    );
    check_compile_error(
        r#"map(["\\u{0}": 1])["\0"]!"#,
        "so this lookup is not provably total",
    );
}

#[test]
fn lookup_membership_proves_literal_string_map_keys_at_two_calls() {
    check_scalar(
        indoc! {r#"
            def get(c, k):
                c[k]!
            a = get(map(["a":10, "b":20]), "a")
            rows = ["a":30, "c":40]
            b = get(map(rows), "a")
            a * 10 + b
        "#},
        Value::int(130),
    );
}

#[test]
fn lookup_membership_rejects_the_call_whose_string_map_lacks_the_key() {
    let report = super::helpers::compile_panic(indoc! {r#"
        def get(c, k):
            c[k]!
        a = get(map(["a":10, "b":20]), "a")
        b = get(map(["b":30, "c":40]), "a")
        a + b
    "#});
    assert!(report.contains("[<test>:4:5]"), "{report}");
    assert!(report.contains(r#"where _ in ["b", "c"]"#), "{report}");
    assert!(!report.contains("[<test>:3:"), "{report}");
}

#[test]
fn lookup_membership_uses_a_guard_on_a_literal_map_key() {
    check_scalar(
        indoc! {r#"
            m = map([1:10, 2:20])
            def get(k: Int):
                m[k]! if k == 2 else 0
            get(2)
        "#},
        Value::int(20),
    );
}

#[test]
fn lookup_membership_does_not_prove_membership_from_a_filtered_out_row() {
    check_compile_error(
        indoc! {r#"
            m = map([p for p in [(1, 10), (2, 20)] if p.0 == 2])
            m[1]!
        "#},
        "so this lookup is not provably total",
    );
}

#[test]
fn lookup_membership_does_not_use_a_guard_in_the_other_arm() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            def get(k: Int):
                0 if 0 <= k and k < 3 else xs[k]!
            get(3)
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_membership_checks_the_value_after_a_write_inside_a_guarded_arm() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            k := 1
            if k < 3:
                k := 3
                xs[k]!
            else:
                0
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_absence_proof() {
    check_scalar(
        indoc! {r#"
            xs = [1, 2, 3]
            k = 3
            r: {Option(Int) where _.is_none()} = xs[k]
            r.is_none()
        "#},
        Value::Bool(true),
    );
}

#[test]
fn lookup_absence_rejects_present_key() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            k = 1
            r: {Option(Int) where _.is_none()} = xs[k]
            r.is_none()
        "#},
        "Annotation mismatch",
    );
}

#[test]
fn lookup_membership_as_map_key() {
    check_scalar(
        indoc! {r#"
        xs = [1, 2]
        k = xs[0]
        m = map([(k, 10) for _ in [1]])
        m[Option::some(1)] == Option::some(10)
    "#},
        Value::Bool(true),
    );
}

#[test]
fn lookup_membership_nested_option() {
    check_scalar(
        indoc! {r#"
        xs = [1, 2]
        a = xs[0]
        Option::some(a) == Option::some(Option::some(1))
    "#},
        Value::Bool(true),
    );
}

#[test]
fn option_identity_does_not_pin_later_record_write() {
    check_sink(
        indoc! {r#"
            xs := [(a=1, b=2), (a=2, b=3)]
            old = (xs[0])!.a
            xs := [(a=3), (a=4)]
            out = test_sink()
            out << old + (xs[0])!.a
        "#},
        "[(): 4]",
    );
}

/// A key of a boxed `Map` or `Set` is a value of the key type the annotation names. An operator
/// or a call that requires the key type accepts one, and a lookup at one in the map it came from
/// is checked. The key's type is the projection `σ₁(…)` of the box's sum, and the projection
/// lies below the key type (`src/ccl/design/type-inference.md`, "The witness context").
#[rstest::rstest]
#[case::compared(r#"sum([1 for k in keys(m) if k == "a"])"#, 1)]
#[case::compared_on_the_right(r#"sum([1 for k in keys(m) if "a" == k])"#, 1)]
#[case::unequal(r#"sum([1 for k in keys(m) if k != "a"])"#, 1)]
#[case::ordered(r#"sum([1 for k in keys(m) if k < "b"])"#, 1)]
#[case::concatenated(r#"sum([1 for k in keys(m) if k + "" == "a"])"#, 1)]
#[case::passed_to_a_call(r#"sum([string::len(k) for k in keys(m)])"#, 2)]
#[case::chosen_beside_a_string(
    r#"sum([string::len(k if k == "a" else "zzz") for k in keys(m)])"#,
    4
)]
#[case::of_a_set(r#"sum([1 for k in keys(s) if k == "a"])"#, 1)]
#[case::looked_up(r#"sum([m[k]! for k in keys(m)])"#, 3)]
#[case::looked_up_with_a_default(r#"sum([m[k].unwrap_or(0) for k in keys(m)])"#, 3)]
fn a_boxed_collection_s_keys_are_of_its_key_type(#[case] expression: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r#"
            import std::string
            m: Map(String, Int) = box(map(["a": 1, "b": 2]))
            s: Set(String) = box(set(["a", "b"]))
            {expression}
        "#},
        Value::int(expected),
    );
}

/// A key of an unannotated boxed map is refused where its key type is required. The box's
/// witness kind lists its candidates, and a listing kind gathers candidates as the arms of a
/// conditional arrive, so the projection through the box reads no range during inference.
#[test]
#[should_panic(expected = "Type mismatch for a value an operator constrains: expected String")]
fn an_unannotated_boxed_map_s_keys_gap() {
    check_scalar(
        indoc! {r#"
            m = box(map(["a": 1, "b": 2]))
            sum([1 for k in keys(m) if k == "a"])
        "#},
        Value::int(1),
    );
}

/// A set rebuilt from a boxed set's keys and a literal is refused after inference: the
/// parameter that drains the rebuilt set's groups keeps the projection `σ₁(old)` as its value
/// type where a `String` arrives.
#[test]
#[should_panic(expected = "post-inference produced an invalid tree")]
fn a_set_rebuilt_from_a_boxed_set_s_keys_gap() {
    check_scalar(
        indoc! {r#"
            old: Set(String) = box(set(["a", "b"]))
            n: Set(String) = box(set([e for e in keys(old)] ++ ["c"]))
            sum([1 for k in keys(n)])
        "#},
        Value::int(3),
    );
}

/// A key of a `Map` or `Set` cell read inside a transaction. The transaction reads the cell
/// through one `MutRead` temporary, and each key's type projects the cell's sum through it. A
/// comprehension's element reads the cell through the same temporary as its source, so a lookup
/// `c[k]` at a key of `keys(c)` reads the cell the key came from.
#[rstest::rstest]
#[case::counted("sum([1 for k in keys(c)])", 2)]
#[case::compared(r#"sum([1 for k in keys(c) if k == "a"])"#, 1)]
#[case::looked_up("sum([c[k]! for k in keys(c)])", 3)]
#[case::looked_up_with_a_default("sum([c[k].unwrap_or(0) for k in keys(c)])", 3)]
#[case::at_a_literal_key(r#"c["a"].unwrap_or(0)"#, 1)]
#[case::at_a_bound_key("c[x].unwrap_or(0)", 1)]
#[case::compared_to_a_bound_key("sum([1 for k in keys(c) if k == x])", 1)]
#[case::keys_of_a_set("sum([1 for k in keys(s)])", 2)]
fn a_cell_s_keys_in_a_transaction(#[case] expression: &str, #[case] expected: i64) {
    check_scalar(
        &formatdoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            s: Cell(Set(String)) := box(set(["a", "b"]))
            x = "a"
            n = with begin():
                {expression}
            n
        "#},
        Value::int(expected),
    );
}

/// A key of a `Map` cell read after a write to the cell in the same transaction. The read sees
/// the write: the insert's result binds the cell's next value. A type states that `insert` where
/// its key and value are terms a type may state, as here, and otherwise forgets the binder
/// rather than reading it (`src/ccl/design/type-inference.md`,
/// "A discharge of a term a type may not state").
#[rstest::rstest]
#[case::looked_up(r#"c["c"] := 5"#, "sum([c[k]! for k in keys(c)])", 8)]
#[case::at_a_bound_key(r#"c["a"] := 5"#, "c[x].unwrap_or(0)", 5)]
fn a_map_cell_s_keys_after_a_write_in_a_transaction(
    #[case] write: &str,
    #[case] expression: &str,
    #[case] expected: i64,
) {
    check_scalar(
        &formatdoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            x = "a"
            n = with begin():
                {write}
                {expression}
            n
        "#},
        Value::int(expected),
    );
}

/// A count of a `Map` cell's keys fed to a sink from inside a transaction.
#[test]
fn a_count_of_a_map_cell_s_keys_fed_out_of_a_transaction() {
    check_sink(
        indoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            out = test_sink()
            with begin():
                out << sum([1 for k in keys(c)])
        "#},
        "[2]",
    );
}

/// The keys of a `Map` cell fed to a sink from inside a transaction. The fed collection's domain
/// is `σ₁(__txp.0)`, the key type of the cell's value at the writer's input `__txp`. The
/// decision's type keeps that projection where the writer's function closes over `__txp`, so the
/// store's type reads the writer's binder by index. A debug build stops at the assertion that
/// names this ("an unnamed function's codomain reads the function by index"); a build without
/// debug assertions stops at the check after the transaction phase, on the mismatched domain.
#[test]
#[should_panic]
fn a_map_cell_s_keys_fed_out_of_a_transaction_gap() {
    check_sink(
        indoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            out = test_sink()
            with begin():
                out << [k for k in keys(c)]
        "#},
        "[a, b]",
    );
}

/// A transaction whose value is a collection of a cell's keys. The collection's type names the
/// block's `MutRead` temporary, which no binder outside the block holds. Each case fails at the
/// stage its comment names.
#[rstest::rstest]
// Post-transact: the value's type reads the `__anf` temporary that nothing binds.
#[case::every_key("[k for k in keys(c)]")]
// Inference: the block's result type refines its domain by `__anf`, which the block binds
// opaquely.
#[case::filtered(r#"[k for k in keys(c) if k == "a"]"#)]
#[should_panic]
fn a_cell_s_keys_as_a_transaction_s_value_gap(#[case] expression: &str) {
    check_sink(
        &formatdoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            out = test_sink()
            ks = with begin():
                {expression}
            out << sum([1 for k in ks])
        "#},
        "[(): 1]",
    );
}

/// A `Map` cell rebuilt from its own keys inside a transaction. Lambda elimination compiles
/// it; planning refuses the group-by that `map` becomes under the transaction's writer, because
/// its key is the `(key, value)` pair read at the loop's binder and `converse` does not invert a
/// record tile.
#[test]
#[should_panic(expected = "converse` does not invert a record tile")]
fn a_map_cell_rebuilt_from_its_keys_in_a_transaction_gap() {
    check_sink(
        indoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            out = test_sink()
            with begin():
                c := box(map([(k, c[k]! + 1) for k in keys(c)]))
            out << sum(values(await_final(c)))
        "#},
        "[(): 5]",
    );
}

/// The keys of a `Set` cell read after the cell is overwritten in the same transaction. Lambda
/// elimination types the comprehension's source by the written set's domain and its element by
/// the cell's declared domain, and the tree fails validation.
#[test]
#[should_panic(expected = "post-lambda-elim produced an invalid tree")]
fn a_set_cell_s_keys_after_an_overwrite_in_a_transaction_gap() {
    check_scalar(
        indoc! {r#"
            s: Cell(Set(String)) := box(set(["a", "b"]))
            n = with begin():
                s := box(set(["c"]))
                sum([1 for k in keys(s)])
            n
        "#},
        Value::int(1),
    );
}

/// The values of a `Map` cell read inside a transaction.
#[test]
fn a_map_cell_s_values_in_a_transaction() {
    check_scalar(
        indoc! {r#"
            c: Cell(Map(String, Int)) := box(map([("a", 1), ("b", 2)]))
            n = with begin():
                sum(values(c))
            n
        "#},
        Value::int(3),
    );
}

/// A generator over the result of a helper the element calls. Inlining substitutes the element
/// into the generator's dependent type, and the substituted term reads as the helper's body
/// does: a `match` over an `Option` lambda elimination compiles to a fan-out over
/// `variant_project`, which the normal form reads back as the `match` (`ccl_utils.rs`,
/// `read_projected_fan_out`). A helper that ignores its argument leaves a dependent tuple that
/// no component reads, which inlining restates as the plain tuple.
#[rstest]
#[case::a_helper_ignoring_its_argument(indoc! {r#"
    def lines_of(c: String) => List(String):
        box(["y"])

    out << sum([1 for c in ["a", "b"] for i in lines_of(c)])
"#}, "[(): 2]")]
#[case::a_match_over_an_option(indoc! {r#"
    def lines_of(o: Option(List(String))) => List(String):
        match o:
            case Option::some(xs):
                xs
            case Option::none:
                box([])

    opts = [Option::some(box(["x", "y"])), Option::none]
    out << sum([1 for o in opts for i in lines_of(o)])
"#}, "[(): 2]")]
#[case::a_lookup_of_a_boxed_map(indoc! {r#"
    m = box(map([("a", box(["x"]))]))

    def lines_of(c: String) => List(String):
        match m[c]:
            case Option::some(cart):
                cart
            case Option::none:
                box([])

    out << sum([1 for c in ["a", "b"] for i in lines_of(c)])
"#}, "[(): 1]")]
#[case::a_lookup_of_a_cell(indoc! {r#"
    carts: Cell(Map(String, List(String))) := box(map([("a", box(["x", "y"]))]))

    def lines_of(c: String) => List(String) requires Transaction:
        match carts[c]:
            case Option::some(cart):
                cart
            case Option::none:
                box([])

    with begin():
        out << sum([1 for c in ["a", "b"] for i in lines_of(c)])
"#}, "[2]")]
#[case::a_lookup_of_a_cell_over_its_keys(indoc! {r#"
    carts: Cell(Map(String, List(String))) := box(map([("a", box(["x", "y"])), ("b", box(["z"]))]))

    def lines_of(c: String) => List(String) requires Transaction:
        match carts[c]:
            case Option::some(cart):
                cart
            case Option::none:
                box([])

    with begin():
        out << sum([1 for c in keys(carts) for i in lines_of(c)])
"#}, "[3]")]
#[case::a_lookup_of_an_empty_cell_over_its_keys(indoc! {r#"
    carts: Cell(Map(String, List(String))) := empty_map()

    def lines_of(c: String) => List(String) requires Transaction:
        match carts[c]:
            case Option::some(cart):
                cart
            case Option::none:
                box([])

    with begin():
        out << sum([1 for c in keys(carts) for i in lines_of(c)])
"#}, "[0]")]
fn a_generator_over_a_helper_s_result(#[case] source: &str, #[case] expected: &str) {
    check_sink(&format!("out = test_sink()\n{source}"), expected);
}

/// A map iterates its values. Entry iteration (`for k, v in m`) is `[Planned]`
/// (`docs/chl-spec.md`, "4.6 `for` — iteration"). A pair binder over a map projects `.1` from a value that is not a
/// tuple, which inference rejects. The rejected statement is recovered from, and its untyped
/// nodes are not discharged into the inner generator's type (`infer/emit.rs`, `emit_apply`).
#[rstest]
#[case::a_pair_binder(indoc! {r#"
    m = box(map([("c1", (lines=box(["a", "b"])))]))
    sum([1 for c, cart in m for i in cart.lines])
"#})]
#[case::a_projection_of_the_element(indoc! {r#"
    m = map([("c1", [1, 2])])
    sum([i for kv in m for i in kv.1])
"#})]
fn a_pair_binder_over_a_map_is_rejected(#[case] source: &str) {
    check_compile_error(source, "Type mismatch");
}

/// An application typed fresh after its argument's statement is recovered from still lets a later,
/// independent error be reported: the program has one report for the pair binder and one for the
/// annotation.
#[test]
fn an_error_after_a_recovered_application_is_reported() {
    let msg = super::helpers::compile_panic(indoc! {r#"
        m = box(map([("c1", (lines=box(["a", "b"])))]))
        n = sum([1 for c, cart in m for i in cart.lines])
        b: Int = "s"
        n + b
    "#});
    let reports = msg.lines().filter(|l| l.starts_with("Error:")).count();
    assert_eq!(reports, 2, "{msg}");
    assert!(msg.contains("<test>:3:"), "{msg}");
}

/// [`a_pair_binder_over_a_map_is_rejected`] over a map cell, read in a transaction.
#[test]
fn a_pair_binder_over_a_map_cell_is_rejected() {
    let code = indoc! {r#"
        carts: Cell(Map(String, {lines: List(String)})) := box(map([("c1", (lines=box(["a", "b"])))]))
        out = test_sink()
        with begin():
            out << sum([1 for c, cart in carts for i in cart.lines])
    "#};
    match crate::it::differential::run_compiled(code) {
        crate::it::differential::Compiled::Rejected(errors) => {
            assert!(errors.contains("Type mismatch"), "{errors}")
        }
        other => panic!("expected the program to be rejected: {other}"),
    }
}

/// The neighbour of [`a_pair_binder_over_a_map_is_rejected`] that iterates pairs: a list of
/// them.
#[test]
fn a_pair_binder_over_a_list_of_pairs() {
    check_sink(
        indoc! {r#"
            ps = [("c1", box([1, 2])), ("c2", box([4]))]
            out = test_sink()
            out << sum([i for c, xs in ps for i in xs])
        "#},
        "[(): 7]",
    );
}

// A helper whose `match` has a `case _:` default arm, in a generator over its result.
// `lambda_elim` refuses a default arm inside a lambda body, so no held term holds the
// `final_or_default` a default arm compiles to, and `read_projected_fan_out` never meets one.
#[test]
#[should_panic(expected = "a `match` with a `case _:` default arm inside a lambda body")]
fn pin_a_generator_over_a_helper_matching_with_a_default_arm() {
    check_sink(
        indoc! {r#"
            out = test_sink()

            def lines_of(o: Option(List(String))) => List(String):
                match o:
                    case Option::some(xs):
                        xs
                    case _:
                        box([])

            opts = [Option::some(box(["x", "y"])), Option::none]
            out << sum([1 for o in opts for i in lines_of(o)])
        "#},
        "[(): 2]",
    );
}

// A key of a boxed map passed to a `String` parameter. The key's type is the projection
// `σ₁(m ▷ Indexable::values)`, and the edge to `String` is compared while the trait call's result
// is still an unsolved variable, so the projection has no range (`witness_range`) and the edge
// fails. A plain map's key is a `String`.
#[test]
#[should_panic(expected = "expected String, found {_ where _ in keys(m)}")]
fn pin_a_boxed_maps_key_passed_to_a_string_parameter() {
    check_sink(
        indoc! {r#"
            m = box(map([("a", box(["x"]))]))
            out = test_sink()

            def lines_of(c: String) => List(String):
                box(["x"])

            out << sum([1 for c in keys(m) for i in lines_of(c)])
        "#},
        "[(): 1]",
    );
}
