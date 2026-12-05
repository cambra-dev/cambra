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
                Entries = List(Int)
                def entries(c):
                    c.extract()
            out = test_sink()
            w = Wrapped::new(box([4, 5]))
            out << (w[int_to_uint(1)] == Option::some(5))
        "#},
        "[(): true]",
    );
}

#[test]
fn deferred_checked_lookup_into_same_carrier_alternatives() {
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
        "checked lookup key",
    );
}

/// The positions of concatenated collections are disjoint tagged unions, not comparable keys.
#[test]
fn deferred_checked_lookup_rejects_concatenated_collections() {
    check_compile_error(
        indoc! {r#"
            c = [1, 2] ++ [3, 4]
            c[int_to_uint(0)]
        "#},
        "No Equatable instance",
    );
}

/// A proven lookup can extract a collection from its option.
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

/// Ordinary unwrap preserves the collection domain under the next lookup's parameter.
#[test]
fn lookup_presence_nested_ordinary_unwrap() {
    super::helpers::check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << ((xss[int_to_uint(1)])![int_to_uint(0)])!
        "#},
        "[(): 3]",
    );
}

#[test]
fn checked_lookup_matches_a_collection_payload() {
    super::helpers::check_sink(
        indoc! {r#"
            def read(xs, key):
                match xs[key]:
                    case Option::some(values):
                        sum(values)
                    case Option::none:
                        -1

            xs = [[1, 2], [3, 4]]
            out = test_sink()
            out << [read(xs, int_to_uint(k)) for k in [1, 9]]
        "#},
        "[(): [7, -1]]",
    );
}

#[test]
fn checked_lookup_matches_a_record_with_a_collection_field() {
    super::helpers::check_sink(
        indoc! {r#"
            records = [(count=2, values=[1, 2, 3]), (count=3, values=[4, 5, 6])]
            def read(key):
                match records[key]:
                    case Option::some(record):
                        record.count + sum(record.values)
                    case Option::none:
                        0
            out = test_sink()
            out << read(int_to_uint(1))
        "#},
        "[(): 18]",
    );
}

#[test]
fn checked_lookup_returns_the_collection_at_each_pairs_key() {
    super::helpers::check_sink(
        indoc! {r#"
            def read(matrix, key):
                match matrix[key]:
                    case Option::some(values):
                        sum(values)
                    case Option::none:
                        -1

            matrices = [[[1, 2], [3, 4]], [[5, 6], [7, 8]]]
            out = test_sink()
            out << [read(m, int_to_uint(1)) for m in matrices]
        "#},
        "[(): [7, 15]]",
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
fn collection_equality_additional_uses(#[case] code: &str) {
    check_scalar(code, Value::Bool(true));
}

#[test]
fn lookup_presence_unwraps_a_known_list_position() {
    check_scalar(
        indoc! {r#"
            xs = [1,2,3]
            answer = xs[int_to_uint(1)]
            answer!
        "#},
        Value::Int(2),
    );
}

#[test]
fn lookup_presence_rejects_an_absent_list_position() {
    check_compile_error(
        indoc! {r#"
            xs = [1,2,3]
            answer = xs[int_to_uint(5)]
            answer!
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_presence_unwrap_bounds_a_lambda_key() {
    check_scalar(
        indoc! {r#"
            xs = [1, 2, 3]
            f = \i -> (xs[i])!
            f(int_to_uint(1))
        "#},
        Value::Int(2),
    );
}

#[test]
fn lookup_presence_unwrap_rejects_an_absent_lambda_key() {
    check_compile_error(
        indoc! {r#"
            xs = [1, 2, 3]
            f = \i -> (xs[i])!
            f(int_to_uint(5))
        "#},
        "Type mismatch",
    );
}

#[test]
fn lookup_presence_unwraps_a_mutable_list_lookup() {
    super::helpers::check_sink(
        indoc! {r#"
            xs := [1, 2, 3]
            out = test_sink()
            out << (xs[int_to_uint(1)])!
        "#},
        "[(): 2]",
    );
}

#[test]
fn lookup_presence_unwraps_a_nested_collection() {
    super::helpers::check_sink(
        indoc! {r#"
            xss = [[1, 2], [3, 4]]
            out = test_sink()
            out << sum((xss[int_to_uint(1)])!)
        "#},
        "[(): 7]",
    );
}

#[test]
fn lookup_presence_guard_unwrap() {
    check_scalar(
        indoc! {r#"
            def f(xs: List(Int), k: UInt):
                r = xs[k]
                match r:
                    case Option::some(_): r!
                    case Option::none: 0
            f(box([1, 2, 3]), int_to_uint(1))
        "#},
        Value::Int(2),
    );
}

#[test]
fn lookup_absence_proof() {
    check_scalar(
        indoc! {r#"
            xs = [1, 2, 3]
            k = int_to_uint(3)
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
            k = int_to_uint(1)
            r: {Option(Int) where _.is_none()} = xs[k]
            r.is_none()
        "#},
        "Annotation mismatch",
    );
}

#[test]
fn lookup_presence_as_map_key() {
    check_scalar(
        indoc! {r#"
        xs = [1, 2]
        k = xs[int_to_uint(0)]
        m = map([(k, 10) for _ in [1]])
        m[Option::some(1)] == Option::some(10)
    "#},
        Value::Bool(true),
    );
}

#[test]
fn lookup_presence_nested_option() {
    check_scalar(
        indoc! {r#"
        xs = [1, 2]
        a = xs[int_to_uint(0)]
        Option::some(a) == Option::some(Option::some(1))
    "#},
        Value::Bool(true),
    );
}

#[test]
fn option_identity_does_not_pin_later_record_write() {
    super::helpers::check_sink(
        indoc! {r#"
            xs := [(a=1, b=2), (a=2, b=3)]
            old = (xs[int_to_uint(0)])!.a
            xs := [(a=3), (a=4)]
            out = test_sink()
            out << old + (xs[int_to_uint(0)])!.a
        "#},
        "[(): 4]",
    );
}
