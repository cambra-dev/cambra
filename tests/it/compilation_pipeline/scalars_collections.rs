//! Scalars and basic collections: literals, arithmetic, comparisons, boolean
//! ops, collection union (`++`), let bindings, augmented assignment, and tuples.

use std::time::Duration;

use bit_set::BitSet;
use cambra::int::Int;
use cambra::interpreter::{ColumnValue, Predicate, Tile, Value};
use indoc::indoc;
use rstest_log::rstest;

use cambra::ccl::TagMap;

use super::helpers::*;

// ---------------------------------------------------------------------------
// Literals
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("2", Value::int(2))]
#[case(r#""hello""#, Value::String("hello".into()))]
#[case("True", Value::Bool(true))]
fn test_literals(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// Type annotations use the capitalized primitive names and parenthesised type
// application / brace-delimited structural types (see the CHL spec's
// "Direction: term/type syntax split [Decided]").
#[rstest]
#[timeout(Duration::from_secs(10))]
// Capitalized primitive.
#[case(indoc::indoc! {r#"
    x: Int = 5
    x"#}, Value::int(5))]
// Record type `(name=T, …)`.
#[case(indoc::indoc! {r#"
    p: {a: Int, b: Int} = (a=1, b=2)
    p.a"#}, Value::int(1))]
// Tuple type `{T, U}` (colon-free brace group).
#[case(indoc::indoc! {r#"
    t: {Int, Bool} = (1, True)
    t.0"#}, Value::int(1))]
fn test_type_annotation_forms(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
// With nothing demanding an element type the literal still compiles, and the element type
// is `unit`. The empty list denotes the function with no positions, so no program can read
// a value out of it, and the choice is `unit` because the type language has no uninhabited
// type to name "nothing here" with (CHL spec, "6.6 The empty product is unit").
// `pin_empty_list_element` makes it, after the constraints are in — which is what leaves
// `empty_list_takes_its_element_type_from_the_use_site` free to name another element type.
#[case("[]", Tile::data_function(Tile::from_indices(vec![]), Box::new(Tile::Scalar(ColumnValue::Units(0))), Predicate::True, BitSet::new()))]
#[case("[1, 2]", make_int_list(&[1, 2]))]
// A `List(_)` annotation lowers the wildcard to a `Hole` element type
// (inferred), so the annotation is accepted and unifies with the list literal.
#[case(indoc::indoc! {r#"
    x: List(_) = box([1, 2, 3])
    x"#}, make_int_list(&[1, 2, 3]))]
// The element type can also be spelled concretely: `List(Int)`.
#[case(indoc::indoc! {r#"
    x: List(Int) = box([1, 2, 3])
    x"#}, make_int_list(&[1, 2, 3]))]
// `Array(n, T)` = `0..n ⤇ T`: a static index range, so the length rides the
// domain (`UIntRange(3)`) rather than being inferred.
#[case(indoc::indoc! {r#"

    x: Array(3, Int) = [1, 2, 3]
    x"#}, make_int_list(&[1, 2, 3]))]
// `Collection(T)` = `Σ (D: Any). D ⤇ T`, the whole-domain-witness sum — the ⊤ of the
// kind order. The annotation is only the annotation: the value still runs as the
// concrete list, because the witness is resolved statically before op-conversion.
#[case(indoc::indoc! {r#"

    x: Collection(Int) = box([1, 2, 3])
    x"#}, make_int_list(&[1, 2, 3]))]
#[case(indoc::indoc! {r#"

    x: Collection(_) = box([1, 2, 3])
    x"#}, make_int_list(&[1, 2, 3]))]
fn test_list_literals(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

/// An `Array` holds at most `u64::MAX` elements, the most a list holds.
#[test]
fn an_array_length_past_the_largest_uint_is_refused() {
    check_compile_error(
        indoc! {"
            x: Array(18446744073709551616, Int) = [1]
            x
        "},
        "`Array` length must be at most 18446744073709551615, the most elements a list holds",
    );
}

// ---------------------------------------------------------------------------
// The empty list literal
// ---------------------------------------------------------------------------

// `[]` names no element type, so the element type comes from whatever demands one:
// an annotation on the binding it seeds, or an operator that reads an element. The
// literal is empty either way — what the cases pin down is that the *type* follows
// the demand rather than being fixed at the literal.
#[rstest]
#[timeout(Duration::from_secs(10))]
// An annotation on the binding the literal seeds.
#[case::annotation(
    indoc! {r#"
        xs: List(Int) = box([])
        sum([x for x in xs]) + 1
    "#},
    Value::int(1)
)]
// An operator reading an element. Nothing here names `Int`; `+` does.
#[case::operator_read(
    indoc! {r#"
        xs = []
        sum([x + 1 for x in xs]) + 2
    "#},
    Value::int(2)
)]
// A **join** with a collection that does name one: the element's type is fixed through
// `++`, not through an operator on the aggregate results.
#[case::join_with_a_typed_list(
    indoc! {r#"
        xs = []
        sum([x for x in xs ++ [10, 20]])
    "#},
    Value::int(30)
)]
fn empty_list_takes_its_element_type_from_the_use_site(
    #[case] code: &str,
    #[case] expected: Value,
) {
    check_scalar(code, expected);
}

// A literal in a generalized definition is pinned in each use's specialization, so two
// uses take two element types. Pinned once for the definition, both would get `unit`.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_empty_literal_in_a_definition_takes_each_uses_element_type() {
    check_scalar(
        indoc! {r#"
            def f(x: Int):
                []

            xs: List(Int) = box(f(1))
            ys: List(String) = box(f(2))
            sum([x for x in xs]) + 5
        "#},
        Value::int(5),
    );
}

// Two uses that only their joins tell apart take one clone each, so each use's element is
// the type its own join supplies: a use the specialization key does not determine shares no
// clone.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::one_type(
    "box([1]) if c else box(f(2))",
    "sum([x for x in a]) + sum([y for y in b])",
    2
)]
#[case::two_types("box([\"s\"]) if c else box(f(2))", "sum([x for x in a])", 1)]
fn an_empty_literal_in_a_definition_takes_each_joins_element_type(
    #[case] second: &str,
    #[case] result: &str,
    #[case] expected: i64,
) {
    let program = indoc! {r#"
        def f(x: Int):
            []

        c = True
        a = box([1]) if c else box(f(1))
    "#};
    check_scalar(
        &indoc::formatdoc!(
            r#"
            {program}b = {second}
            {result}
            "#
        ),
        Value::int(expected),
    );
}

// Two use sites that cannot both be satisfied is a **type error**, not a panic. The pin
// takes the first answer `position_type` gives, and the rule it borrows — `payload_pin`,
// from an unreachable arm's payload — has one demand to satisfy where a reachable literal
// has as many as the program writes. Two annotations rather than two
// operator reads: a trait obligation conflicts at emission, where an annotation's upper
// bound waits for a lower bound that a literal with no elements never supplies.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_empty_literal_read_at_two_types_is_a_type_error() {
    check_compile_error(
        indoc! {r#"
            xs = []
            ints: List(Int) = box(xs)
            strings: List(String) = box(xs)
            1
        "#},
        "Type mismatch for this empty collection",
    );
}

// A loop over the empty list runs its body zero times, leaving the accumulator at
// its seed. The iteration binder's type is unobserved in the same way the element
// type is, and nothing in the program names it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_loop_over_the_empty_list_keeps_its_seed() {
    check_scalar(
        indoc! {r#"
            x := 7
            for i in []:
                x += 1
            x
        "#},
        Value::int(7),
    );
}

// A `match` over the empty list's elements fixes the element to the variant it demands, and
// no value reaches that variant's payloads. The literal's pin fixes each payload, as it fixes
// a tuple's components, so an arm that binds its payload to `_` reads a pinned type. The pin
// reaches a variant at any depth of the element: in a record field, or in another payload.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_feed(
    indoc! {r#"
        out: Feed(_)
        for v in []:
            match v:
                case `a(_):
                    out << 0
        sum(out)
    "#},
    Value::int(0)
)]
#[case::an_accumulator(
    indoc! {r#"
        x := 7
        for v in []:
            match v:
                case `a(_):
                    x += 1
                case `b(_):
                    x += 2
        x
    "#},
    Value::int(7)
)]
#[case::over_a_record_field(
    indoc! {r#"
        out: Feed(_)
        for r in []:
            match r.v:
                case `a(_):
                    out << 0
        sum(out)
    "#},
    Value::int(0)
)]
#[case::over_a_payload(
    indoc! {r#"
        out: Feed(_)
        for v in []:
            match v:
                case `a(w):
                    match w:
                        case `c(_):
                            out << 0
        sum(out)
    "#},
    Value::int(0)
)]
fn a_match_over_the_empty_list_pins_its_payloads(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// Over a tuple component of the element, the pin fixes the variant's payloads too, and the
// element stays an open tuple: nothing gives it a width.
#[test]
fn a_match_over_a_tuple_component_of_the_empty_list_leaves_its_width_open() {
    let code = indoc! {r#"
        out: Feed(_)
        for t in []:
            match t.0:
                case `a(_):
                    out << 0
        sum(out)
    "#};
    check_compile_error(code, "is never fixed");
}

// ---------------------------------------------------------------------------
// `empty_map()`
// ---------------------------------------------------------------------------

// `empty_map()` is the collection with no entries, and its key and value types come
// from the annotation on what it seeds. `Map(K, V)` and `Set(K)` are one type — the
// latter at a `unit` codomain — so one term answers both.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::map_annotation(indoc! {r#"
    m: Map(String, Int) = empty_map()
    sum([v for v in m])
"#})]
#[case::int_keys(indoc! {r#"
    m: Map(Int, Int) = empty_map()
    sum([v for v in m])
"#})]
fn an_empty_map_takes_its_types_from_the_annotation(#[case] code: &str) {
    check_scalar(code, Value::int(0));
}

// `Set(K)` is `Map(K, unit)`, so the same term answers it — the annotation decides which
// reading, and the codomain it pins is what tells them apart.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_empty_map_answers_a_set_annotation() {
    check_tile(
        indoc::indoc! {r#"
            s: Set(String) = empty_map()
            s"#},
        Tile::data_function(
            Tile::Scalar(ColumnValue::Strings(vec![])),
            Box::new(Tile::Scalar(ColumnValue::Units(0))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// The empty map's columns are born at the annotated key and value types rather than at
// whatever an entry would have carried — there is no entry. A `Strings` domain is what
// lets a later `String` write join it.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn an_empty_map_is_a_typed_empty_tile() {
    check_tile(
        indoc::indoc! {r#"
            m: Map(String, Int) = empty_map()
            m"#},
        Tile::data_function(
            Tile::Scalar(ColumnValue::Strings(vec![])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![]))),
            Predicate::True,
            BitSet::new(),
        ),
    );
}

// A checked lookup on the empty map finds nothing. `Option::none` rather than a fault is the
// whole difference between the two lookup forms, and the empty map is where it is sharpest.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_checked_lookup_on_the_empty_map_is_none() {
    check_scalar(
        indoc! {r#"
            m: Map(String, Int) = empty_map()
            match m["x"]:
                case Option::some(v):
                    v
                case Option::none:
                    7
        "#},
        Value::int(7),
    );
}

// An unannotated `empty_map()` leaves its key and value types unresolved. A keyed write
// checks both, but requires the collection's type to be resolved before checking the write.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::bare("empty_map()")]
#[case::let_bound(indoc::indoc! {r#"
    m = empty_map()
    m"#})]
fn an_unannotated_empty_map_is_rejected(#[case] code: &str) {
    check_compile_error(code, "Nothing determines the type of this expression");
}

#[rstest]
#[case::entries("[1: 10, 1: 20]")]
#[case::comprehension("[1: v for v in [10, 20]]")]
#[case::tuples("[(1, 10), (1, 20)]")]
fn an_entry_list_preserves_repeated_keys(#[case] entries: &str) {
    check_scalar(&format!("sum([v for k, v in {entries}])"), Value::int(30));
}

// A map's entry is a key and a value, so an entry of any other width is refused rather than
// read for its first two components.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::three("map([(1, 10, 100), (2, 20, 200)])")]
#[case::one("map([(1,), (2,)])")]
fn a_map_entry_is_a_pair(#[case] code: &str) {
    check_compile_error(code, "tuples of different widths are different types");
}

// A re-keying constructor takes an empty literal, whose element type comes from the
// constructor's uses as any empty literal's does (`src/ccl/design/collections.md`, "The empty
// collection's key type comes from its uses"). An annotation gives the key type: a `Set(String)`
// annotation is met by a `String` key, and an element type chosen without it would be refused.
// With no use the element is unit, as a positional literal's is.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::set_under_an_annotation("s: Set(String) = box(set([]))\nsum([1 for _ in s])")]
#[case::map_under_an_annotation("m: Map(String, Int) = box(map([]))\nsum([1 for _ in m])")]
#[case::set("s = set([])\nsum([1 for _ in s])")]
#[case::map("m = map([])\nsum([1 for _ in m])")]
#[case::boxed_set("s = box(set([]))\nsum([1 for _ in s])")]
#[case::boxed_group_by("g = box(groupby([], \\x -> x))\nsum([1 for _ in g])")]
#[case::empty_comprehension("s: Set(String) = box(set([x for x in []]))\nsum([1 for _ in s])")]
#[case::beside_a_nonempty_set(indoc! {r#"
    s: Set(String) = box(set([]))
    t: Set(String) = box(set(["a"]))
    sum([1 for _ in s]) + sum([1 for _ in t])
"#})]
fn a_re_keying_constructor_takes_an_empty_literal(#[case] code: &str) {
    let expected = if code.contains(r#"["a"]"#) { 1 } else { 0 };
    check_scalar(code, Value::int(expected));
}

/// An empty re-keyed literal joined with another takes the other's key type, as a joined value
/// is a use of an empty literal's element, and a mutable variable's annotation is a use as a
/// `let`'s is (`src/ccl/design/collections.md`, "The empty collection's key type comes from its
/// uses").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_joined_map(indoc! {r#"
    c = 1 == 1
    m = box(map([("a", 1)])) if c else box(map([]))
    sum([1 for _ in m])
"#}, 1)]
#[case::a_joined_set(indoc! {r#"
    c = 1 == 1
    s = box(set(["a"])) if c else box(set([]))
    sum([1 for _ in s])
"#}, 1)]
#[case::a_joined_set_under_an_annotation(indoc! {r#"
    c = 1 == 1
    s: Set(String) = box(set(["a"])) if c else box(set([]))
    sum([1 for _ in s])
"#}, 1)]
#[case::tuple_map_annotation(indoc! {r#"
    m: Map({Int, String}, Int) = box(map([]))
    sum([1 for _ in m])
"#}, 0)]
#[case::tuple_set_annotation(indoc! {r#"
    s: Set({Int, String}) = box(set([]))
    sum([1 for _ in s])
"#}, 0)]
#[case::tuple_map_join(indoc! {r#"
    c = 1 == 1
    m = box(map([((1, "x"), 2)])) if c else box(map([]))
    sum([1 for _ in m])
"#}, 1)]
#[case::tuple_set_join(indoc! {r#"
    c = 1 == 1
    s = box(set([(1, "x")])) if c else box(set([]))
    sum([1 for _ in s])
"#}, 1)]
#[case::a_mutable_set(indoc! {r#"
    seen: Cell(Set(String)) := box(set([]))
    0
"#}, 0)]
#[case::a_mutable_map(indoc! {r#"
    seen: Cell(Map(String, Int)) := box(map([]))
    0
"#}, 0)]
#[case::returned_by_a_def(indoc! {r#"
    def mk():
        box(set([]))
    a: Set(String) = mk()
    sum([1 for _ in a])
"#}, 0)]
fn an_empty_re_keyed_literal_takes_its_key_from_its_uses(#[case] code: &str, #[case] count: i64) {
    check_scalar(code, Value::int(count));
}

// A collection literal's elements are compile-time values, so an element written as a
// scaled constant reaches op conversion only because planning folded it
// (`src/ccl/planning/const_fold.rs`). The chain cases pin that one pass folds a whole
// chain: each `let` binds the literal its own bound expression folded to.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum([1 + 2, 3])", Value::int(6))]
#[case(
    indoc::indoc! {r#"
        one_dollar = 100000000
        sum([500 * one_dollar])"#},
    Value::int(50_000_000_000)
)]
#[case(indoc::indoc! {r#"
    one = 100
    sum([one, 2])"#}, Value::int(102))]
#[case(indoc! {r"
    a = 2
    b = a * 3
    c = b + 1
    sum([c])"}, Value::int(7))]
// A shadowing binder hides the constant rather than substituting through it: `x` in the
// comprehension body is the element, not the 100 the outer `let` binds.
#[case(indoc::indoc! {r#"
    x = 100
    sum([x * 2 for x in [1, 2, 3]])"#}, Value::int(12))]
fn test_folded_collection_elements(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A definition the body's type reads does not fold, and the program still runs. `^+` records
// what it computed, so `x`'s definition ends up inside the refinement `y`'s type carries
// (`src/ccl/planning/const_fold.rs`, the module docs' "What does not fold").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_discharged_definition_survives_planning() {
    check_scalar(
        indoc! {r#"
            x = 1 ^+ 3
            y = x ^+ 2
            y
        "#},
        Value::int(6),
    );
}

/// An element the fold leaves alone is still rejected, which is what keeps the guard from
/// accepting anything at all. Here the element reads a collection, and the fold stops at
/// the scalar.
#[test]
#[should_panic(expected = "constant folding did not reduce this one")]
fn a_collection_reading_element_is_rejected() {
    run_pipeline(indoc! {r"
        xs = [1, 2]
        sum([sum(xs), 3])"});
}

/// Closed signed floor divisions fold to the greatest integer no larger than the quotient.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum([7 // 2])", 3)]
#[case("sum([(0 - 7) // 2])", -4)]
#[case("sum([7 // (0 - 2)])", -4)]
#[case("sum([(0 - 7) // (0 - 2)])", 3)]
#[case("sum([6 // (0 - 2)])", -3)]
#[case("sum([0 // (0 - 2)])", 0)]
#[case("sum([(-9223372036854775807 - 1) // 3])", -3_074_457_345_618_258_603)]
#[case("sum([1 // (-9223372036854775807 - 1)])", -1)]
fn signed_floor_division_elements_fold(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// An operation with **no result** is left for the runtime, which is where it faults.
///
/// Folding it would answer where the runtime does not: `// 0` panics.
#[test]
#[should_panic(expected = "constant folding did not reduce this one")]
fn an_element_with_no_result_is_rejected() {
    run_pipeline("sum([1 // 0])");
}

/// An element whose `Int` lies outside `i64` folds, as a collection literal's element must: a
/// literal holds an `Int` of any size (`Lit::Int`).
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::product("sum([9223372036854775807 * 2])", (1 << 64) - 2)]
#[case::quotient("sum([(-9223372036854775807 - 1) // (0 - 1)])", 1 << 63)]
fn an_element_past_i64_folds(#[case] code: &str, #[case] expected: i128) {
    check_scalar(code, Value::Int(Int::from(expected)));
}

/// A **compound** constant read inside an element is moved into it before planning, so the
/// element folds.
///
/// Constant folding does not substitute a tuple, a record or a variant
/// (`src/ccl/planning/const_fold.rs`, "What does not fold"). Inlining moves a binding read
/// anywhere inside a list element into the element (`inline_list_element_reads`), so the
/// element reads the tuple itself rather than a binder.
#[test]
fn an_element_built_from_a_compound_constant_folds() {
    check_scalar(
        indoc! {r"
            p = (1, 2)
            sum([p.0 + p.1])"},
        Value::int(3),
    );
}

/// A record constant is moved into the element as a tuple is, and a projection of a record
/// literal is not folded, so the element is rejected.
#[test]
#[should_panic(expected = "constant folding did not reduce this one")]
fn an_element_built_from_a_record_constant_is_rejected() {
    run_pipeline(indoc! {r"
        p = (a=1, b=2)
        sum([p.a + p.b])"});
}

/// A downstream `^+` reading `y` leaves `y`'s literal element foldable: refinement erasure
/// removes the refinement that records `y`'s definition before planning folds it
/// (`src/ccl/planning/const_fold.rs`).
#[test]
fn a_downstream_refined_sum_folds_its_element() {
    check_scalar(
        indoc! {r"
            y = sum([1 + 2, 3])
            z = y ^+ 1
            z"},
        Value::int(7),
    );
}

/// The same program under `+`, which records nothing and leaves the definition foldable.
#[test]
fn an_unrefined_downstream_sum_leaves_the_element_foldable() {
    check_scalar(
        indoc! {r"
            y = sum([1 + 2, 3])
            z = y + 1
            z"},
        Value::int(7),
    );
}

// A UDF parameter annotated as an abstract collection is a *consumer* of a whole
// collection, not a per-element map body. At a concrete call site the UDF inlines and
// beta-reduces, so the abstract witness resolves to the argument's concrete domain and
// the body compiles. Without the `Type::Sigma` arm in `inline::is_iterable_domain` the
// UDF is left un-inlined and the abstract Σ strands at op-conversion.
//
// That inlining is also why a *runtime* witness is not yet reachable from source: it is
// what monomorphizes the parameter back to something op-conversion can iterate
// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc::indoc! {r#"

        def f(c: Collection(Int)):
            sum(c)
        f(box([1, 2, 3]))"#},
    Value::int(6)
)]
#[case(
    indoc::indoc! {r#"

        def f(c: Collection(Int)):
            sum(c)
        f(box([10, 20]))"#},
    Value::int(30)
)]
// A `List(Int)` param — the `UIntRanges` kind — resolves the same way.
#[case(
    indoc::indoc! {r#"

        def f(c: List(Int)):
            sum(c)
        f(box([1, 2, 3]))"#},
    Value::int(6)
)]
#[case(
    indoc::indoc! {r#"

        def f(c: List(Int)):
            sum(c)
        f(box([10, 20, 30]))"#},
    Value::int(60)
)]
fn test_collection_param_consumed(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Arithmetic
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("2 + 3", Value::int(5))]
#[case("4 * 5", Value::int(20))]
#[case("4 - 5", Value::int(-1))]
#[case("1 + 2 - 3 * 4", Value::int(-9))]
#[case("1 + 2 * 3 - 4", Value::int(3))]
#[case("1 + 2 * (3 - 4)", Value::int(-1))]
#[case("7 // 2", Value::int(3))]
// `^+` computes the sum `+` computes; the two differ only in the result type
// (`tests/it/type_check.rs`, `refining_addition_records_the_sum`), and op-conversion
// maps both to the one runtime addition.
#[case("2 ^+ 3", Value::int(5))]
#[case("1 ^+ 2 * 3 - 4", Value::int(3))]
// `**` scales a constant without spelling out the zeroes.
#[case("10 ** 8", Value::int(100_000_000))]
// Parenthesised, an inner `**` is a base rather than an exponent. The other grouping is
// rejected (`an_exponent_not_shown_non_negative_is_rejected`'s `chain`).
#[case("(2 ** 3) ** 2", Value::int(64))]
// Tighter than `*` on either side.
#[case("2 * 3 ** 2", Value::int(18))]
#[case("3 ** 2 * 2", Value::int(18))]
// Tighter than the unary minus on its left: `-(2 ** 2)`.
#[case("-2 ** 2", Value::int(-4))]
fn test_arithmetic(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// **`**` requires a non-negative exponent**, and states it as a refinement.
///
/// A reciprocal has no integer value, so rather than give `a ** -n` one the exponent has to
/// carry `{Int | __elem >= 0}`, and a program that cannot show it is rejected where it is
/// written. That is what leaves the runtime total: computing a reciprocal meant dividing by
/// a magnitude that is zero for `0 ** -n` and, after `i64` overflow, for a large `n` too.
///
/// The demand is **strict** — an `Int` that carries no such refinement is rejected, not
/// admitted — so what compiles is what a program can show.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::literal("2 ** -1")]
#[case::zero_base("0 ** -1")]
// Not a literal, so nothing bounds it: an unrefined `Int` cannot show itself non-negative.
#[case::unrefined(indoc! {r#"
    e = 0 - 1
    2 ** e
"#})]
// A `**` answers a bare `Int`, so a chain is rejected at the inner result rather than
// parsed differently: right-associativity is the parser's, pinned by
// `chl-parser/src/parser.rs`'s `power_precedence_and_associativity`.
#[case::chain("2 ** 3 ** 2")]
fn an_exponent_not_shown_non_negative_is_rejected(#[case] code: &str) {
    check_compile_error(code, "annotated as {Int where _ >= 0}");
}

/// What a program *can* show, which is what the refinement admits.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::literal("2 ** 3", Value::int(8))]
#[case::zero("2 ** 0", Value::int(1))]
// `a ** 0` is `1` for every base, `0` included: the fold seeds at the identity and the
// loop never runs.
#[case::zero_to_the_zero("0 ** 0", Value::int(1))]
// The caller carries the proof, so the body needs none of its own.
#[case::annotated_parameter(
    indoc! {r#"
        def f(e: {Int where _ >= 0}):
            2 ** e

        f(3)
    "#},
    Value::int(8)
)]
fn a_provably_non_negative_exponent_is_accepted(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// BUG: a valid comprehension loses the exponent's non-negative bound after inference.
/// Each source element satisfies the bound, but their joined type is bare `Int`; the
/// post-inference consistency check rejects the mapped call. The expected result is `14`.
/// Remove `should_panic` when fixed; the assertion then checks the language result.
#[test]
#[should_panic(expected = "post-inference produced an invalid tree: [Type mismatch")]
fn bug_comprehension_exponent_loses_its_bound() {
    check_scalar("sum([2 ** x for x in [1, 2, 3]])", Value::int(14));
}

/// A negative element is rejected as a type error, not an internal invariant failure.
#[test]
fn a_negative_comprehension_element_is_rejected_as_an_exponent() {
    check_compile_error(
        "sum([2 ** x for x in [1, 2, -3]])",
        "annotated as {Int where _ >= 0}",
    );
}

/// `Int` arithmetic is exact at every size: a result past `i64` is the integer itself, and
/// one that comes back inside `i64` is an ordinary `Int` again.
///
/// The constants fold to literals of any size; the comprehensions compute every element at run
/// time, and `sum` adds past `i64` too.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::power_at_the_sign_bit("2 ** 63", 1 << 63)]
#[case::power_past_the_width("2 ** 64", 1 << 64)]
#[case::power_of_a_negative("(0 - 3) ** 41", -(3_i128.pow(41)))]
#[case::sum("9223372036854775807 + 1", 1 << 63)]
#[case::difference("(-9223372036854775807 - 1) - 1", -(1 << 63) - 1)]
#[case::product("9223372036854775807 * 9223372036854775807", (i64::MAX as i128) * (i64::MAX as i128))]
#[case::back_inside("(9223372036854775807 + 1) - 2", (i64::MAX - 1) as i128)]
#[case::per_element_sum("sum([x + 1 for x in [9223372036854775807]])", 1 << 63)]
#[case::per_element_product("sum([x * x for x in [-9223372036854775807 - 1]])", 1 << 126)]
#[case::per_element_quotient("sum([x // (0 - 1) for x in [-9223372036854775807 - 1]])", 1 << 63)]
#[case::per_element_power("sum([x ** 70 for x in [2]])", 1 << 70)]
#[case::aggregate("sum([9223372036854775807, 9223372036854775807, 2])", 1 << 64)]
#[case::aggregate_back_inside("sum([9223372036854775807, 1, -2])", (i64::MAX - 1) as i128)]
fn int_arithmetic_is_exact_past_i64(#[case] code: &str, #[case] expected: i128) {
    check_scalar(code, Value::Int(Int::from(expected)));
}

/// An integer literal has no size limit: one written past `i64` is that integer, as a constant,
/// a list element and an operand.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::past_i64("9223372036854775808", "9223372036854775808")]
#[case::negated_to_the_minimum("-9223372036854775808", "-9223372036854775808")]
#[case::sum("9223372036854775808 + 1", "9223372036854775809")]
#[case::back_inside("18446744073709551616 - 18446744073709551615", "1")]
#[case::quotient("18446744073709551616 // 3", "6148914691236517205")]
#[case::product_past_i128(
    "340282366920938463463374607431768211456 * 340282366920938463463374607431768211456",
    "115792089237316195423570985008687907853269984665640564039457584007913129639936"
)]
#[case::element("sum([18446744073709551616, -1])", "18446744073709551615")]
#[case::per_element(
    "sum([x * 2 for x in [340282366920938463463374607431768211456]])",
    "680564733841876926926749214863536422912"
)]
#[case::filter(
    "sum([x for x in [18446744073709551616, 5] if x > 9223372036854775807])",
    "18446744073709551616"
)]
#[case::binding(
    indoc! {"
        big = 18446744073709551616
        big - 1
    "},
    "18446744073709551615"
)]
fn an_integer_literal_has_no_size_limit(#[case] code: &str, #[case] expected: &str) {
    check_scalar(code, Value::Int(expected.parse().unwrap()));
}

/// Literals past `i64` compare by value, against each other and against small integers.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::greater("9223372036854775808 > 9223372036854775807", true)]
#[case::equal("18446744073709551616 == 2 ** 64", true)]
#[case::negative_below("-18446744073709551616 < 0 - 9223372036854775807", true)]
fn a_literal_past_i64_compares_by_value(#[case] code: &str, #[case] expected: bool) {
    check_scalar(code, Value::Bool(expected));
}

/// A constant whose value is larger than constant folding builds is computed at run time, and
/// is the same integer: `2 ** 1000000` has a million bits, past the fold's cap
/// (`src/ccl/planning/const_fold.rs`, "What does not fold").
#[rstest]
#[timeout(Duration::from_secs(10))]
fn a_constant_past_the_fold_cap_is_computed_at_run_time() {
    check_scalar("2 ** 1000000 // 2 ** 999999", Value::int(2));
}

// ---------------------------------------------------------------------------
// Comparisons
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("1 == 1", Value::Bool(true))]
#[case("'a' == 'b'", Value::Bool(false))]
#[case("1 != 1", Value::Bool(false))]
#[case("'a' != 'b'", Value::Bool(true))]
#[case("2 > 1", Value::Bool(true))]
#[case("'a' < 'b'", Value::Bool(true))]
#[case("True != False", Value::Bool(true))]
#[case("True == True", Value::Bool(true))]
fn test_compare(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Boolean operations
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("True & True", Value::Bool(true))]
#[case("True | False", Value::Bool(true))]
#[case("True ^ True", Value::Bool(false))]
#[case("True and False", Value::Bool(false))]
#[case("True or False", Value::Bool(true))]
fn test_bool_ops(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// The same operators with one operand computed **per element**, so no constant reaches the
// fold and the tile operator runs.
//
// Every case above folds to its result at compile time. The fold and the `BinOp` operator
// share one kernel (`src/scalar_ops.rs`), but only the operator reaches it through
// `apply_binop_column`'s dispatch, so without these that dispatch is unexercised for these
// operators.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("sum([1 for x in [1, 2, 3] if (x > 1) ^ True])", Value::int(1))]
#[case("sum([1 for x in [1, 2, 3] if (x > 1) & True])", Value::int(2))]
#[case("sum([1 for x in [1, 2, 3] if (x > 1) | False])", Value::int(2))]
fn test_bool_ops_on_computed_operands(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The arithmetic and comparison operators at **run time**, for the same reason as the
/// booleans above: `test_arithmetic` and `test_compare` fold to their answers, so without
/// these nothing reaches `apply_binop_column`'s dispatch for them.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::sub("sum([x - 1 for x in [1, 2, 3]])", Value::int(3))]
#[case::mul("sum([x * 2 for x in [1, 2, 3]])", Value::int(12))]
#[case::floor_div("sum([x // 2 for x in [2, 4, 6]])", Value::int(6))]
#[case::pow("sum([x ** 2 for x in [1, 2, 3]])", Value::int(14))]
#[case::add("sum([x + 10 for x in [1, 2]])", Value::int(23))]
#[case::concat(r#"sum([1 for x in ["a", "b"] if x + "!" == "a!"])"#, Value::int(1))]
#[case::string_order(r#"sum([1 for x in ["a", "b"] if x < "b"])"#, Value::int(1))]
#[case::int_order("sum([1 for x in [1, 2, 3] if x >= 2])", Value::int(2))]
fn arithmetic_and_comparison_on_computed_operands(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Collection union (`++`)
// ---------------------------------------------------------------------------

/// `[1, 2, 3] ++ [4, 5]` produces a Function with a discriminated-union
/// domain and the concatenated integer codomains.
#[rstest]
#[case(
    "[1, 2, 3] ++ [4, 5]",
    Tile::data_function(Tile::positional_union(&[0, 0, 0, 1, 1], vec![
                Tile::from_indices(vec![0, 1, 2]),
                Tile::from_indices(vec![0, 1]),
            ]), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4, 5]))), Predicate::over_every_tag(TagMap::from_positional(vec![Predicate::True, Predicate::True])), BitSet::new()))]
#[case(
    "x = [1, 2]; x ++ x ++ x",
    Tile::data_function(Tile::positional_union(&[0, 0, 1, 1, 2, 2], vec![
                Tile::from_indices(vec![0, 1]),
                Tile::from_indices(vec![0, 1]),
                Tile::from_indices(vec![0, 1]),

            ]), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 1, 2, 1, 2]))), Predicate::over_every_tag(TagMap::from_positional(vec![Predicate::True, Predicate::True, Predicate::True])), BitSet::new()))]
#[case(
    "x = [1, 2]; y = x ++ x ++ x; y",
    Tile::data_function(Tile::positional_union(&[0, 0, 1, 1, 2, 2], vec![
                Tile::from_indices(vec![0, 1]),
                Tile::from_indices(vec![0, 1]),
                Tile::from_indices(vec![0, 1]),

            ]), Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 1, 2, 1, 2]))), Predicate::over_every_tag(TagMap::from_positional(vec![Predicate::True, Predicate::True, Predicate::True])), BitSet::new()))]
#[case("sum([1] ++ [2])", Tile::Scalar(ColumnValue::ints(vec![3])))]
#[case("sum([1 for y in [1] ++ [2]])", Tile::Scalar(ColumnValue::ints(vec![2])))]
#[case("sum([1 for y in [1] ++ [2] ++ [3]])", Tile::Scalar(ColumnValue::ints(vec![3])))]
#[case("sum([1] ++ [2] ++ [3])", Tile::Scalar(ColumnValue::ints(vec![6])))]
fn test_unions(#[case] code: &str, #[case] expected: Tile) {
    let result = run_pipeline(code);
    assert_eq!(result, expected);
}

/// A union-domained collection **read at a projected index**, what a `++` generator beside
/// a second generator lowers to. Inline, the union sits in the generator's lookup position,
/// so op-conversion is handed a **fed** copairing and rejects it by name
/// (`union_operand_ops`). Per-combination realization of a conditional collection copies the
/// whole site per arm-tuple so that every generator's domain is a plain range, and never
/// needs this.
#[test]
#[should_panic(expected = "a fed copairing: its arms are over distinct index sets")]
fn an_inline_union_generator_beside_a_second_generator() {
    check_scalar(
        "sum([x + y for x in ([1, 2] ++ [3, 4]) for y in [10, 20]])",
        Value::int(140),
    );
}

/// The `let`-bound spelling of [`an_inline_union_generator_beside_a_second_generator`],
/// which looks the collection up through the `Var`/`FanOut` path: the product's key column
/// is union-tagged, and `transform_by_map` matches each tagged key as one value.
#[test]
fn a_let_bound_union_generator_beside_a_second_generator() {
    check_scalar(
        indoc! {r"
            xs = [1, 2] ++ [3, 4]
            sum([x + y for x in xs for y in [10, 20]])"},
        Value::int(140),
    );
}

/// A `++` whose arm is filtered, iterated by a consumer that reads no element. The consumer
/// iterates the union's keys, and those are each arm's keys, a filtered arm's restricted by its
/// filter.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::comprehension("sum([1 for y in [z for z in [1] if z > 2] ++ [7]])", Value::int(1))]
#[case::beside_a_second_generator(
    "sum([1 for a in [z for z in [1] if z > 2] ++ [7] for b in [1, 2]])",
    Value::int(2)
)]
#[case::twice(
    indoc! {r"
        xs = [z for z in [1, 5] if z > 2] ++ [7]
        sum([1 for a in xs for b in xs])"},
    Value::int(4)
)]
fn a_union_s_keys_are_its_arms_keys(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// The loop form of [`a_union_s_keys_are_its_arms_keys`], with both arms filtered.
#[test]
fn a_loop_over_a_union_of_filtered_arms_runs_at_the_kept_keys() {
    check_sink(
        indoc! {r"
            out = test_sink()
            xs = [z for z in [1, 5] if z > 2] ++ [z for z in [3, 9] if z < 4]
            for x in xs:
                out << 5"},
        "[`0(1): 5, `1(0): 5]",
    );
}

// ---------------------------------------------------------------------------
// Let bindings
// ---------------------------------------------------------------------------
//
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("x = 2; x", Value::int(2))]
#[case("x = 2; y = x; y", Value::int(2))]
#[case("x = 2; y = x; y + x + 1", Value::int(5))]
fn test_let_bindings(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// Augmented assignment
// ---------------------------------------------------------------------------
#[rstest]
#[timeout(Duration::from_secs(10))]
// `+=` and friends are mutable writes: the target must be introduced mutable with
// `:=` (a `+=` to a plain `=` binding is a "not a mutable" error, never a shadow).
#[case(indoc::indoc! {r#"
    x := 0
    x += 1
    x"#}, Value::int(1))]
#[case(indoc::indoc! {r#"
    x := 10
    x -= 3
    x"#}, Value::int(7))]
#[case(indoc::indoc! {r#"
    x := 2
    x *= 5
    x"#}, Value::int(10))]
#[case(indoc::indoc! {r#"
    x := 7
    x //= 2
    x"#}, Value::int(3))]
// Chained augmented assignments accumulate correctly.
#[case(indoc::indoc! {r#"
    x := 0
    x += 1
    x += 2
    x"#}, Value::int(3))]
// Mix of an immutable `=` binding and a mutable `+=`: the plain local `y` is read
// into the mutable-variable update. (A pre-mutation *snapshot* of the mutable variable — `y: Int = x`
// before `x += 4` — is deliberately not tested here: a top-level mutable read
// currently resolves to the mutable variable's final value, so point-in-time snapshots are
// a separate concern from this write-lowering path.)
#[case(indoc::indoc! {r#"
    x := 0
    y = 10
    x += y
    x"#}, Value::int(10))]
fn test_augmented_assignment(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// ---------------------------------------------------------------------------
// More Let bindings
// ---------------------------------------------------------------------------
#[rstest]
#[timeout(Duration::from_secs(10))]
// A comprehension bound to a name, then iterated by a second comprehension. The binding
// is collection-valued, so what the body reads is a data function rather than a scalar —
// the shape the `let`-in-`lambda` rule and kind inference had to reach before this could
// compile without first-class functions.
#[case("x = [x for x in [1,2,3]]; [y for y in x]", make_int_list(&[1,2,3]))]
fn test_let_nonscalar(#[case] code: &str, #[case] expected: Tile) {
    check_tile(code, expected);
}

// ---------------------------------------------------------------------------
// Tuples / record fields
// ---------------------------------------------------------------------------
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    "('a', 1)",
    make_tuple(&[Value::String("a".into()), Value::int(1)])
)]
#[case("('a', 1).0", Value::String("a".into()))]
#[case("('a', 1).1", Value::int(1))]
#[case("x = ('a', 1); x.0", Value::String("a".into()))]
// A positional key and a named one are the same operation, so they compose freely.
#[case("r = (p=('a', 1), q=2); r.p.1", Value::int(1))]
#[case("t = ((1, 2), 3); t.0.1", Value::int(2))]
fn test_tuples(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A tuple pattern binds each name to its position, with or without parentheses, at any depth.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case("a, b = (1, 2); a * 10 + b", Value::int(12))]
#[case("(a, b) = (1, 2); a * 10 + b", Value::int(12))]
#[case("(a, (b, c)) = (1, (2, 3)); a * 100 + b * 10 + c", Value::int(123))]
#[case("a, (b, c) = (1, (2, 3)); a * 100 + b * 10 + c", Value::int(123))]
// Every element is read before any name binds, so a swap reads the old values.
#[case("a, b = (1, 2); b, a = (a, b); a * 10 + b", Value::int(21))]
// A value that is not a tuple literal is taken apart by projection.
#[case(
    "t = (1, (2, 3)); a, (b, c) = t; a * 100 + b * 10 + c",
    Value::int(123)
)]
#[case(
    indoc! {"
        def f(n):
            (n, n + 1)
        a, b = f(5)
        a * 10 + b
    "},
    Value::int(56),
)]
// A feed place read out of a tuple is the channel it names, whether the tuple is taken apart
// where it is written or bound to a name first.
#[case("out: Feed(_); o, k = (out, 3); out << k; sum(o)", Value::int(3))]
#[case(
    "out: Feed(_); t = (1, (2, out)); o = t.1.1; out << t.0; sum(o)",
    Value::int(1)
)]
#[case(
    "out: Feed(_); t = (1, (2, out)); a, (b, o) = t; out << a + b; sum(o)",
    Value::int(3)
)]
// A pattern binds in a loop body, a function body and a transaction block as at the top level.
#[case(
    indoc! {"
        t := 0
        for x in [1, 2]:
            a, b = (x, x * 10)
            t += a + b
        t
    "},
    Value::int(33)
)]
#[case(
    indoc! {"
        out: Feed(_)
        for x in [1, 2]:
            a, b = (x, 10)
            out << a * b
        sum(out)
    "},
    Value::int(30)
)]
#[case(
    indoc! {"
        def f(p):
            a, b = p
            a * 10 + b
        f((1, 2))
    "},
    Value::int(12)
)]
// A constructor pattern takes its component apart.
#[case(
    indoc! {"
        type Price = Int
        (Price::new(p), q) = (Price::new(3), 4)
        p * 10 + q
    "},
    Value::int(34)
)]
fn test_tuple_patterns(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A tuple pattern takes apart a tuple of exactly its width, literal or not
/// (`docs/chl-spec.md`, "Tuple width").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_wider_literal(indoc::indoc! {r#"
    a, b = (1, 2, 3)
    a
    "#}, 2, 3)]
#[case::a_wider_value(indoc::indoc! {r#"
    t = (1, 2, 3)
    a, b = t
    a
    "#}, 2, 3)]
#[case::a_narrower_value(indoc::indoc! {r#"
    t = (1, 2)
    a, b, c = t
    a
    "#}, 3, 2)]
fn a_tuple_pattern_takes_apart_a_tuple_of_its_width(
    #[case] code: &str,
    #[case] pattern: usize,
    #[case] value: usize,
) {
    check_compile_error(
        code,
        &format!(
            "A pattern of {pattern} positions takes apart a {pattern}-tuple, \
             but the value is a {value}-tuple"
        ),
    );
}

/// A tuple pattern taking apart a value that is no tuple is refused, naming the tuple the
/// pattern takes apart.
#[test]
fn a_tuple_pattern_over_a_scalar_names_the_tuple_it_takes_apart() {
    check_compile_error(
        indoc::indoc! {r#"
            a, b = 5
            a
            "#},
        "A pattern of 2 positions takes apart a 2-tuple, but the value is {Int where _ == 5}",
    );
}

/// A name a destructuring pattern binds is a binding like any other to a loop's mutation
/// check: a loop rebinding with `=` a name a pattern bound above it, and a pattern in a loop
/// binding a name bound above, are each refused and point at `:=` (`docs/chl-spec.md`,
/// "4.6 `for` — iteration").
#[rstest]
#[case::bound_above_by_a_tuple_pattern(indoc! {"
    a, b = (0, 0)
    for x in [1, 2]:
        a = x
    a
"})]
#[case::rebound_by_a_tuple_pattern(indoc! {"
    a = 0
    for x in [1, 2]:
        a, b = (x, x)
    a
"})]
#[case::bound_above_by_a_constructor_pattern(indoc! {"
    type P = Int
    P::new(a) = P::new(0)
    for x in [1, 2]:
        a = x
    a
"})]
#[case::rebound_by_a_constructor_pattern(indoc! {"
    type P = Int
    a = 0
    for x in [1, 2]:
        P::new(a) = P::new(x)
    a
"})]
fn a_pattern_s_names_are_a_loop_s_outer_bindings(#[case] code: &str) {
    check_compile_error(code, "assignment to `a` is mutation");
}

/// The wildcard binds nothing, so a loop's `_ = …` rebinds nothing a pattern above bound.
#[test]
fn a_wildcard_is_no_outer_binding_of_a_loop() {
    check_scalar(
        indoc! {"
            a, _ = (1, 2)
            out: Feed(_)
            for x in [1, 2]:
                _ = x
                out << x
            a + sum(out)
        "},
        Value::int(4),
    );
}

/// `_ := e` declares no mutable variable, so a loop body may hold one, and the call it binds
/// still writes through its `Mut` parameter.
#[test]
fn a_mutable_assignment_to_the_wildcard_declares_nothing() {
    check_scalar(
        indoc! {"
            def bump(c: Mut(Int)):
                c += 1
            x := 0
            _ := 0
            for i in [1, 2, 3]:
                _ := bump(&x)
            x
        "},
        Value::int(3),
    );
}

/// A pattern binds each name once, at every binder.
#[rstest]
#[case::assignment(indoc::indoc! {r#"
    a, a = (1, 2)
    a"#})]
#[case::for_binder(indoc::indoc! {r#"
    total := 0
    for a, a in [(1, 2)]:
        total += a
    total"#})]
#[case::comprehension("sum([a for a, a in [(1, 2)]])")]
#[case::under_a_constructor(indoc::indoc! {r#"
    type P = Int
    sum([a for (a, P::new(a)) in [(1, P::new(2))]])"#})]
fn a_pattern_binding_a_name_twice_is_refused(#[case] code: &str) {
    check_compile_error(code, "`a` is bound twice in this pattern");
}

// A `for` binder and a comprehension binder take a pattern, with or without parentheses, at any
// depth, and `_` binds nothing.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case(
    indoc! {"
        total := 0
        for (a, b) in [(1, 10), (2, 20)]:
            total += a * b
        total
    "},
    Value::int(50)
)]
#[case(
    indoc! {"
        out: Feed(_)
        for k, v in [(1, 10), (2, 20)]:
            out << k + v
        sum(out)
    "},
    Value::int(33)
)]
#[case(
    indoc! {"
        total := 0
        for _ in [7, 8, 9]:
            total += 1
        total
    "},
    Value::int(3)
)]
#[case(
    indoc! {"
        def pair_sums(ps):
            for (a, b) in ps:
                yield a + b
        sum(pair_sums([(1, 2), (3, 4)]))
    "},
    Value::int(10)
)]
// A pattern's names are the loop's, so `a` shadows the mutable variable it spells over the
// body and leaves it unwritten.
#[case(
    indoc! {"
        a := 100
        total := 0
        for a, (_, c) in [(1, (5, 10)), (2, (6, 20))]:
            total += a + c
        total + a
    "},
    Value::int(133)
)]
#[case("sum([a * b for (a, b) in [(1, 10), (2, 20)]])", Value::int(50))]
#[case("sum([k + v for k, v in [(1, 10), (2, 20)] if k > 1])", Value::int(22))]
#[case("sum([a * b for a, b in [(1, 10), (2, 20)]])", Value::int(50))]
#[case("sum([1 for _ in [7, 8, 9]])", Value::int(3))]
// A later generator rebinding a pattern's name shadows it there.
#[case(
    "ys = [100, 200]; sum([a + b for (a, b) in [(1, 10)] for a in ys])",
    Value::int(320)
)]
#[case("_, b = (1, 2); b", Value::int(2))]
// A type with one constructor matches every value, so its constructor pattern is a binder.
#[case(
    indoc! {"
        type Price = {Int where _ >= 0}
        total := 0
        for Price::new(c) in [Price::new(3), Price::new(4)]:
            total += c
        total
    "},
    Value::int(7)
)]
#[case(
    indoc! {"
        type Price = {Int where _ >= 0}
        sum([c for Price::new(c) in [Price::new(3), Price::new(4)] if c > 3])
    "},
    Value::int(4)
)]
// A pattern binder on an inner loop and on an inner generator, whose guard reads both binders.
#[case(
    indoc! {"
        total := 0
        for x in [1, 2]:
            for (a, b) in [(1, 10), (2, 20)]:
                total += a * b + x
        total
    "},
    Value::int(106)
)]
#[case(
    "sum([a * b + c for c in [1, 2] for (a, b) in [(1, 10), (2, 20)] if a < c])",
    Value::int(12)
)]
fn test_binder_patterns(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

// A conditional collection consumed by `sum` (`sum([1,2] if c else [1,2,3])`)
// type-checks as a Σ (the consumer's kind variable pinned by it) and *compiles* via
// value-`Case` fan-out — see `conditionals.rs` for the end-to-end
// compile-and-run coverage.

// ---------------------------------------------------------------------------
// List literal elements are constants
// ---------------------------------------------------------------------------

/// Compile `body` as the statements of a program feeding `out`, and answer its rendered
/// compile errors, or `None` if it compiles.
fn list_element_errors(body: &str) -> Option<String> {
    let code = indoc::formatdoc!(
        r#"
        out: Feed(_)
        {}
        out
        "#,
        body.trim_end()
    );
    let mut ctx = cambra::ccl::context::GlobalContext::default();
    let loaded = cambra::ccl::load::LoadedProgram::test(&code);
    match cambra::ccl::context::compile_program(&mut ctx, &loaded) {
        Ok(_) => None,
        Err(errs) => Some(cambra::ccl::context::render_errors(&errs, loaded.sources())),
    }
}

/// An element that varies when the program runs is refused, naming the variable it varies with
/// where the program wrote one. A mutable variable's read reaches the check as a read of the
/// loop's accumulator record, which no name of the program's spells, so that refusal names
/// none. Neither does one under two generators: lambda elimination reads the outer one through
/// the pair it makes of the two binders, `__pair.0`.
#[rstest]
#[case::loop_variable(indoc! {"
    for x in [1, 2]:
        out << [x, x * 10]
"}, Some("x"))]
#[case::comprehension_variable("out << [[x] for x in [1, 2]]\n", Some("x"))]
#[case::local_computed_from_the_loop_variable(indoc! {"
    for x in [1, 2]:
        y = x * 2
        out << [y]
"}, Some("x"))]
#[case::binding_inside_a_block(indoc! {"
    c = 3 > 2
    for x in [1, 2]:
        y = if c:
                d = x * 2
                d
            else:
                0
        out << [y]
"}, Some("x"))]
#[case::def_capturing_the_loop_variable(indoc! {"
    for x in [1, 2]:
        def h(k):
            x + k
        out << [h(1)]
"}, Some("x"))]
#[case::def_parameter_passed_the_loop_variable(indoc! {"
    def f(n):
        [n, 1]
    for x in [1, 2]:
        out << sum(f(x))
"}, Some("x"))]
#[case::mutable_written_in_the_loop(indoc! {"
    acc := 0
    for x in [1, 2]:
        acc := acc + x
        out << [acc]
"}, None)]
#[case::transactional_variable_written_in_the_block(indoc! {"
    q: Cell(Int) := 0
    with begin():
        q := q + 1
        out << [q, 1]
"}, None)]
#[case::a_source_chosen_by_an_outer_generator(
    "out << [[x for x in xs] for y in [1, 2] for xs in [box([1]) if y > 1 else box([1, 2])]]\n",
    None
)]
#[case::a_row_read_by_an_inner_generator(
    "out << [x for y in [1, 2] for xs in [box([y, 2])] for x in xs]\n",
    None
)]
fn a_varying_list_element_is_refused(#[case] body: &str, #[case] varies_with: Option<&str>) {
    let rendered = list_element_errors(body).expect("the program is refused");
    let expected = match varies_with {
        Some(name) => {
            format!("a list element must be a constant, but this one varies with `{name}`")
        }
        None => "a list element must be a constant, but this one varies\n".to_string(),
    };
    assert!(rendered.contains(&expected), "{rendered}");
}

/// An element that does not vary when the program runs is not refused as varying, whatever names
/// it reads. Some of these programs fail later for another reason: a list literal fed inside a
/// loop is not planned yet (`a_per_element_record_holding_a_list_literal_is_not_yet_planned`).
#[rstest]
#[case::constant_elements_in_a_loop(indoc! {"
    for x in [1, 2]:
        out << [1, 2]
"})]
#[case::shadowed_loop_variable(indoc! {"
    for x in [1, 2]:
        x = 1
        out << [x]
"})]
#[case::accumulator_after_its_loop(indoc! {"
    acc := 0
    for x in [1, 2]:
        acc := acc + x
    out << [acc]
"})]
#[case::def_capturing_nothing(indoc! {"
    for x in [1, 2]:
        def h(k):
            k + 1
        out << [h(1)]
"})]
#[case::match_payload_shadowing_the_loop_variable(indoc! {"
    for x in [1, 2]:
        y = (match `some(5): case `some(x): x)
        out << [y]
"})]
#[case::def_parameter_passed_a_constant(indoc! {"
    def f(n):
        [n, 1]
    out << sum(f(3))
"})]
fn a_constant_list_element_is_not_refused_as_varying(#[case] body: &str) {
    let rendered = list_element_errors(body).unwrap_or_default();
    assert!(
        !rendered.contains("a list element must be a constant, but this one varies"),
        "{rendered}"
    );
}

/// A filter holds at every use of a definition generic in the collection it filters: each
/// instantiation keeps its own rows, a nested filter keeps both predicates, and a `let`-bound
/// filtered collection filtered again keeps the outer filter
/// (`src/ccl/design/type-inference.md`, "A variable base takes a guarded bound").
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::two_instantiations(
    indoc! {"
        def keep_big(xs):
            [x for x in xs if x > 1]
        sum(keep_big([1, 2, 3])) + sum(keep_big([5, 6]))
    "},
    16
)]
#[case::a_nested_filter_in_a_definition(
    indoc! {"
        def nested(xs):
            ys = [x for x in xs if x > 1]
            [y for y in ys if y < 5]
        sum(nested([1, 2, 3, 6])) + sum(nested([4, 5]))
    "},
    9
)]
#[case::a_let_bound_nested_filter(
    indoc! {"
        xs = [1, 2, 3, 6]
        ys = [x for x in xs if x > 1]
        zs = [y for y in ys if y < 5]
        sum(zs)
    "},
    5
)]
fn a_filter_holds_at_each_use_of_a_generic_definition(#[case] code: &str, #[case] expected: i64) {
    check_scalar(code, Value::int(expected));
}

/// A definition generic in two collections it joins refuses a call passing them differently
/// filtered: the instantiation's domains are compared where they meet.
#[test]
fn a_generic_join_refuses_differently_filtered_arguments_at_the_call() {
    check_compile_error(
        indoc! {"
            def pick(c: Bool, a, b) => Int:
                sum(a if c else b)
            xs = [1, 2, 3]
            pick(1 > 0, [x for x in xs if x > 1], [x for x in xs if x > 2])
        "},
        "Collection domains have no common answer",
    );
}

#[rstest]
#[case::refined_record(indoc! {r#"
    m: Map({x: Int, y: Int}, Int) = box(map([(x=1, y=2): 10]))
    out = test_sink()
    out << sum(m)
"#}, "[(): 10]")]
#[case::range(indoc! {r#"
    m: Map(Int, Int) = box([10, 20])
    out = test_sink()
    out << sum(m)
"#}, "[(): 30]")]
#[case::a_list_or_a_map(indoc! {r#"
    def pick(c: Bool) => Map(Int, Int):
        box([10, 20]) if c else box(map([-1: 30]))
    out = test_sink()
    out << sum(pick(True)) * 100 + sum(pick(False))
"#}, "[(): 3030]")]
#[case::a_list_in_a_tuple(indoc! {r#"
    m: Map(Int, Int) = box([10, 20])
    p = (m, 1)
    out = test_sink()
    out << sum(p.0) + p.1
"#}, "[(): 31]")]
#[case::a_list_written_at_a_negative_key(indoc! {r#"
    m: Mut(Map(Int, Int)) := box([10, 20])
    m[-1] := 7
    out = test_sink()
    out << sum(m)
"#}, "[(): 37]")]
#[case::later_refinement(indoc! {r#"
    m: Mut(Map(_, Int)) := box(map([(x=1): 10]))
    m := box(map([(x=2): 20]))
    out = test_sink()
    out << sum(m)
"#}, "[(): 20]")]
#[case::abstract_list(indoc! {r#"
    def as_map(xs: List(Int)):
        m: Map(Int, Int) = xs
        sum(m)
    out = test_sink()
    out << as_map(box([10, 20]))
"#}, "[(): 30]")]
#[case::mixed_demands(indoc! {r#"
    def total(xs):
        a: List(Int) = xs
        m: Map(Int, Int) = xs
        sum(a) + sum(m)
    out = test_sink()
    out << total(box([10, 20]))
"#}, "[(): 60]")]
#[case::generic_later_refinement(indoc! {r#"
    def last(k1, k2):
        m: Mut(Map(_, Int)) := box(map([k1: 10]))
        m := box(map([k2: 20]))
        sum(m)
    out = test_sink()
    out << last((x=1), (x=2))
"#}, "[(): 20]")]
#[case::variant_arm_subset(indoc! {r#"
    m: Map({`red | `green}, Int) = box(map([`red: 10]))
    out = test_sink()
    out << sum(m)
"#}, "[(): 10]")]
#[case::variant_payloads(indoc! {r#"
    m: Map({`a{x: Int} | `b}, Int) = box(map([`a((x=1)): 10, `b: 5]))
    out = test_sink()
    out << sum(m)
"#}, "[(): 15]")]
#[case::inferred_variant_key_with_later_write(indoc! {r#"
    m: Mut(Map(_, Int)) := box(map([`red: 10]))
    m := box(map([`green: 20]))
    out = test_sink()
    out << sum(m)
"#}, "[(): 20]")]
fn map_key_witness_admits_refinements(#[case] code: &str, #[case] expected: &str) {
    check_sink(code, expected);
}

#[rstest]
#[case::extra_field(indoc! {r#"
    m: Map({x: Int}, Int) = box(map([(x=1, y=2): 10]))
    sum(m)
"#}, Some("has no field `y`"))]
#[case::nested_extra_field(indoc! {r#"
    m: Map({x: {a: Int}}, Int) = box(map([(x=(a=1, b=2)): 10]))
    sum(m)
"#}, Some("has no field `x.b`"))]
#[case::extra_field_in_an_arm(indoc! {r#"
    m: Map({`a{x: Int} | `b}, Int) = box(map([`a((x=1, y=2)): 10]))
    sum(m)
"#}, Some("has no field `a.y`"))]
#[case::parameter(indoc! {r#"
    def total(m: Map({x: Int}, Int)):
        sum(m)
    total(box(map([(x=1, y=2): 10])))
"#}, Some("has no field `y`"))]
#[case::inferred_key_with_later_write(indoc! {r#"
    m: Mut(Map(_, Int)) := box(map([(x=1): 10]))
    m := box(map([(x=1, y=2): 20]))
    sum(m)
"#}, None)]
#[case::generic_inferred_key_with_later_write(indoc! {r#"
    def last(k1, k2):
        m: Mut(Map(_, Int)) := box(map([k1: 10]))
        m := box(map([k2: 20]))
        sum(m)
    last((x=1), (x=1, y=2))
"#}, None)]
fn map_key_witness_rejects_width_subtyping(#[case] code: &str, #[case] note: Option<&str>) {
    let msg = compile_panic(code);
    assert!(
        msg.contains("Type mismatch for collection annotation"),
        "expected a refusal of the map key type, got: {msg}"
    );
    if let Some(note) = note {
        assert!(msg.contains(note), "expected the note {note:?}, got: {msg}");
    }
}

/// A declared type holding a `Map(K, _)` is invariant in `K`, so it does not carry a map over
/// wider record keys to a narrower key type
/// (`docs/chl-spec.md`, "6.3 Direction: collection types [Decided]").
#[test]
fn a_declared_type_holding_a_map_is_invariant_in_its_key() {
    check_compile_error(
        indoc! {r#"
            type Idx(K):
                idx(m: Map(K, Int))

            def total(w: Idx({x: Int})):
                1
            b: Idx({x: Int, y: Int}) = Idx::idx(box(map([(x=1, y=2): 10])))
            total(b)
        "#},
        "has no such field",
    );
}

/// Not compiled yet: a map literal whose keys are records of two widths, under a key type that
/// names the narrower one. The literal's keys join to `{x: Int}` before the key type is checked,
/// so the key type admits them, and the two keys are one key of that type. Compilation panics
/// instead of refusing the program at the literal's key join.
#[test]
fn a_map_literal_with_keys_of_two_record_widths_panics() {
    let msg = compile_panic(indoc! {r#"
        m: Map({x: Int}, Int) = box(map([(x=1): 10, (x=1, y=2): 20]))
        sum(m)
    "#});
    assert!(
        msg.contains("substitution dropped the type of a replaced occurrence"),
        "{msg}"
    );
}

/// The domain of a map literal of two keys, `{Int where _ in [1, 2]}`, refines the key type
/// `{Int where _ > 0}`.
#[test]
fn a_map_literal_of_two_keys_under_a_refined_key_type() {
    check_sink(
        indoc! {r#"
            m: Map({Int where _ > 0}, Int) = box(map([1: 10, 2: 20]))
            out = test_sink()
            out << sum(m)
        "#},
        "[(): 30]",
    );
}

#[test]
fn map_key_witness_mixed_bounded_range_demands_admit_a_shorter_range() {
    check_sink(
        indoc! {r#"
            limit = 3
            def total(xs):
                a: List(Int) = xs
                m: Map({Int where _ < limit}, Int) = xs
                sum(a) + sum(m)
            out = test_sink()
            out << total(box([10, 20]))
        "#},
        "[(): 60]",
    );
}
