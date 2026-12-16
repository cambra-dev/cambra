//! Copying a record with fields replaced or appended: `r.replacing(s)` and `r.appending(s)`,
//! calls of `std`'s `Replaces` and `Appends` (`docs/chl-spec.md`, "Replacing and appending
//! fields").

use std::time::Duration;

use cambra::interpreter::Value;
use indoc::indoc;
use rstest_log::rstest;

use super::helpers::*;

const CONFIG: &str = indoc! {r#"
    Config = {port: Int, host: String, tls: Bool}
    defaults: Config = (port=80, host="localhost", tls=False)
"#};

/// `CONFIG` followed by `body`.
fn with_config(body: &str) -> String {
    format!("{}\n{body}", CONFIG.trim_end())
}

// ---------------------------------------------------------------------------
// Copies a program makes
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::named_fields(
    "defaults.replacing(port=443, tls=True)",
    make_record(&[
        ("port", Value::int(443)),
        ("host", Value::String("localhost".into())),
        ("tls", Value::Bool(true)),
    ]),
)]
#[case::a_record_value(
    indoc! {"
        changes = (port=443)
        defaults.replacing(changes)
    "},
    make_record(&[
        ("port", Value::int(443)),
        ("host", Value::String("localhost".into())),
        ("tls", Value::Bool(false)),
    ]),
)]
#[case::appended_fields(
    r#"defaults.appending(region="eu", zone=2)"#,
    make_record(&[
        ("port", Value::int(80)),
        ("host", Value::String("localhost".into())),
        ("tls", Value::Bool(false)),
        ("region", Value::String("eu".into())),
        ("zone", Value::int(2)),
    ]),
)]
#[case::chained(
    r#"defaults.replacing(port=1).appending(region="eu").port"#,
    Value::int(1)
)]
#[case::the_receivers_type(
    indoc! {"
        secure: Config = defaults.replacing(port=443)
        secure.port
    "},
    Value::int(443),
)]
#[case::through_a_trait_call(
    "summon(Replaces(_, _))::replacing(defaults, (port=5)).port",
    Value::int(5)
)]
#[case::in_a_comprehension(
    indoc! {r#"
        cfgs: List(Config) = box([(port=1, host="a", tls=False), (port=2, host="b", tls=False)])
        sum([c.replacing(port=c.port * 10).port for c in cfgs])
    "#},
    Value::int(30),
)]
#[case::over_no_records(
    indoc! {"
        cfgs: List(Config) = box([])
        sum([c.replacing(port=1).port for c in cfgs])
    "},
    Value::int(0),
)]
#[case::in_a_loop(
    indoc! {"
        cfg: Mut(Config) := defaults
        for i in [1, 2, 3]:
            cfg := cfg.replacing(port=cfg.port + i)
        cfg.port
    "},
    Value::int(86),
)]
// The annotation's check reads the copy as the record it makes, whose `port` is the `443` the
// call writes.
#[case::annotated_narrower_than_the_receiver(
    indoc! {"
        narrow: {port: {Int where _ == 443}, host: String, tls: Bool} = defaults.replacing(port=443)
        narrow.port
    "},
    Value::int(443),
)]
fn copies_a_record(#[case] body: &str, #[case] expected: Value) {
    check_scalar(&with_config(body), expected);
}

/// What a copy's argument may hold, against what the receiver's type states: a value that
/// meets a field's refinement, a tag its variant lists, a whole record for a record field,
/// and a field of a receiver whose type is the join of two literals. The join has the labels
/// the two share, so a label one of them lacks is appended.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_value_meeting_the_fields_refinement(
    indoc! {r#"
        c: {port: {Int where _ > 0}, host: String} = (port=80, host="h")
        c.replacing(port=8080).port
    "#},
    Value::int(8080),
)]
#[case::a_tag_the_variant_lists(
    indoc! {"
        d: {state: {`draft | `sent}} = (state=`draft)
        match d.replacing(state=`sent).state:
            case `draft: 0
            case `sent: 1
    "},
    Value::int(1),
)]
#[case::a_whole_record_field(
    indoc! {"
        r: {a: {x: Int, y: Int}, b: Int} = (a=(x=1, y=2), b=7)
        s = r.replacing(a=(x=3, y=4))
        s.a.x + s.a.y + s.b
    "},
    Value::int(14),
)]
#[case::a_receiver_joined_from_two_literals(
    indoc! {r#"
        c = (port=1, host="a") if True else (port=2, host="b")
        c.replacing(port=3).port
    "#},
    Value::int(3),
)]
#[case::an_appended_record_keeps_its_fields_refinements(
    indoc! {"
        x: {a: {Int where _ > 0}} = (a=1)
        z: {a: {Int where _ > 0}, b: Int} = x.appending(b=2)
        z.a + z.b
    "},
    Value::int(3),
)]
#[case::a_record_refined_as_a_whole_as_the_argument(
    indoc! {r#"
        Range = {{lo: Int, hi: Int} where _.lo <= _.hi}
        r: Range = (lo=1, hi=2)
        x: {lo: Int, hi: Int, name: String} = (lo=0, hi=0, name="a")
        x.replacing(r).hi
    "#},
    Value::int(2),
)]
#[case::a_label_one_joined_record_lacks(
    indoc! {"
        c = (a=1, b=2) if True else (a=3)
        c.appending(b=5).b
    "},
    Value::int(5),
)]
// The check runs under the binders in scope at the call, so it reads `limit`'s value.
#[case::a_fields_refinement_naming_a_value_in_scope(
    indoc! {"
        limit = 10
        c: {n: {Int where _ <= limit}} = (n=1)
        c.replacing(n=3).n
    "},
    Value::int(3),
)]
#[case::a_parameter_meeting_the_fields_refinement(
    indoc! {r#"
        c: {port: {Int where _ > 0}, host: String} = (port=80, host="h")
        def at(n: {Int where _ > 5}):
            c.replacing(port=n)
        at(7).port
    "#},
    Value::int(7),
)]
fn copies_what_the_receivers_type_admits(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A copy holds the fields its type names: a field a value holds beyond its type is not
/// copied, from the receiver or from the argument.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::beyond_the_receivers_type(
    indoc! {r#"
        x: {a: Int} = (a=1, b=2)
        x.appending(b="s")
    "#},
    make_record(&[("a", Value::int(1)), ("b", Value::String("s".into()))]),
)]
#[case::beyond_the_arguments_type(
    indoc! {"
        x: {a: Int, c: Int} = (a=1, c=3)
        s: {c: Int} = (c=30, a=99)
        x.replacing(s)
    "},
    make_record(&[("a", Value::int(1)), ("c", Value::int(30))]),
)]
fn copies_the_fields_its_type_names(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// Generic code states the requirement, or leaves it to its uses unannotated, and a nominal
/// type satisfies the trait through an instance.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_stated_requirement(
    indoc! {r#"
        def with_port(C, cfg: C) => C requires Replaces(C, {port: Int}):
            cfg.replacing(port=443)
        c: {port: Int, host: String} = (port=80, host="h")
        with_port(c).port
    "#},
    Value::int(443),
)]
#[case::a_stated_appends_output(
    indoc! {r#"
        def tag(R, r: R) => t::Output requires t: Appends(R, {region: String}):
            r.appending(region="eu")
        c: {port: Int} = (port=80)
        tag(c).port
    "#},
    Value::int(80),
)]
#[case::an_unannotated_definition(
    indoc! {r#"
        def tag(r):
            r.appending(region="eu").replacing(port=443)
        c: {port: Int, host: String} = (port=80, host="h")
        tag(c).port
    "#},
    Value::int(443),
)]
#[case::a_concrete_copy_under_a_requirement(
    indoc! {r#"
        def f(C, cfg: C) => C requires Replaces(C, {port: Int}):
            d: {port: Int, host: String} = (port=1, host="x")
            cfg.replacing(port=d.replacing(host="y").port)
        c: {port: Int} = (port=80)
        f(c).port
    "#},
    Value::int(1),
)]
#[case::a_nominal_types_instance(
    indoc! {"
        type Price:
            cents_of(c: Int)

        instance Replaces(Price, Price):
            def replacing(a, b):
                b

        match Price::cents_of(1).replacing(Price::cents_of(2)):
            case Price::cents_of(c): c
    "},
    Value::int(2),
)]
// Each use's copy is checked with the argument read as the record the definition writes.
#[case::a_requirement_stating_a_fields_refinement(
    indoc! {"
        def zero(C, i: C) => C requires Replaces(C, {cost: {Int where _ == 0}}):
            i.replacing(cost=0)
        i: {cost: {Int where _ >= 0}} = (cost=4)
        zero(i).cost
    "},
    Value::int(0),
)]
// The receiver is the record a call passes, with every field it has, though the body reads one.
#[case::an_unannotated_copy_replacing_a_field_the_body_does_not_read(
    indoc! {"
        defaults: {port: Int, host: Int} = (port=80, host=7)
        def f(d, s):
            d.replacing(s).port
        f(defaults, (host=3))
    "},
    Value::int(80),
)]
#[case::an_unannotated_copy_used_at_two_argument_types(
    indoc! {"
        defaults: {port: Int, host: Int} = (port=80, host=7)
        def f(d, s):
            d.replacing(s).port
        f(defaults, (port=1)) + f(defaults, (host=3))
    "},
    Value::int(81),
)]
#[case::an_unannotated_copy_through_another_function(
    indoc! {"
        defaults: {port: Int, host: Int} = (port=80, host=7)
        def inner(a, b):
            a.replacing(b)
        def f(d, s):
            inner(d, s).port
        f(defaults, (host=3))
    "},
    Value::int(80),
)]
#[case::an_unannotated_appending_beside_a_read_of_the_receiver(
    indoc! {"
        defaults: {port: Int, host: Int} = (port=80, host=7)
        def f(d, s):
            y = d.port
            d.appending(s).x + y
        f(defaults, (x=3))
    "},
    Value::int(83),
)]
// A stated requirement leaves the receiver at the record each use passes, refinements included,
// so one definition's copy is checked per use: `5` meets the field refinement one use's record
// has, and `200` is a value of the unrefined field another's has.
#[case::a_value_meeting_the_field_refinement_a_use_passes(
    indoc! {"
        def bump(C, i: C) => C requires Replaces(C, {cost: Int}):
            i.replacing(cost=5)
        c: {cost: {Int where _ < 100}} = (cost=4)
        d: {cost: Int} = (cost=4)
        bump(c).cost + bump(d).cost
    "},
    Value::int(10),
)]
#[case::a_value_a_refined_use_would_refuse_at_an_unrefined_use(
    indoc! {"
        def bump(C, i: C) => C requires Replaces(C, {cost: Int}):
            i.replacing(cost=200)
        d: {cost: Int} = (cost=4)
        bump(d).cost
    "},
    Value::int(200),
)]
fn copies_in_generic_code(#[case] code: &str, #[case] expected: Value) {
    check_scalar(code, expected);
}

/// A copy applied in place runs beside another read of its receiver: the record coalescing builds
/// names each field's read, as A-normalization names a record's a program writes
/// (`src/ccl/design/type-inference.md`, "A record copy is answered off the table"). The last two
/// cases are the same values bound or built by hand.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::replacing("defaults.replacing(port=1).port + defaults.port", Value::int(81))]
#[case::appending("defaults.appending(x=1).x + defaults.host", Value::int(8))]
#[case::in_a_function(
    indoc! {"
        def f(d: Config) => Int:
            d.replacing(port=1).port + d.port
        f(defaults)
    "},
    Value::int(81),
)]
#[case::a_bound_copy(
    indoc! {"
        c = defaults.replacing(port=1)
        c.port + defaults.port
    "},
    Value::int(81),
)]
#[case::a_record_built_in_place(
    "(host=defaults.host, port=1).port + defaults.port",
    Value::int(81)
)]
fn copies_a_record_beside_a_read_of_its_receiver(#[case] body: &str, #[case] expected: Value) {
    let prelude = indoc! {"
        Config = {port: Int, host: Int}
        defaults: Config = (port=80, host=7)
    "};
    check_scalar(&format!("{prelude}{body}"), expected);
}

// ---------------------------------------------------------------------------
// Copies a program is refused
// ---------------------------------------------------------------------------

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::replacing_a_field_the_receiver_lacks(
    r#"defaults.replacing(user="u")"#,
    "`.replacing(…)` replaces fields its receiver has, and `{host: String, port: Int, tls: Bool}` \
     has no field `user`; `.appending(…)` adds a field"
)]
#[case::appending_a_field_the_receiver_has(
    "defaults.appending(port=80)",
    "`.appending(…)` adds fields its receiver lacks, and `{host: String, port: Int, tls: Bool}` \
     has the field `port`; `.replacing(…)` replaces a field"
)]
#[case::a_field_of_another_type(
    r#"defaults.replacing(port="443")"#,
    "Type mismatch for Replaces::replacing: expected Int, found String"
)]
#[case::no_record(
    "defaults.replacing()",
    "`.replacing(…)` takes one record, and this call passes 0 arguments"
)]
#[case::two_records(
    "defaults.replacing((port=1), (port=2))",
    "`.replacing(…)` takes one record, and this call passes 2 arguments"
)]
fn refuses_a_copy_of_config(#[case] body: &str, #[case] message: &str) {
    check_compile_error(&with_config(body), message);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_literals_singleton(
    indoc! {"
        cfg = (port=80)
        cfg.replacing(port=8080)
    "},
    "Type mismatch for Replaces::replacing: expected {Int where _ == 80}, found {Int where _ == 8080}"
)]
#[case::a_tag_the_variant_does_not_list(
    indoc! {"
        d = (state=`draft)
        d.replacing(state=`sent)
    "},
    "(variant tag .sent not accepted)"
)]
#[case::a_value_outside_the_fields_refinement(
    indoc! {r#"
        c: {port: {Int where _ > 0}, host: String} = (port=80, host="h")
        c.replacing(port=0)
    "#},
    "Type mismatch for Replaces::replacing: expected {Int where _ > 0}, found {Int where _ == 0}"
)]
#[case::an_unrefined_value_for_a_refined_field(
    indoc! {r#"
        c: {port: {Int where _ > 0}, host: String} = (port=80, host="h")
        def at(n: Int):
            c.replacing(port=n)
        at(3)
    "#},
    "Type mismatch for Replaces::replacing: expected {Int where _ > 0}, found Int"
)]
#[case::a_value_outside_a_refinement_naming_a_value_in_scope(
    indoc! {"
        limit = 10
        c: {n: {Int where _ <= limit}} = (n=1)
        c.replacing(n=30).n
    "},
    "Type mismatch for Replaces::replacing: expected {Int where _ <= limit}, found {Int where _ == 30}"
)]
#[case::part_of_a_record_field(
    indoc! {"
        r: {a: {x: Int, y: Int}} = (a=(x=1, y=2))
        r.replacing(a=(x=3))
    "},
    "No field .y: {x: Int} has no such field"
)]
#[case::unit_as_the_argument(
    indoc! {"
        r: {a: Int} = (a=1)
        r.replacing(())
    "},
    "No Replaces instance for Replaces::replacing: operand 2 is {}"
)]
#[case::unit_as_the_receiver(
    "().appending(a=1)",
    "No Appends instance for Appends::appending: operand 1 is {}"
)]
#[case::a_tuple(
    "(1, 2).replacing(a=1)",
    "No Replaces instance for Replaces::replacing: operand 1 is {{Int where _ == 1}, {Int where _ == 2}}"
)]
#[case::a_nominal_type_with_no_instance(
    indoc! {"
        type Price:
            cents_of(c: Int)
        Price::cents_of(1).replacing(c=2)
    "},
    "No Replaces instance for Replaces::replacing: operand 1 is Price"
)]
#[case::a_method_of_the_name(
    indoc! {"
        type Price:
            cents_of(c: Int)

        impl Price:
            def replacing(self, other: Price) => Price:
                other
        Price::cents_of(1)
    "},
    "`x.replacing(…)` calls `Replaces::replacing`, a trait's function, whatever `x`'s type, so \
     no type declares a method `replacing`; an instance of `Replaces` gives `Price` one"
)]
#[case::a_label_one_joined_record_lacks(
    indoc! {"
        c = (a=1, b=2) if True else (a=3, d=4)
        c.replacing(b=5)
    "},
    "has no field `b`; `.appending(…)` adds a field"
)]
// The copy has a field the receiver lacks, and a refinement that reads the receiver whole states
// something else of a record with that field.
#[case::appending_to_a_record_whose_refinement_reads_it_whole(
    indoc! {"
        R = {{a: Int} where _ == (a=1)}
        r: R = (a=1)
        r.appending(b=2).b
    "},
    "whose refinement reads the record other than through its fields, is not compiled yet"
)]
fn refuses_a_copy(#[case] code: &str, #[case] message: &str) {
    check_compile_error(code, message);
}

const REFINED: &str = indoc! {r#"
    Pos = {{a: Int, b: Int} where _.a > 0 and _.b > 0}
    Item = {{price: Int, cost: Int} where _.price >= _.cost}
"#};

/// `REFINED` followed by `body`.
fn with_refined(body: &str) -> String {
    format!("{}\n{body}", REFINED.trim_end())
}

/// A copy keeps whole-record refinements. `replacing` checks the receiver's of the copy at the
/// call, each kept field read as the receiver's and each replaced field as the term the argument
/// gives it, under the binders in scope at the call. `appending` holds the fields of both records
/// unchanged, so the refinements of both hold of it, and an appended field keeps its own
/// (`docs/chl-spec.md`, "Replacing and appending fields"). A check of a copy reads it as the
/// record it makes.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::replacing_proven_by_the_new_value(
    indoc! {"
        def f(p: Pos) => Pos:
            p.replacing(b=7)
        f((a=1, b=2)).b
    "},
    Value::int(7),
)]
#[case::replacing_proven_by_the_arguments_refinement(
    indoc! {"
        def f(p: Pos, n: {Int where _ > 0}) => Pos:
            p.replacing(b=n)
        f((a=1, b=2), 5).b
    "},
    Value::int(5),
)]
#[case::replacing_proven_by_the_receivers_refinement(
    indoc! {"
        def f(i: {Item where _.price >= 0}) => Item:
            i.replacing(cost=0)
        f((price=10, cost=4)).cost
    "},
    Value::int(0),
)]
#[case::replacing_a_field_no_refinement_reads(
    indoc! {r#"
        Named = {{price: Int, cost: Int, name: String} where _.price >= _.cost}
        def f(i: Named) => Named:
            i.replacing(name="b")
        f((price=10, cost=4, name="a")).price
    "#},
    Value::int(10),
)]
#[case::appending_keeps_the_receivers_refinement(
    indoc! {r#"
        def f(i: Item) => Item:
            i.appending(note="n")
        f((price=10, cost=4)).price
    "#},
    Value::int(10),
)]
#[case::appending_keeps_an_appended_fields_refinement(
    indoc! {"
        def f(i: Item, n: {Int where _ > 0}) => {Int where _ > 0}:
            i.appending(qty=n).qty
        f((price=10, cost=4), 3)
    "},
    Value::int(3),
)]
#[case::appending_keeps_the_arguments_refinement(
    indoc! {"
        Range = {{lo: Int, hi: Int} where _.lo <= _.hi}
        def f(i: Item, s: Range) => Range:
            i.appending(s)
        f((price=10, cost=4), (lo=1, hi=2)).lo
    "},
    Value::int(1),
)]
#[case::appending_keeps_the_refinements_of_both(
    indoc! {"
        Range = {{lo: Int, hi: Int} where _.lo <= _.hi}
        Both = {{price: Int, cost: Int, lo: Int, hi: Int} where _.price >= _.cost and _.lo <= _.hi}
        def f(i: Item, s: Range) => Both:
            i.appending(s)
        f((price=10, cost=4), (lo=1, hi=2)).hi
    "},
    Value::int(2),
)]
#[case::over_a_joined_receiver(
    indoc! {r#"
        x: Item = (price=10, cost=4)
        y: Item = (price=8, cost=8)
        c = x if True else y
        c.appending(note="n").price
    "#},
    Value::int(10),
)]
#[case::replacing_with_a_value_computed_from_the_receiver(
    indoc! {"
        def f(i: Item) => Item:
            i.replacing(cost=i.cost - 1)
        f((price=10, cost=4)).cost
    "},
    Value::int(3),
)]
#[case::replacing_the_other_field_with_a_value_computed_from_the_receiver(
    indoc! {"
        def f(i: Item, d: {Int where _ >= 0}) => Item:
            i.replacing(price=i.price + d)
        f((price=10, cost=4), 2).price
    "},
    Value::int(12),
)]
#[case::replacing_with_a_value_the_block_binds(
    indoc! {"
        def f(i: Item) => Item:
            c = i.cost - 1
            i.replacing(cost=c)
        f((price=10, cost=4)).cost
    "},
    Value::int(3),
)]
#[case::replacing_with_a_record_value(
    indoc! {"
        def f(i: {Item where _.price >= 0}, s: {cost: {Int where _ <= 0}}) => Item:
            i.replacing(s)
        f((price=10, cost=4), (cost=0)).cost
    "},
    Value::int(0),
)]
#[case::replacing_a_copy(
    indoc! {"
        def f(i: Item) => Item:
            j = i.replacing(cost=i.cost - 1)
            j.replacing(price=j.price + 1)
        f((price=10, cost=4)).price
    "},
    Value::int(11),
)]
#[case::replacing_in_a_comprehension(
    indoc! {"
        a: Item = (price=10, cost=4)
        b: Item = (price=3, cost=1)
        sum([x.replacing(cost=x.cost - 1).cost for x in [a, b]])
    "},
    Value::int(3),
)]
#[case::replacing_in_one_branch(
    indoc! {"
        def f(i: Item, up: Bool) => Item:
            i.replacing(price=i.price + 1) if up else i
        f((price=10, cost=4), True).price
    "},
    Value::int(11),
)]
#[case::reading_a_replaced_field(
    indoc! {"
        def f(i: {Item where _.price >= 0}) => {Int where _ == 0}:
            i.replacing(cost=0).cost
        f((price=10, cost=4))
    "},
    Value::int(0),
)]
#[case::reading_an_appended_field(
    indoc! {"
        def f(i: Item) => {Int where _ >= 0}:
            j = i.appending(margin=i.price - i.cost)
            j.margin
        f((price=10, cost=4))
    "},
    Value::int(6),
)]
#[case::appending_a_field_the_annotation_relates_to_the_receivers(
    indoc! {"
        def f(i: Item) => {{price: Int, cost: Int, floor: Int} where _.floor <= _.price}:
            i.appending(floor=i.cost)
        f((price=10, cost=4)).floor
    "},
    Value::int(4),
)]
#[case::replacing_in_a_for_loop(
    indoc! {"
        a: Item = (price=10, cost=4)
        b: Item = (price=3, cost=1)
        total := 0
        for i in [a, b]:
            total += i.replacing(cost=i.cost - 1).cost
        total
    "},
    Value::int(3),
)]
#[case::replacing_a_match_arms_payload(
    indoc! {"
        type Shape:
            it(i: Item)
            none
        def h(s: Shape) => Int:
            match s:
                case Shape::it(i): i.replacing(cost=i.cost - 1).cost
                case Shape::none: 0
        a: Item = (price=10, cost=4)
        h(Shape::it(a))
    "},
    Value::int(3),
)]
fn copies_a_record_refined_as_a_whole(#[case] body: &str, #[case] expected: Value) {
    check_scalar(&with_refined(body), expected);
}

/// `replacing` is refused where the receiver's whole-record refinements are not proven of the
/// copy, and `appending` states nothing its operands' types do not.
#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::a_value_that_breaks_it(
    indoc! {"
        p: Pos = (a=1, b=2)
        p.replacing(b=0).b
    "},
    "`.replacing(…)` keeps its receiver's type `{{a: Int, b: Int} where _.a > 0 and _.b > 0}`, \
     and its refinement is not proven of the copy with the fields of `{b: {Int where _ == 0}}`"
)]
#[case::a_value_not_known_to_keep_it(
    indoc! {"
        def f(i: Item) => Int:
            i.replacing(price=7).price
        f((price=10, cost=4))
    "},
    "`.replacing(…)` keeps its receiver's type `{{cost: Int, price: Int} where _.price >= \
     _.cost}`, and its refinement is not proven of the copy with the fields of `{price: {Int \
     where _ == 7}}`"
)]
#[case::swapped_fields(
    indoc! {"
        def f(i: Item) => Int:
            i.replacing(price=i.cost, cost=i.price).price
        f((price=10, cost=4))
    "},
    "and its refinement is not proven of the copy"
)]
#[case::appending_a_record_without_the_refinement(
    indoc! {"
        Range = {{lo: Int, hi: Int} where _.lo <= _.hi}
        def f(i: Item, s: {lo: Int, hi: Int}) => Range:
            i.appending(s)
        f((price=10, cost=4), (lo=1, hi=2)).lo
    "},
    "Annotation mismatch: annotated as {{lo: Int, hi: Int} where _.lo <= _.hi}"
)]
#[case::a_value_computed_past_the_refinement(
    indoc! {"
        def f(i: Item):
            i.replacing(cost=i.cost + 1)
        f((price=10, cost=4)).cost
    "},
    "and its refinement is not proven of the copy with the fields of `{cost: Int}`"
)]
#[case::in_a_definition_nothing_calls(
    indoc! {"
        def f(i: Item):
            i.replacing(cost=i.cost + 1)
        1
    "},
    "and its refinement is not proven of the copy with the fields of `{cost: Int}`"
)]
#[case::in_a_comprehension(
    indoc! {"
        a: Item = (price=10, cost=4)
        b: Item = (price=3, cost=1)
        sum([x.replacing(cost=x.cost + 1).cost for x in [a, b]])
    "},
    "and its refinement is not proven of the copy with the fields of `{cost: Int}`"
)]
#[case::a_record_value_whose_type_does_not_keep_it(
    indoc! {"
        def f(i: Item, s: {cost: Int}):
            i.replacing(s)
        f((price=10, cost=4), (cost=1)).cost
    "},
    "and its refinement is not proven of the copy with the fields of `{cost: Int}`"
)]
// A use of an unannotated definition is checked with the parameters at the use's types, which
// state nothing of `price` against `1`.
#[case::a_parameter_whose_type_does_not_keep_it(
    indoc! {"
        def f(i, s):
            i.replacing(s)
        a: Item = (price=10, cost=4)
        f(a, (cost=1)).cost
    "},
    "and its refinement is not proven of the copy with the fields of `{cost: {Int where _ == 1}}`"
)]
fn refuses_a_copy_of_a_record_refined_as_a_whole(#[case] body: &str, #[case] message: &str) {
    check_compile_error(&with_refined(body), message);
}

#[rstest]
#[timeout(Duration::from_secs(10))]
#[case::no_requirement(
    indoc! {"
        def with_port(C, cfg: C) => C:
            cfg.replacing(port=443)
        c: {port: Int} = (port=80)
        with_port(c).port
    "},
    "No requirement states that `C` is Replaces, which Replaces::replacing needs"
)]
#[case::an_argument_the_requirement_does_not_state(
    indoc! {"
        def with_port(C, cfg: C) => C requires Replaces(C, {port: Int}):
            cfg.replacing(port=443, tls=True)
        c: {port: Int, tls: Bool} = (port=80, tls=False)
        with_port(c).port
    "},
    "but the only type accepted there is {port: Int}"
)]
#[case::a_use_lacking_the_field(
    indoc! {r#"
        def with_port(C, cfg: C) => C requires Replaces(C, {port: Int}):
            cfg.replacing(port=443)
        c: {host: String} = (host="h")
        with_port(c)
    "#},
    "`.replacing(…)` replaces fields its receiver has, and `{host: String}` has no field `port`"
)]
#[case::a_use_whose_field_is_narrower_than_the_requirement(
    indoc! {"
        def with_port(C, cfg: C, p: Int) => C requires Replaces(C, {port: Int}):
            cfg.replacing(port=p)
        c: {port: {Int where _ > 0}} = (port=80)
        with_port(c, 5).port
    "},
    "expected {Int where _ > 0}, found Int"
)]
#[case::a_use_holding_the_appended_label(
    indoc! {"
        def tag(r):
            r.appending(port=1)
        c: {port: Int} = (port=80)
        tag(c).port
    "},
    "`.appending(…)` adds fields its receiver lacks, and `{port: Int}` has the field `port`"
)]
#[case::an_unannotated_definitions_use(
    indoc! {"
        def zero_port(cfg):
            cfg.replacing(port=0)
        c: {port: {Int where _ > 0}} = (port=80)
        zero_port(c).port
    "},
    "Type mismatch for Replaces::replacing: expected {Int where _ > 0}, found {Int where _ == 0}"
)]
// A use that meets the stated requirement is still checked against the copy the body makes, at
// the record that use passes: a field's refinement and a whole-record refinement both refuse a
// value the body writes that they do not admit.
#[case::a_value_the_uses_field_refinement_does_not_admit(
    indoc! {"
        def bump(C, i: C) => C requires Replaces(C, {cost: Int}):
            i.replacing(cost=200)
        c: {cost: {Int where _ < 100}} = (cost=4)
        d: {cost: Int} = (cost=4)
        bump(d).cost + bump(c).cost
    "},
    "Type mismatch for Replaces::replacing: expected {Int where _ < 100}, found {Int where _ == 200}"
)]
#[case::a_value_the_uses_whole_record_refinement_does_not_prove(
    indoc! {"
        Item = {{price: Int, cost: Int} where _.price >= _.cost}
        def bump(C, i: C) => C requires Replaces(C, {cost: Int}):
            i.replacing(cost=1000)
        a: Item = (price=10, cost=4)
        bump(a).cost
    "},
    "`.replacing(…)` keeps its receiver's type `{{cost: Int, price: Int} where _.price >= _.cost}`, \
     and its refinement is not proven of the copy with the fields of `{cost: {Int where _ == 1000}}`"
)]
fn refuses_a_copy_in_generic_code(#[case] code: &str, #[case] message: &str) {
    check_compile_error(code, message);
}

/// A requirement names a record only on a trait the compiler answers for records:
/// `Replaces`, `Appends`, and the comparisons. No declared instance accepts a record, so a
/// record in another trait's requirement is refused where it is written.
#[rstest]
#[timeout(Duration::from_secs(10))]
fn refuses_a_record_in_another_traits_requirement() {
    check_compile_error(
        indoc! {"
            trait Describe(T):
                def describe(t: T) => Int
            def f(C, c: C) => Int requires Describe({port: Int}):
                0
            f(1)
        "},
        "no instance of `Describe` accepts ({port: Int}), so no use could satisfy this requirement",
    );
}
