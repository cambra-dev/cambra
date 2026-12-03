//! `std::string` as a program imports it: its primitives, applied to constants, to a collection's
//! elements and inside a guard (`docs/chl-spec.md`, "7.7 Strings").

use std::time::Duration;

use cambra::ccl::load::{InMemory, LoadedProgram, RootFile};
use cambra::int::Int;
use cambra::interpreter::Value;
use indoc::{formatdoc, indoc};
use rstest_log::rstest;
use smol_str::SmolStr;

use super::helpers::check_scalar;

fn check(expr: &str, expected: Value) {
    check_scalar(&format!("import std::string\n{expr}"), expected);
}

/// Each function's answer on constants.
#[rstest]
#[case::a_length_counts_characters("string::len(\"héllo\")", Value::int(5))]
#[case::the_empty_string_is_empty("string::len(\"\")", Value::int(0))]
#[case::an_int_parses("string::parse_int(\"-17\").unwrap_or(0)", Value::int(-17))]
#[case::a_word_does_not_parse("string::parse_int(\"x1\").unwrap_or(99)", Value::int(99))]
#[case::whitespace_around_parses("string::parse_int(\" 1\\n\").unwrap_or(0)", Value::int(1))]
#[case::separated_digits_parse("string::parse_int(\"1_000\").unwrap_or(0)", Value::int(1000))]
#[case::a_doubled_separator_does_not_parse(
    "string::parse_int(\"1__0\").is_none()",
    Value::Bool(true)
)]
#[case::a_decimal_reads_back(
    "string::parse_int(string::from_int(123)).unwrap_or(0)",
    Value::int(123)
)]
#[case::an_int_past_i64_parses(
    "string::parse_int(\"-99_999_999_999_999_999_999\").unwrap_or(0)",
    Value::Int(Int::from(-99_999_999_999_999_999_999_i128))
)]
#[case::contains("string::contains(\"hello\", \"ell\")", Value::Bool(true))]
#[case::does_not_contain("string::contains(\"hello\", \"elo\")", Value::Bool(false))]
#[case::starts_with("string::starts_with(\"hello\", \"he\")", Value::Bool(true))]
#[case::ends_with("string::ends_with(\"hello\", \"he\")", Value::Bool(false))]
#[case::a_code_point("string::code_point(\"A\").unwrap_or(0)", Value::int(65))]
#[case::two_characters_have_no_code_point(
    "string::code_point(\"ab\").is_none()",
    Value::Bool(true)
)]
#[case::a_surrogate_is_no_character("string::from_code_point(55296).is_none()", Value::Bool(true))]
#[case::digits("string::is_digit(\"0123\")", Value::Bool(true))]
#[case::a_sign_is_no_digit("string::is_digit(\"-1\")", Value::Bool(false))]
#[case::letters("string::is_alpha(\"héllo\")", Value::Bool(true))]
#[case::whitespace("string::is_space(\" \\t\")", Value::Bool(true))]
#[case::the_empty_string_is_in_no_class("string::is_space(\"\")", Value::Bool(false))]
#[case::find("string::find(\"hello\", \"l\").unwrap_or(0)", Value::int(2))]
#[case::find_nothing("string::find(\"hello\", \"z\").is_none()", Value::Bool(true))]
#[case::count("string::count(\"aaaa\", \"aa\")", Value::int(2))]
#[case::count_the_empty_string("string::count(\"ab\", \"\")", Value::int(3))]
#[case::rfind("string::rfind(\"hello\", \"l\").unwrap_or(0)", Value::int(3))]
#[case::upper("string::is_upper(\"AB1\")", Value::Bool(true))]
#[case::no_cased_character("string::is_upper(\"12\")", Value::Bool(false))]
#[case::lower("string::is_lower(\"straße\")", Value::Bool(true))]
#[case::letters_and_digits("string::is_alnum(\"abc123\")", Value::Bool(true))]
#[case::caseless_equality(
    "string::casefold(\"Straße\") == string::casefold(\"STRASSE\")",
    Value::Bool(true)
)]
#[timeout(Duration::from_secs(10))]
fn a_string_function_answers_a_constant(#[case] expr: &str, #[case] expected: Value) {
    check(expr, expected);
}

/// The functions that answer a `String`.
#[rstest]
#[case::from_int("string::from_int(-42)", "-42")]
#[case::to_upper("string::to_upper(\"straße\")", "STRASSE")]
#[case::to_lower("string::to_lower(\"MiXeD\")", "mixed")]
#[case::contextual_lowercase("string::to_lower(\"ΟΣ\")", "ος")]
#[case::trim("string::trim(\"  two words \\n\")", "two words")]
#[case::composed("string::from_int(string::len(\"abc\") + 1) + \"!\"", "4!")]
#[case::slice("string::slice(\"héllo\", 1, 3)", "él")]
#[case::a_negative_position_counts_from_the_end("string::slice(\"hello\", -3, -1)", "ll")]
#[case::a_slice_clamps("string::slice(\"hello\", -99, 99)", "hello")]
#[case::a_position_past_i64_clamps("string::slice(\"hello\", 1, 9223372036854775807 * 4)", "ello")]
#[case::a_decimal_past_i64("string::from_int(9223372036854775807 + 1)", "9223372036854775808")]
#[case::replace("string::replace(\"a-b-c\", \"-\", \" \")", "a b c")]
#[case::replace_without_overlap("string::replace(\"aaa\", \"aa\", \"b\")", "ba")]
#[case::trim_start("string::trim_start(\"  a \")", "a ")]
#[case::trim_end("string::trim_end(\"  a \")", "  a")]
#[case::repeat("string::repeat(\"ab\", 3)", "ababab")]
#[case::repeat_no_times("string::repeat(\"ab\", -1)", "")]
#[case::from_code_point("string::from_code_point(233).unwrap_or(\"?\")", "é")]
#[case::casefold("string::casefold(\"Straße\")", "strasse")]
#[case::strip_prefix("string::strip_prefix(\"v1.2\", \"v\")", "1.2")]
#[case::no_prefix_to_strip("string::strip_prefix(\"1.2\", \"v\")", "1.2")]
#[case::strip_suffix("string::strip_suffix(\"page.html\", \".html\")", "page")]
#[case::pad_start("string::pad_start(\"7\", 3, \"0\")", "007")]
#[case::pad_end("string::pad_end(\"ab\", 4, \".\")", "ab..")]
#[case::multi_character_fill("string::pad_start(\"7\", 4, \"ab\")", "aba7")]
#[case::multi_character_end_fill("string::pad_end(\"7\", 4, \"ab\")", "7aba")]
#[case::empty_fill("string::pad_end(\"7\", 4, \"\")", "7")]
#[case::nothing_to_pad("string::pad_start(\"abcd\", 2, \"0\")", "abcd")]
#[timeout(Duration::from_secs(10))]
fn a_string_function_answers_a_string(#[case] expr: &str, #[case] expected: &str) {
    check(expr, Value::String(SmolStr::new(expected)));
}

/// A primitive applies to each element of a collection, in a comprehension's element and in its
/// guard, and through a `def` that calls it.
#[rstest]
#[case::over_elements(
    "sum([string::len(w) for w in [\"a\", \"bb\", \"ccc\"]])",
    Value::int(6)
)]
#[case::in_a_guard(
    "sum([1 for w in [\"apple\", \"banana\", \"avocado\"] if string::starts_with(w, \"a\")])",
    Value::int(2)
)]
#[case::three_arguments_per_element(
    indoc! {"
        rows = [(s=\"a-b\", part=\"-\", by=\"+\"), (s=\"xx\", part=\"x\", by=\"\"), (s=\"q\", part=\"z\", by=\"y\")]
        sum([string::len(string::replace(r.s, r.part, r.by)) for r in rows])
    "},
    Value::int(4)
)]
#[case::slices_per_element(
    "sum([string::len(string::slice(w, 1, 3)) for w in [\"hello\", \"a\", \"héllo\"]])",
    Value::int(4)
)]
#[case::parsed_elements(
    "sum([string::parse_int(w).unwrap_or(0) for w in [\"4\", \"x\", \"-1\"]])",
    Value::int(3)
)]
#[case::parsed_elements_past_i64(
    "sum([string::parse_int(w).unwrap_or(0) for w in [\"9223372036854775807\", \"1\"]])",
    Value::Int(Int::from(1_i128 << 63))
)]
#[case::slices_past_i64_per_element(
    "sum([string::len(string::slice(\"hello\", n * n, 2)) for n in [-9223372036854775807, 1]])",
    Value::int(1)
)]
#[case::characters_per_element(
    "sum([string::len(string::from_code_point(n).unwrap_or(\"\")) for n in [65, -1, 233]])",
    Value::int(2)
)]
#[case::occurrences_per_element(
    indoc! {"
        words = [\"banana\", \"apple\"]
        sum([string::count(w, \"a\") + string::find(w, \"n\").unwrap_or(0) for w in words])
    "},
    Value::int(6)
)]
#[case::repeated_per_element(
    "sum([string::len(string::repeat(w, n)) for (w, n) in [(\"ab\", 2), (\"c\", -1), (\"\", 9)]])",
    Value::int(4)
)]
#[case::a_match_on_a_parsed_element(
    indoc! {"
        def doubled(w: String) => Int:
            match string::parse_int(w):
                case Option::some(n):
                    n * 2
                case Option::none:
                    -1
        sum([doubled(w) for w in [\"4\", \"x\", \"-1\"]])
    "},
    Value::int(5)
)]
#[case::through_a_def(
    indoc! {"
        def loud(s: String) => String:
            string::to_upper(string::trim(s)) + \"!\"
        loud(\" hi \") == \"HI!\"
    "},
    Value::Bool(true)
)]
#[case::a_branch_on_a_length(
    indoc! {"
        def size(s: String) => String:
            n = string::len(s)
            \"long\" if n > 3 else \"short\"
        size(\"abcd\") + size(\"ab\")
    "},
    Value::String(SmolStr::new("longshort"))
)]
#[timeout(Duration::from_secs(10))]
fn a_string_function_applies_per_element(#[case] expr: &str, #[case] expected: Value) {
    check(expr, expected);
}

/// A `@Builtin def`'s declared result type is its calls' type, refinement included: `len`'s
/// `{Int where _ >= 0}` meets an annotation that needs it.
#[test]
fn a_declared_refinement_is_the_result_type() {
    check(
        indoc! {"
            def count(s: String) => {Int where _ >= 0}:
                string::len(s)
            count(\"abc\")
        "},
        Value::int(3),
    );
}

/// The module binds under its import name like any other.
#[test]
fn an_import_name_qualifies_the_functions() {
    check_scalar(
        indoc! {"
            import std::string as text
            text::len(\"four\")
        "},
        Value::int(4),
    );
}

/// A `@Builtin def` declares the parameters of what the compiler supplies at its path: a primitive's
/// count, and none for a reading. A primitive's declaration writes its types, which under any
/// refinement are the base types the compiler's function reads and answers, and its result type
/// reads no parameter.
#[rstest]
#[case::a_primitive_with_a_parameter_too_many(
    "std::string",
    indoc! {"
        @Builtin
        pub def len(s: String, t: String) => Int
        pub one = len(\"a\", \"b\")
    "},
    "`std::string::len` takes one parameter, and its declaration writes two parameters"
)]
#[case::a_primitive_of_another_type(
    "std::string",
    indoc! {"
        @Builtin
        pub def len(s: Int) => Int
        pub one = len(1)
    "},
    "the compiler's `std::string::len` is `String => Int`, and its declaration writes `Int => Int`"
)]
#[case::a_primitive_without_a_parameter_type(
    "std::string",
    indoc! {"
        @Builtin
        pub def len(s) => Int
        pub one = len(\"a\")
    "},
    "`std::string::len` is a `@Builtin def`, so its declaration writes the type of each parameter, and `s` has none"
)]
#[case::a_primitive_without_a_result_type(
    "std::string",
    indoc! {"
        @Builtin
        pub def len(s: String)
        pub one = len(\"a\")
    "},
    "`std::string::len` is a `@Builtin def`, so its declaration writes its result type"
)]
#[case::a_primitive_result_reading_a_parameter(
    "std::string",
    indoc! {"
        @Builtin
        pub def trim(s: String) => {String where _ == s}
        pub one = trim(\"a\")
    "},
    "the result type of the `@Builtin def` `std::string::trim` reads its parameter `s`; a primitive's result type reads none of its parameters"
)]
#[case::a_reading_with_a_parameter(
    "std::random",
    indoc! {"
        @Builtin
        pub def next(seed: Int) => Int requires ObserveWorld
        pub one = 1
    "},
    "`std::random::next` is a reading, which takes no parameters"
)]
fn a_builtin_function_declares_what_the_compiler_supplies(
    #[case] path: &str,
    #[case] module: &str,
    #[case] expected: &str,
) {
    let name = path
        .rsplit("::")
        .next()
        .expect("a std path has a last segment");
    let root = RootFile {
        path: "main.cambra".to_owned(),
        module: None,
        text: formatdoc! {"
            import {path}
            {name}::one
        "},
    };
    let core = include_str!("../../../stdlib/src/std.cambra");
    let program = LoadedProgram::load_with_std(
        root,
        &mut InMemory::default(),
        &[("std", core), (path, module)],
    );
    let errors = super::modules::compile_errors(&program);
    assert!(errors.contains(expected), "{errors}");
}

#[test]
fn a_pure_primitive_may_be_called_in_a_constant() {
    check_scalar(
        indoc! {r#"
            import std::string
            n = string::len("abc")
            type Bounded = {Int where _ <= n}
            Bounded::new(3).extract()
        "#},
        Value::int(3),
    );
}

#[test]
fn a_primitive_over_a_const_parameter_folds_when_linked() {
    let library = indoc! {r#"
        import std::string
        const param text: String
        n = string::len(text)
        pub type Bounded = {Int where _ <= n}
    "#};
    let root = indoc! {r#"
        import lib(text="abc") as a
        a::Bounded::new(3).extract()
    "#};
    super::helpers::check_program_scalar(
        &super::modules::program(root, &[("lib", library)]),
        Value::int(3),
    );
}

#[rstest]
#[case("7", 7)]
#[case("x", 0)]
fn an_option_primitive_can_supply_a_const_argument(#[case] text: &str, #[case] expected: i64) {
    let library = indoc! {r#"
        const param parsed: Option(Int)
        pub result = parsed.unwrap_or(0)
        visits := 0
    "#};
    let root = formatdoc! {r#"
        import std::string
        run lib(parsed=string::parse_int("{text}")) as a
        a::result
    "#};
    super::helpers::check_program_scalar(
        &super::modules::program(&root, &[("lib", library)]),
        Value::int(expected),
    );
}

#[test]
fn a_code_point_has_scalar_value_bounds() {
    check(
        indoc! {r#"
            def cp(s: String) => Option({Int where _ >= 0 and _ <= 1114111 and (_ < 55296 or _ > 57343)}):
                string::code_point(s)
            cp("A").unwrap_or(0)
        "#},
        Value::int(65),
    );
}

#[test]
fn a_builtin_with_a_capability_is_not_a_constant() {
    let root = RootFile {
        path: "main.cambra".to_owned(),
        module: None,
        text: indoc! {r#"
            import std::string
            n = string::len("abc")
            type Bounded = {Int where _ <= n}
            Bounded::new(3).extract()
        "#}
        .to_owned(),
    };
    let module = indoc! {r#"
        @Builtin
        pub def len(s: String) => Int requires ObserveWorld
    "#};
    let core = include_str!("../../../stdlib/src/std.cambra");
    let program = LoadedProgram::load_with_std(
        root,
        &mut InMemory::default(),
        &[("std", core), ("std::string", module)],
    );
    let errors = super::modules::compile_errors(&program);
    assert!(
        errors.contains("this must be a constant") && errors.contains("requires ObserveWorld"),
        "{errors}"
    );
}
