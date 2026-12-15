//! The rows of the `cambra-coding` skill's Python-habits table, compiled and run.
//!
//! `.claude/skills/cambra-coding/references/python-habits.md` maps a Python habit to its CHL form
//! and to the diagnostic main prints for the habit. An agent looks a diagnostic up there, so a row
//! that quotes a reworded message, or refuses a form main now accepts, misleads it. [`ROWS`] holds
//! a program or two per row:
//!
//! - a **refused** program commits the habit. Loading or compiling it fails with a diagnostic that
//!   contains the text the case names, and the row's diagnostic cell quotes that same text, so the
//!   test and the table cannot disagree. A refused program is never run, and a panic never stands
//!   for the refusal;
//! - a program with a **value** is written in the CHL form the row gives, and runs to that value.
//!
//! [`every_row_holds_on_main`] runs them all and reports every row that fails.
//! [`every_row_is_checked`] fails when the table and [`ROWS`] list different rows, so a new row
//! needs a case here, or an entry in [`UNCHECKED`] saying why it has none.

use std::collections::BTreeSet;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;

use cambra::ccl::context::{GlobalContext, compile_program, render_errors};
use cambra::ccl::load::{InMemory, LoadedProgram, RootFile};
use indoc::indoc;

use super::common::tile_to_canonical;
use super::panic_message::panic_message;
use super::quiet_panics::quietly;
use super::skill_examples::on_large_stack;

const TABLE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/.claude/skills/cambra-coding/references/python-habits.md"
));

/// What a case's program does on main.
enum Expect {
    /// Loading or compiling fails with a diagnostic containing this text.
    Refused(&'static str),
    /// The program's result, in the form `tile_to_canonical` renders.
    Value(&'static str),
}

struct Case {
    root: &'static str,
    /// The program's other modules, by module path.
    modules: &'static [(&'static str, &'static str)],
    /// The root's file name, for a row about the file. Empty for a root held in memory.
    on_disk: &'static str,
    expect: Expect,
}

const fn refused(root: &'static str, diagnostic: &'static str) -> Case {
    Case {
        root,
        modules: &[],
        on_disk: "",
        expect: Expect::Refused(diagnostic),
    }
}

const fn value(root: &'static str, value: &'static str) -> Case {
    Case {
        root,
        modules: &[],
        on_disk: "",
        expect: Expect::Value(value),
    }
}

impl Case {
    const fn with(mut self, modules: &'static [(&'static str, &'static str)]) -> Case {
        self.modules = modules;
        self
    }

    const fn in_file(mut self, name: &'static str) -> Case {
        self.on_disk = name;
        self
    }
}

/// One row of the table, named by its first cell as the Markdown writes it.
struct Row {
    habit: &'static str,
    cases: &'static [Case],
}

const fn row(habit: &'static str, cases: &'static [Case]) -> Row {
    Row { habit, cases }
}

/// Rows no program decides, each with the reason.
const UNCHECKED: &[(&str, &str)] = &[(
    "statements with side effects run top to bottom",
    "the row states the ordering model; the skill's examples exercise it",
)];

const ROWS: &[Row] = &[
    // ---- Values and syntax
    row(
        r#"`{"a": 1}` or `{a: 1}` as a record"#,
        &[
            refused(
                indoc! {r#"
                    r = {"a": 1}
                    r
                "#},
                "is type syntax: a record type `{field: T}` or a tuple type `{T, U}`; a map is constructed with `map([k: v])`",
            ),
            value(
                indoc! {r#"
                    r = (a=1, b="x")
                    r.a
                "#},
                "1",
            ),
        ],
    ),
    row(
        r#"`{**cfg, "port": 443}`, `dataclasses.replace(cfg, port=443)`"#,
        &[
            refused(
                indoc! {r#"
                    cfg = (port=80, host="h")
                    {**cfg, "port": 443}
                "#},
                "`{…}` is type syntax",
            ),
            refused(
                indoc! {r#"
                    cfg = (port=80, host="h")
                    cfg.replacing(port=443).port
                "#},
                "Type mismatch for Replaces::replacing: expected {Int where _ == 80}, found {Int where _ == 443}",
            ),
            value(
                indoc! {r#"
                    cfg: {port: Int, host: String} = (port=80, host="h")
                    cfg.replacing(port=443).appending(region="eu").port
                "#},
                "443",
            ),
        ],
    ),
    row(
        "`t[0]` on a tuple",
        &[
            refused(
                indoc! {"
                    t = (1, 2)
                    t[0]
                "},
                "Expected a function, found {",
            ),
            value(
                indoc! {"
                    t = (1, 2)
                    t.0
                "},
                "1",
            ),
        ],
    ),
    row(
        "`s[0]`, `s[1:3]` on a string",
        &[
            refused(
                indoc! {r#"
                    s = "abc"
                    s[0]
                "#},
                "Expected a function, found {String where",
            ),
            refused(
                indoc! {r#"
                    s = "abc"
                    s[1:3]
                "#},
                "found ':', expected binary operator, comparison operator, boolean operator, postfix operation, 'if', '<<', '->', '=>'",
            ),
            value(
                indoc! {r#"
                    import std::string
                    s = "abc"
                    string::slice(s, 0, 1) + string::slice(s, 1, 3) + string::slice(s, -2, string::len(s))
                "#},
                "\"abcbc\"",
            ),
        ],
    ),
    row(
        "`true`, `None`",
        &[
            refused(
                indoc! {"
                    x = true
                    x
                "},
                "Unbound variable: 'true'",
            ),
            value(
                indoc! {"
                    x = True
                    x
                "},
                "true",
            ),
            value(
                indoc! {"
                    x: Option(Int) = Option::none
                    match x:
                        case Option::some(v): v
                        case Option::none: 0
                "},
                "0",
            ),
        ],
    ),
    row(
        "`7 / 2`, `7 % 2`",
        &[
            refused(
                indoc! {"
                    x = 7 / 2
                    x
                "},
                "lex error",
            ),
            refused(
                indoc! {"
                    x = 7 / 2
                    x
                "},
                "unrecognized token",
            ),
            refused(
                indoc! {"
                    x = 7 % 2
                    x
                "},
                "unrecognized token",
            ),
            value("7 // 2\n", "3"),
            value(
                indoc! {"
                    import std::math
                    math::mod(7, 2)
                "},
                "1",
            ),
            value("2 ** 3\n", "8"),
            value("True & False | True ^ False\n", "true"),
        ],
    ),
    row(
        "`abs(x)`, `max(a, b)`, `min(a, b)`",
        &[
            refused("abs(-1)\n", "Unbound variable: 'abs'"),
            refused(
                "max(1, 2)\n",
                "aggregate functions require exactly one argument",
            ),
            value(
                indoc! {"
                    import std::math
                    math::abs(-3) + math::max_of(1, 2) + math::min_of(4, 5)
                "},
                "9",
            ),
        ],
    ),
    row(
        r#"`f"{x}"`, `str(x)`"#,
        &[
            refused(
                indoc! {r#"
                    x = 1
                    y = f"{x}"
                    y
                "#},
                "parse error",
            ),
            refused(
                indoc! {"
                    x = str(1)
                    x
                "},
                "Unbound variable: 'str'",
            ),
            value("\"a\" + \"b\"\n", "\"ab\""),
            value(
                indoc! {"
                    import std::string
                    string::from_int(3) + \"x\"
                "},
                "\"3x\"",
            ),
        ],
    ),
    row(
        "`if x:` on an `Int`",
        &[
            refused(
                indoc! {"
                    x = 1
                    if x:
                        1
                    else:
                        2
                "},
                "Type mismatch for Case guard: expected Bool, found Int",
            ),
            value(
                indoc! {"
                    x = 1
                    if x != 0:
                        1
                    else:
                        2
                "},
                "1",
            ),
        ],
    ),
    row(
        "`y = a if c else b`",
        &[value(
            indoc! {"
                c = 3 > 5
                y = 1 if c else 2
                y
            "},
            "2",
        )],
    ),
    row(
        "`y = if c: …` with statements in a branch",
        &[
            refused(
                indoc! {"
                    c = 3 > 5
                    y = if c:
                        1
                    else:
                        2
                    y
                "},
                "found 'else', expected statement",
            ),
            value(
                indoc! {"
                    def pick(c):
                        if c:
                            1
                        else:
                            2
                    y = pick(3 > 5)
                    y
                "},
                "2",
            ),
        ],
    ),
    row(
        "`s == \"running\"` on a tag",
        &[
            refused(
                indoc! {"
                    s = `running
                    s == \"running\"
                "},
                "No Equatable instance for `==`: operand 2 is String, ",
            ),
            value(
                indoc! {"
                    s = `running
                    s == `running
                "},
                "true",
            ),
        ],
    ),
    row(
        "`class Bill:` and `Bill(bill_id=\"42\")`",
        &[
            refused(
                indoc! {"
                    class Bill:
                        pass
                    1
                "},
                "parse error",
            ),
            value(
                indoc! {r#"
                    type Bill = {bill_id: String}
                    b = Bill::new(bill_id="42")
                    b.extract().bill_id
                "#},
                "\"42\"",
            ),
            value(
                indoc! {"
                    type Shape:
                        circle(Int)
                        rect(Int, Int)
                    s = Shape::circle(2)
                    match s:
                        case Shape::circle(r): r
                        case Shape::rect(w, h): w * h
                "},
                "2",
            ),
        ],
    ),
    row(
        "`LIMIT = 3`",
        &[
            refused(
                indoc! {"
                    LIMIT = 3
                    LIMIT + 1
                "},
                "`LIMIT` is capitalized, so `LIMIT = …` declares a type alias",
            ),
            value(
                indoc! {"
                    limit = 3
                    limit + 1
                "},
                "4",
            ),
        ],
    ),
    row(
        "`xs: List[int] = [1, 2]`",
        &[
            refused(
                indoc! {"
                    xs: List(Int) = [1, 2]
                    sum(xs)
                "},
                "Annotation mismatch: annotated as List(Int), but inferred as Array(2, Int)",
            ),
            value(
                indoc! {"
                    xs: List(Int) = box([1, 2])
                    sum(xs)
                "},
                "3",
            ),
        ],
    ),
    row(
        "`m: dict = {…}` as a `Map`",
        &[
            refused(
                indoc! {r#"
                    m: Map(String, Int) = map(["a": 1])
                    m
                "#},
                "Annotation mismatch: annotated as Map(String, Int), but inferred as ",
            ),
            refused(
                indoc! {r#"
                    m: Cell(Map(String, Int)) := map(["a": 1])
                    for x in ["a"]:
                        with begin():
                            m[x] := 2
                    await_final(m)
                "#},
                "(a plain collection reached a sum — a collection becomes a sum only through `box`)",
            ),
            value(
                indoc! {r#"
                    m: Map(String, Int) = box(map(["a": 1]))
                    m["a"].unwrap_or(0)
                "#},
                "1",
            ),
        ],
    ),
    row(
        "`m = {}` as an empty map",
        &[
            refused(
                indoc! {r#"
                    m = empty_map()
                    m["a"].unwrap_or(0)
                "#},
                "Nothing determines the type of this expression",
            ),
            value(
                indoc! {r#"
                    m: Map(String, Int) = empty_map()
                    m["a"].unwrap_or(0)
                "#},
                "0",
            ),
            value(
                indoc! {r#"
                    counts: Cell(Map(String, Int)) := empty_map()
                    for x in ["a"]:
                        with begin():
                            counts[x] := 1
                    await_final(counts)
                "#},
                "Function [ \"a\": 1 ]",
            ),
        ],
    ),
    row(
        "`m.get(k)`, `m.get(k, d)`",
        &[
            refused(
                indoc! {r#"
                    m = map(["a": 1])
                    m.get("a")
                "#},
                "no type this module declares or reaches has a method `get`",
            ),
            value(
                indoc! {r#"
                    m = map(["a": 1])
                    m["b"].unwrap_or(0)
                "#},
                "0",
            ),
            value(
                indoc! {r#"
                    m = map(["a": 1])
                    match m["a"]:
                        case Option::some(v): v
                        case Option::none: 0
                "#},
                "1",
            ),
            value(
                indoc! {"
                    xs = [10, 20, 30]
                    xs[int_to_uint(1)]!
                "},
                "20",
            ),
        ],
    ),
    row(
        "`m[k]` where `m` is a parameter",
        &[
            refused(
                indoc! {r#"
                    def look(m, k):
                        match m[k]:
                            case Option::some(v): v
                            case Option::none: 0
                    look(map(["a": 1]), "a")
                "#},
                "Unsupported: checked lookup `c[k]` needs the collection's type at this point",
            ),
            value(
                indoc! {r#"
                    m = map(["a": 1])
                    def look(k):
                        m[k].unwrap_or(0)
                    look("a")
                "#},
                "1",
            ),
        ],
    ),
    // ---- Functions
    row(
        "`lambda x: x + 1`, `(x) => x + 1`",
        &[
            refused(
                indoc! {"
                    f = lambda x: x + 1
                    f(1)
                "},
                "parse error",
            ),
            refused(
                indoc! {"
                    f = (x) => x + 1
                    f(1)
                "},
                "`T => U` is a function *type*",
            ),
            value(
                indoc! {r#"
                    f = \x -> x + 1
                    g = \ -> 3
                    f(1) + g()
                "#},
                "5",
            ),
        ],
    ),
    row(
        "`def f(a, b=2)`",
        &[
            refused(
                indoc! {"
                    def f(a, b=2):
                        a + b
                    f(1)
                "},
                "parse error",
            ),
            value(
                indoc! {"
                    def f(r):
                        r.a + r.b
                    f(a=1, b=2)
                "},
                "3",
            ),
            value(
                indoc! {"
                    def f(r):
                        r.a + r.b
                    f((a=1, b=2))
                "},
                "3",
            ),
        ],
    ),
    row(
        "`f(1, b=2)`",
        &[refused(
            indoc! {"
                def f(a, b):
                    a + b
                f(1, b=2)
            "},
            "a call's arguments are all positional or all named",
        )],
    ),
    row(
        "`return x`",
        &[
            refused(
                indoc! {"
                    def f(x):
                        return x
                    f(1)
                "},
                "last statement must be a bare expression, if/else, or for/yield generator loop",
            ),
            value(
                indoc! {"
                    def f(x):
                        if x > 0:
                            1
                        else:
                            0
                    f(1)
                "},
                "1",
            ),
        ],
    ),
    row(
        "a recursive `def`",
        &[refused(
            indoc! {"
                def f(n):
                    if n == 0:
                        0
                    else:
                        f(n - 1)
                f(3)
            "},
            "Unbound variable: 'f'",
        )],
    ),
    row(
        "calling a `def` defined further down the file",
        &[refused(
            indoc! {"
                def f(n):
                    g(n)
                def g(n):
                    n
                f(3)
            "},
            "Unbound variable: 'g'",
        )],
    ),
    row(
        "`def run(…)`",
        &[refused(
            indoc! {"
                def run(x):
                    x
                run(1)
            "},
            "found 'run', expected function name",
        )],
    ),
    row(
        "`f: Callable[[int], int]` on a callback parameter",
        &[
            refused(
                indoc! {"
                    x: Cell(Int) := 0
                    def bump(n: Int):
                        x += n
                        n
                    def apply(f: Int => Int, v: Int):
                        f(v)
                    for i in [1]:
                        with begin():
                            apply(bump, i)
                    await_final(x)
                "},
                "this has `Transaction`, which the function type it must have does not state",
            ),
            value(
                indoc! {"
                    x: Cell(Int) := 0
                    def bump(n: Int):
                        x += n
                        n
                    def apply(f, v):
                        f(v)
                    for i in [1]:
                        with begin():
                            apply(bump, i)
                    await_final(x)
                "},
                "1",
            ),
            value(
                indoc! {"
                    x: Cell(Int) := 0
                    def bump(n: Int):
                        x += n
                        n
                    def apply(f: (Int => Int requires _ causes _), v: Int):
                        f(v)
                    for i in [1]:
                        with begin():
                            apply(bump, i)
                    await_final(x)
                "},
                "1",
            ),
        ],
    ),
    row(
        "a generic function",
        &[
            value(
                indoc! {"
                    def first(T, a: T, b: T) => T:
                        a
                    first(1, 2)
                "},
                "1",
            ),
            value(
                indoc! {"
                    def big(T, a: T, b: T) => T requires Orderable(T, T):
                        if a > b:
                            a
                        else:
                            b
                    big(1, 2)
                "},
                "2",
            ),
        ],
    ),
    row(
        "`raise E()` after `case …:` on one line",
        &[refused(
            indoc! {r#"
                type E = {m: String}
                def f(x):
                    match x:
                        case `a: raise E::new(m="a")
                        case `b: 1
                f(`b)
            "#},
            "found 'raise', expected expression, or indented block",
        )],
    ),
    row(
        "a `yield` generator with setup and several loops",
        &[value(
            indoc! {"
                def gen(xs):
                    for x in xs:
                        yield x + 1
                sum(gen([1, 2]))
            "},
            "5",
        )],
    ),
    // ---- Loops and comprehensions
    row(
        "`total = 0` then `total = total + x` in a loop",
        &[
            refused(
                indoc! {"
                    total = 0
                    for x in [1, 2]:
                        total = total + x
                    total
                "},
                "assignment to `total` is mutation: ",
            ),
            value(
                indoc! {"
                    total := 0
                    for x in [1, 2]:
                        total += x
                    total
                "},
                "3",
            ),
        ],
    ),
    row(
        "a variable that should carry across iterations, first assigned inside the loop",
        &[
            refused(
                indoc! {"
                    for x in [1, 2]:
                        acc := 0
                        acc += x
                    1
                "},
                "`acc` is a mutable variable introduced inside a for-loop body, which is not supported",
            ),
            value(
                indoc! {"
                    acc := 0
                    for x in [1, 2]:
                        acc += x
                    acc
                "},
                "3",
            ),
        ],
    ),
    row(
        "`for k, v in m.items()`",
        &[
            refused(
                indoc! {r#"
                    m = map(["a": 1, "b": 2])
                    t := 0
                    for k, v in m:
                        t += v
                    t
                "#},
                "A pattern of 2 positions takes apart a 2-tuple, but the value is Int",
            ),
            value(
                indoc! {"
                    pairs = [(1, 2), (3, 4)]
                    t := 0
                    for (a, b) in pairs:
                        t += a * b
                    t
                "},
                "14",
            ),
            value(
                indoc! {r#"
                    m = map(["a": 1, "b": 2])
                    t := 0
                    for v in m:
                        t += v
                    t
                "#},
                "3",
            ),
        ],
    ),
    row(
        "`{k: sum(...) for k, g in groupby(...)}`",
        &[value(
            indoc! {r#"
                sales = [(region="e", amount=1), (region="w", amount=2), (region="e", amount=3)]
                [sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)]
            "#},
            "Function [ \"e\": 4, \"w\": 2 ]",
        )],
    ),
    row(
        "`[[x] for x in xs]`",
        &[
            refused(
                indoc! {"
                    xs = [1, 2]
                    [[x] for x in xs]
                "},
                "a list element must be a constant, but this one varies with `x`",
            ),
            value(
                indoc! {"
                    xs = [1, 2]
                    sum([p.0 + p.1 for p in [(x, 1) for x in xs]])
                "},
                "5",
            ),
        ],
    ),
    row(
        "`if k in m`, `x in xs`",
        &[
            refused(
                indoc! {r#"
                    m = map(["a": 1])
                    if "a" in m:
                        1
                    else:
                        0
                "#},
                "parse error",
            ),
            value(
                indoc! {r#"
                    m = map(["a": 1])
                    not m["a"].is_none()
                "#},
                "true",
            ),
            value(
                indoc! {"
                    xs = [1, 2]
                    x = 1
                    sum([1 for y in xs if y == x]) > 0
                "},
                "true",
            ),
        ],
    ),
    row(
        "`while`",
        &[refused(
            indoc! {"
                x := 0
                while x < 3:
                    x += 1
                x
            "},
            "parse error",
        )],
    ),
    row(
        "`print(line)`",
        &[refused(
            "print(\"hello\")\n",
            "Unbound variable: 'print'",
        )],
    ),
    row(
        "a loop relying on iteration order",
        &[value(
            indoc! {r#"
                acc := ""
                for s in ["a", "b", "c"]:
                    acc := acc + s
                acc
            "#},
            "\"abc\"",
        )],
    ),
    // ---- State and transactions
    row(
        "`out = []` then `out.append(v)`",
        &[
            refused(
                indoc! {"
                    out = defer()
                    out << 1
                    out
                "},
                "`defer()` no longer introduces a feed",
            ),
            value(
                indoc! {"
                    out: Feed(_)
                    for x in [1, 2]:
                        out << x
                    sum(out)
                "},
                "3",
            ),
        ],
    ),
    row(
        "a global shared by two handlers",
        &[
            refused(
                indoc! {"
                    x: Cell(Int) := 0
                    for i in [1]:
                        x += i
                    await_final(x)
                "},
                "this requires `Transaction` outside a `with begin():` block",
            ),
            value(
                indoc! {"
                    x: Cell(Int) := 0
                    for i in [1, 2]:
                        with begin():
                            x += i
                    await_final(x)
                "},
                "3",
            ),
        ],
    ),
    row(
        "a list or counter passed to a helper that fills it, `emit(out, v)`",
        &[
            refused(
                indoc! {"
                    def emit(o, v):
                        o << v
                    out: Feed(Int)
                    emit(out, 1)
                    sum(out)
                "},
                "`out` goes to a parameter that borrows it; pass `&out`",
            ),
            value(
                indoc! {"
                    def emit(o, v):
                        o << v
                    out: Feed(Int)
                    emit(&out, 1)
                    emit(&out, 2)
                    sum(out)
                "},
                "3",
            ),
            value(
                indoc! {"
                    def bump(c, n):
                        c += n
                    total := 0
                    for x in [1, 2]:
                        bump(&total, x)
                    total
                "},
                "3",
            ),
        ],
    ),
    row(
        "a module's global that other files assign, `ledger.balance += n`",
        &[
            refused(
                indoc! {"
                    run m as r
                    1
                "},
                "a place declaration cannot be public; export a value read or a function instead",
            ).with(&[(
                "m",
                indoc! {"
                    pub x: Cell(Int) := 0
                    for i in [1]:
                        with begin():
                            x += i
                "},
            )]),
            value(
                indoc! {"
                    run m as r
                    for i in [5]:
                        with begin():
                            r::add(i)
                    r::total()
                "},
                "5",
            )
            .with(&[(
                "m",
                indoc! {"
                    x: Cell(Int) := 0
                    pub def add(n: Int):
                        x += n
                        n
                    pub def total():
                        await_final(x)
                "},
            )]),
        ],
    ),
    row(
        "a helper that opens its own transaction, called from another",
        &[refused(
            indoc! {"
                x: Cell(Int) := 0
                def bump(n):
                    with begin():
                        x += n
                for i in [1]:
                    with begin():
                        bump(i)
                await_final(x)
            "},
            "this commits a transaction inside a `with begin():` block's body, directly or through a call; transactions do not nest",
        )],
    ),
    row(
        "a `for` inside `with begin():`",
        &[
            refused(
                indoc! {"
                    x: Cell(Int) := 0
                    for i in [1]:
                        with begin():
                            for j in [1, 2]:
                                x += j
                    await_final(x)
                "},
                "a `with begin():` block supports mutable writes (`x := …`, `x += …`), local bindings",
            ),
            value(
                indoc! {"
                    x: Cell(Int) := 0
                    for i in [1]:
                        with begin():
                            x += sum([j for j in [1, 2]])
                    await_final(x)
                "},
                "3",
            ),
        ],
    ),
    row(
        "importing a module that keeps a counter",
        &[
            refused(
                indoc! {"
                    import counter
                    for i in [1]:
                        with begin():
                            counter::bump(i)
                    1
                "},
                "module `counter` is run, since its top level causes `WriteCell(count)`, so importing it is an error: run it instead",
            )
            .with(&[(
                "counter",
                indoc! {"
                    count: Cell(Int) := 0
                    pub def bump(n: Int):
                        count += n
                        n
                    pub def total():
                        await_final(count)
                "},
            )]),
            value(
                indoc! {"
                    run counter as c
                    for i in [1, 2]:
                        with begin():
                            c::bump(i)
                    c::total()
                "},
                "3",
            )
            .with(&[(
                "counter",
                indoc! {"
                    count: Cell(Int) := 0
                    pub def bump(n: Int):
                        count += n
                        n
                    pub def total():
                        await_final(count)
                "},
            )]),
        ],
    ),
    row(
        "a name assigned inside `with` and used after",
        &[
            refused(
                indoc! {"
                    x: Cell(Int) := 0
                    for i in [1]:
                        with begin():
                            got = x + 1
                            x := got
                        y = got
                    await_final(x)
                "},
                "Unbound variable: 'got'",
            ),
            value(
                indoc! {"
                    x: Cell(Int) := 5
                    out: Feed(_)
                    for i in [1]:
                        v = with begin():
                            x += i
                            x
                        out << v
                    sum(out)
                "},
                "6",
            ),
        ],
    ),
    row(
        "`with begin(): pass`",
        &[refused(
            indoc! {"
                x: Cell(Int) := 0
                for i in [1]:
                    with begin():
                        pass
                await_final(x)
            "},
            "this `with begin():` block does nothing",
        )],
    ),
    row(
        "a mutable field in an object",
        &[refused(
            indoc! {"
                type Acct = {bal: Mut(Int)}
                1
            "},
            "a `Mut(…)` type is written only as the whole type of a declaration or a parameter",
        )],
    ),
    row(
        "`with lock as t:`, `abort()`",
        &[refused(
            indoc! {"
                x: Cell(Int) := 0
                for i in [1]:
                    with t = begin():
                        x += i
                await_final(x)
            "},
            "the `with t = begin():` transaction handle is not supported yet",
        )],
    ),
    row(
        "`del state` across a deploy",
        &[refused(
            indoc! {"
                x: Cell(Int) := 0
                @Discard
                y
                for i in [1]:
                    with begin():
                        x += i
                await_final(x)
            "},
            "`@Discard` is not supported yet",
        )],
    ),
    // ---- Missing builtins and statements
    row(
        "`len(xs)`, `count(xs)`",
        &[
            refused("len([1, 2])\n", "Unbound variable: 'len'"),
            value(
                indoc! {"
                    xs = [1, 2]
                    sum([1 for x in xs])
                "},
                "2",
            ),
        ],
    ),
    row(
        "`s.split(\" \")`, `s.startswith(p)`, `int(s)`",
        &[
            refused(
                indoc! {r#"
                    s = "a b"
                    s.split(" ")
                "#},
                "no type this module declares or reaches has a method `split`",
            ),
            refused("int(\"3\")\n", "Unbound variable: 'int'"),
            value(
                indoc! {r#"
                    import std::string
                    string::starts_with("ab", "a") and string::parse_int("12").unwrap_or(0) == 12
                "#},
                "true",
            ),
        ],
    ),
    row(
        "`s.find(p)`, `s * n`, `ord(c)`, `chr(n)`, `s.isdigit()`",
        &[
            refused(
                indoc! {r#"
                    s = "ab"
                    s.find("b")
                "#},
                "no type this module declares or reaches has a method `find`",
            ),
            refused(
                indoc! {r#"
                    s = "ab"
                    s * 2
                "#},
                "No Multipliable instance for `*`: operand 1 is String, ",
            ),
            refused("ord(\"a\")\n", "Unbound variable: 'ord'"),
            value(
                indoc! {r#"
                    import std::string
                    string::find("abc", "c").unwrap_or(-1)
                "#},
                "2",
            ),
            value(
                indoc! {r#"
                    import std::string
                    string::repeat("ab", 2)
                "#},
                "\"abab\"",
            ),
        ],
    ),
    row(
        "`base64.b64encode(s)`, `urllib.parse.quote(s)`, `html.escape(s)`, `json.dumps(s)`",
        &[
            refused(
                indoc! {"
                    import base64
                    1
                "},
                "no module `base64`: there is no file `base64.cambra`",
            ),
            value(
                indoc! {r#"
                    import std::encoding
                    encoding::base64_encode("hi")
                "#},
                "\"aGk=\"",
            ),
        ],
    ),
    row(
        "`hashlib.sha256(s.encode()).hexdigest()`, `hmac.new(key, msg, sha256).hexdigest()`, `hash(s)`",
        &[
            refused(
                indoc! {r#"
                    s = "abc"
                    hashlib.sha256(s)
                "#},
                "no type this module declares or reaches has a method `sha256`",
            ),
            refused("hash(\"abc\")\n", "Unbound variable: 'hash'"),
            value(
                indoc! {r#"
                    import std::hash
                    hash::sha256_hex("abc")
                "#},
                "\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\"",
            ),
        ],
    ),
    row(
        "`urlsplit(target).path`, `parse_qs(urlsplit(target).query)`, `parse_qs(body)`",
        &[
            refused("urlsplit(\"/a?q=1\")\n", "Unbound variable: 'urlsplit'"),
            refused("parse_qs(\"q=1\")\n", "Unbound variable: 'parse_qs'"),
            value(
                indoc! {r#"
                    import std::http
                    http::path("/a?q=1") + http::query_param("/a?q=1", "q").unwrap_or("")
                "#},
                "\"/a1\"",
            ),
        ],
    ),
    row(
        "`os.environ[\"API_KEY\"]`, a config file",
        &[refused("env(\"API_KEY\")\n", "Unbound variable: 'env'")],
    ),
    row(
        "`import time`, `import random`",
        &[
            refused(
                indoc! {"
                    import time
                    1
                "},
                "no module `time`: there is no file `time.cambra`",
            ),
            value(
                indoc! {"
                    import std::time
                    time::as_seconds(time::minutes(2))
                "},
                "120",
            ),
            value(
                indoc! {"
                    import std::random
                    x = random::next()
                    x == x
                "},
                "true",
            ),
        ],
    ),
    row(
        "`del m[k]`",
        &[refused(
            indoc! {r#"
                m = map(["a": 1])
                del m["a"]
                1
            "#},
            "parse error",
        )],
    ),
    row(
        "`import x`",
        &[refused(
            indoc! {"
                import x
                1
            "},
            "no module `x`: there is no file `x.cambra`",
        )],
    ),
    row(
        "a module parameter used as a route's port, method or path",
        &[refused(
            indoc! {r#"
                run route(path="/a") as r
                1
            "#},
            "`path` is a parameter without `const`, so it is not a constant",
        )
        .with(&[(
            "route",
            indoc! {r#"
                param path: String
                import std::http
                run std::http::serve(port="18473", method="GET", path=path) as server
                server::respond([http::ok_text(q.body()) for q in server::requests])
            "#},
        )])],
    ),
    row(
        "`assert`, `class`",
        &[
            refused(
                indoc! {"
                    assert 1 == 1
                    1
                "},
                "parse error",
            ),
            refused(
                indoc! {"
                    class Bill:
                        pass
                    1
                "},
                "parse error",
            ),
        ],
    ),
    row(
        "a capitalized entry file",
        &[refused(
            "1\n",
            "does not name a module: module name `Main` must begin with a lowercase letter",
        )
        .in_file("Main.cambra")],
    ),
];

/// A table row as the Markdown writes it: its first and last cells, and its line.
struct TableRow {
    habit: String,
    diagnostic: String,
    line: usize,
}

/// The cells of a table line, split at each `|` no backslash escapes.
fn cells(line: &str) -> Vec<String> {
    let mut cells = vec![String::new()];
    let mut escaped = false;
    for c in line.chars() {
        if c == '|' && !escaped {
            cells.push(String::new());
        } else {
            cells.last_mut().unwrap().push(c);
        }
        escaped = c == '\\';
    }
    // A line starts and ends with `|`, so the first and last pieces are empty.
    cells[1..cells.len() - 1]
        .iter()
        .map(|cell| cell.trim().to_owned())
        .collect()
}

fn table_rows() -> Vec<TableRow> {
    TABLE
        .lines()
        .enumerate()
        .filter(|(_, line)| line.starts_with('|'))
        .map(|(index, line)| (index + 1, cells(line)))
        .filter(|(_, cells)| cells[0] != "Python habit" && cells[0] != "---")
        .map(|(line, cells)| {
            assert_eq!(
                cells.len(),
                3,
                "python-habits.md:{line} has {} cells; a `|` inside a cell is written `\\|`",
                cells.len()
            );
            TableRow {
                habit: cells[0].clone(),
                diagnostic: cells[2].clone(),
                line,
            }
        })
        .collect()
}

fn load(case: &Case) -> Result<LoadedProgram, String> {
    if case.on_disk.is_empty() {
        let mut files = case
            .modules
            .iter()
            .fold(InMemory::default(), |files, (path, text)| {
                files.with(path, *text)
            });
        let root = RootFile {
            path: "main.cambra".to_owned(),
            module: None,
            text: case.root.to_owned(),
        };
        return Ok(LoadedProgram::load(root, &mut files));
    }
    let dir = std::env::temp_dir().join(format!("cambra-skill-habits-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory is creatable");
    let root: &Path = &dir.join(case.on_disk);
    std::fs::write(root, case.root).expect("the root file is writable");
    let loaded = LoadedProgram::read(root);
    let _ = std::fs::remove_dir_all(&dir);
    loaded
}

/// What a case's program did on this build.
enum Outcome {
    /// Loading or compiling returned these diagnostics, rendered.
    Refused(String),
    /// The program compiled, and its case expects a refusal, so it was not run.
    Compiled,
    /// The program ran to this result, in canonical form.
    Value(String),
    /// The program failed without a diagnostic: the compiler or the interpreter panicked, the
    /// planner refused it, or it has no result.
    Failed(String),
}

/// `body`'s result, or the message it panics with.
fn catching<T>(body: impl FnOnce() -> T) -> Result<T, String> {
    quietly(|| panic::catch_unwind(AssertUnwindSafe(body))).map_err(|panic| panic_message(&*panic))
}

fn outcome(case: &Case) -> Outcome {
    let loaded = match load(case) {
        Ok(loaded) => loaded,
        Err(message) => return Outcome::Refused(message),
    };
    let mut ctx = GlobalContext::default();
    let mut compiled = match catching(|| compile_program(&mut ctx, &loaded, Box::new(|| {}))) {
        Ok(Ok(compiled)) => compiled,
        Ok(Err(errors)) => return Outcome::Refused(render_errors(&errors, loaded.sources())),
        Err(panic) => return Outcome::Failed(panic),
    };
    // A habit that compiles is reported without running it, since a program that serves HTTP
    // runs until it is stopped.
    if matches!(case.expect, Expect::Refused(_)) {
        return Outcome::Compiled;
    }
    let run = || {
        let finished = cambra::interpreter::dispatcher::run_program(&mut compiled, 1)
            .map_err(|refused| format!("the planner refuses the program: {refused}"))?;
        let mut tile = finished.main.ok_or("the program has no main output")?;
        tile.compact();
        Ok::<_, String>(tile_to_canonical(tile))
    };
    match catching(run) {
        Ok(Ok(value)) => Outcome::Value(value),
        Ok(Err(message)) | Err(message) => Outcome::Failed(message),
    }
}

/// The diagnostic lines of a rendered failure, for a report that fits a terminal.
fn brief(message: &str) -> String {
    let lines: Vec<&str> = message
        .lines()
        .filter(|line| {
            line.contains("╰─") || line.starts_with("Error") || line.contains("panicked")
        })
        .map(|line| line.trim_start_matches([' ', '│', '╰', '─']))
        .collect();
    if lines.is_empty() {
        message.chars().take(300).collect()
    } else {
        lines.join("; ")
    }
}

/// Why `case` of the row at `table` does not hold, or `None` when it does.
fn failure(case: &Case, table: &TableRow) -> Option<String> {
    let program = case.root.trim_end().replace('\n', "\n        ");
    match (&case.expect, outcome(case)) {
        (_, Outcome::Failed(message)) => Some(format!(
            "the program fails without a diagnostic ({}):\n        {program}",
            brief(&message)
        )),
        (Expect::Value(expected), Outcome::Value(actual)) if actual.trim() == *expected => None,
        (Expect::Value(expected), Outcome::Value(actual)) => Some(format!(
            "the CHL form gives `{}`, not `{expected}`:\n        {program}",
            actual.trim()
        )),
        (Expect::Value(_), Outcome::Refused(message)) => Some(format!(
            "the CHL form is refused ({}):\n        {program}",
            brief(&message)
        )),
        (Expect::Value(_), Outcome::Compiled) | (Expect::Refused(_), Outcome::Value(_)) => {
            unreachable!("`outcome` runs a program exactly when its case expects a value")
        }
        (Expect::Refused(diagnostic), Outcome::Compiled) => Some(format!(
            "the habit compiles, where the row quotes `{diagnostic}`:\n        {program}"
        )),
        (Expect::Refused(diagnostic), Outcome::Refused(message))
            if !message.contains(diagnostic) =>
        {
            Some(format!(
                "the habit's diagnostic is no longer `{diagnostic}` ({}):\n        {program}",
                brief(&message)
            ))
        }
        (Expect::Refused(diagnostic), Outcome::Refused(_))
            if !table.diagnostic.contains(diagnostic) =>
        {
            Some(format!(
                "main prints `{diagnostic}`, and the row's diagnostic cell does not quote it"
            ))
        }
        (Expect::Refused(_), Outcome::Refused(_)) => None,
    }
}

#[test]
fn every_row_holds_on_main() {
    on_large_stack(|| {
        let table = table_rows();
        let mut failures = Vec::new();
        for row in ROWS {
            let Some(table_row) = table.iter().find(|table_row| table_row.habit == row.habit)
            else {
                // `every_row_is_checked` reports a row the table does not have.
                continue;
            };
            for case in row.cases {
                if let Some(why) = failure(case, table_row) {
                    failures.push(format!(
                        "python-habits.md:{} {}\n    {why}",
                        table_row.line, row.habit
                    ));
                }
            }
        }
        assert!(
            failures.is_empty(),
            "{} case(s) of `.claude/skills/cambra-coding/references/python-habits.md` do not hold \
             on this build. Correct the row, and the case in `ROWS` with it:\n\n{}\n",
            failures.len(),
            failures.join("\n\n")
        );
    });
}

#[test]
fn every_row_is_checked() {
    let table = table_rows();
    let in_table: BTreeSet<&str> = table.iter().map(|row| row.habit.as_str()).collect();
    let checked: BTreeSet<&str> = ROWS.iter().map(|row| row.habit).collect();
    let unchecked: BTreeSet<&str> = UNCHECKED.iter().map(|(habit, _)| *habit).collect();
    assert_eq!(table.len(), in_table.len(), "two rows share a first cell");
    assert_eq!(
        ROWS.len() + UNCHECKED.len(),
        checked.len() + unchecked.len(),
        "`ROWS` or `UNCHECKED` names a row twice"
    );
    let both: Vec<&&str> = checked.intersection(&unchecked).collect();
    assert!(
        both.is_empty(),
        "`ROWS` and `UNCHECKED` both name these rows: {both:#?}"
    );

    let listed: BTreeSet<&str> = checked.union(&unchecked).copied().collect();
    let missing: Vec<&&str> = in_table.difference(&listed).collect();
    let stale: Vec<&&str> = listed.difference(&in_table).collect();
    assert!(
        missing.is_empty() && stale.is_empty(),
        "`ROWS` and python-habits.md list different rows. A row is named by its first cell, \
         copied as the Markdown writes it.\n  rows with no case: {missing:#?}\n  cases with no \
         row: {stale:#?}"
    );

    // A row that quotes a diagnostic has a program that gets it, and a row that quotes none
    // has a program that runs.
    for row in ROWS {
        let table_row = table.iter().find(|t| t.habit == row.habit).unwrap();
        let quotes_none = table_row.diagnostic == "—";
        let has = |refused: bool| {
            row.cases
                .iter()
                .any(|case| matches!(case.expect, Expect::Refused(_)) == refused)
        };
        assert!(
            has(!quotes_none),
            "python-habits.md:{} {}: the row {}, and no case in `ROWS` {}",
            table_row.line,
            row.habit,
            if quotes_none {
                "quotes no diagnostic"
            } else {
                "quotes a diagnostic"
            },
            if quotes_none {
                "runs its CHL form"
            } else {
                "is refused with it"
            },
        );
    }
}
