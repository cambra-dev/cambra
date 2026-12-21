//! The rows of the `cambra-coding` skill's Python-habits table, run through the `cambra`
//! executable.
//!
//! `.claude/skills/cambra-coding/references/python-habits.md` maps a Python habit to its CHL form
//! and to the diagnostic main prints for the habit. An agent looks a diagnostic up there, so a row
//! that quotes a reworded message, or refuses a form main now accepts, misleads it. [`ROWS`] holds
//! a program or two per row, each run as an agent runs one, `cambra <root>`:
//!
//! - a **refused** program commits the habit. The executable refuses it with a diagnostic that
//!   contains the text the case names, and the row's diagnostic cell quotes that same text, so the
//!   test and the table cannot disagree. A panic never stands for the refusal;
//! - a program that **writes** is written in the CHL form the row gives, and writes its result to
//!   standard output, as the lines the case names.
//!
//! [`every_row_holds_on_main`] runs them all and reports every row that fails.
//! [`every_row_is_checked`] fails when the table and [`ROWS`] list different rows, so a new row
//! needs a case here, or an entry in [`UNCHECKED`] saying why it has none.

use std::collections::BTreeSet;
use std::fs;
use std::process::{ExitStatus, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use indoc::indoc;

use crate::it::cli::{self, RunningProgram, ScratchDir};

const TABLE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/.claude/skills/cambra-coding/references/python-habits.md"
));

/// What a case's program does on main.
enum Expect {
    /// The executable refuses the program with a diagnostic containing this text.
    Refused(&'static str),
    /// The program runs and writes these lines to standard output, in any order.
    Writes(&'static [&'static str]),
}

struct Case {
    root: &'static str,
    /// The program's other modules, by module path.
    modules: &'static [(&'static str, &'static str)],
    /// The root's file name, for a row about the file. Empty for `main.cambra`.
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

const fn writes(root: &'static str, lines: &'static [&'static str]) -> Case {
    Case {
        root,
        modules: &[],
        on_disk: "",
        expect: Expect::Writes(lines),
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    r = (a=1, b="x")
                    stdout::writeln(string::from_int(r.a))
                "#},
                &["1"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    cfg: {port: Int, host: String} = (port=80, host="h")
                    stdout::writeln(string::from_int(cfg.replacing(port=443).appending(region="eu").port))
                "#},
                &["443"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    t = (1, 2)
                    stdout::writeln(string::from_int(t.0))
                "},
                &["1"],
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
                "No Indexable instance for Indexable::values: operand 1 is String",
            ),
            refused(
                indoc! {r#"
                    s = "abc"
                    s[1:3]
                "#},
                "found ':', expected binary operator, comparison operator, boolean operator, postfix operation, 'if', '<<', '->', '=>'",
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    s = "abc"
                    stdout::writeln(string::slice(s, 0, 1) + string::slice(s, 1, 3) + string::slice(s, -2, string::len(s)))
                "#},
                &["abcbc"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    x = True
                    stdout::writeln("true" if x else "false")
                "#},
                &["true"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Option(Int) = Option::none
                    match x:
                        case Option::some(v): stdout::writeln(string::from_int(v))
                        case Option::none: stdout::writeln(string::from_int(0))
                "},
                &["0"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    stdout::writeln(string::from_int(7 // 2))
                "},
                &["3"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::math
                    import std::string
                    stdout::writeln(string::from_int(math::mod(7, 2)))
                "},
                &["1"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    stdout::writeln(string::from_int(2 ** 3))
                "},
                &["8"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    stdout::writeln("true" if True & False | True ^ False else "false")
                "#},
                &["true"],
            ),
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::math
                    import std::string
                    stdout::writeln(string::from_int(math::abs(-3) + math::max_of(1, 2) + math::min_of(4, 5)))
                "},
                &["9"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    stdout::writeln("a" + "b")
                "#},
                &["ab"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    stdout::writeln(string::from_int(3) + "x")
                "#},
                &["3x"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    x = 1
                    if x != 0:
                        stdout::writeln("1")
                    else:
                        stdout::writeln("2")
                "#},
                &["1"],
            ),
        ],
    ),
    row(
        "`y = a if c else b`",
        &[writes(
            indoc! {r"
                import std::io::stdout
                import std::string
                c = 3 > 5
                y = 1 if c else 2
                stdout::writeln(string::from_int(y))
            "},
            &["2"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def pick(c):
                        if c:
                            1
                        else:
                            2
                    y = pick(3 > 5)
                    stdout::writeln(string::from_int(y))
                "},
                &["2"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    s = `running
                    stdout::writeln("true" if s == `running else "false")
                "#},
                &["true"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    type Bill = {bill_id: String}
                    b = Bill::new(bill_id="42")
                    stdout::writeln(b.extract().bill_id)
                "#},
                &["42"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    type Shape:
                        circle(Int)
                        rect(Int, Int)
                    s = Shape::circle(2)
                    match s:
                        case Shape::circle(r): stdout::writeln(string::from_int(r))
                        case Shape::rect(w, h): stdout::writeln(string::from_int(w * h))
                "},
                &["2"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    limit = 3
                    stdout::writeln(string::from_int(limit + 1))
                "},
                &["4"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    xs: List(Int) = box([1, 2])
                    stdout::writeln(string::from_int(sum(xs)))
                "},
                &["3"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m: Map(String, Int) = box(map(["a": 1]))
                    stdout::writeln(string::from_int(m["a"].unwrap_or(0)))
                "#},
                &["1"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m: Map(String, Int) = empty_map()
                    stdout::writeln(string::from_int(m["a"].unwrap_or(0)))
                "#},
                &["0"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    counts: Cell(Map(String, Int)) := empty_map()
                    for x in ["a"]:
                        with begin():
                            counts[x] := 1
                    done = await_final(counts)
                    stdout::writeln(string::from_int(done["a"].unwrap_or(0)))
                "#},
                &["1"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m = map(["a": 1])
                    stdout::writeln(string::from_int(m["b"].unwrap_or(0)))
                "#},
                &["0"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m = map(["a": 1])
                    match m["a"]:
                        case Option::some(v): stdout::writeln(string::from_int(v))
                        case Option::none: stdout::writeln(string::from_int(0))
                "#},
                &["1"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    xs = [10, 20, 30]
                    stdout::writeln(string::from_int(xs[1]!))
                "},
                &["20"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    f = \x -> x + 1
                    g = \ -> 3
                    stdout::writeln(string::from_int(f(1) + g()))
                "},
                &["5"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def f(r):
                        r.a + r.b
                    stdout::writeln(string::from_int(f(a=1, b=2)))
                "},
                &["3"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def f(r):
                        r.a + r.b
                    stdout::writeln(string::from_int(f((a=1, b=2))))
                "},
                &["3"],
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
                "`return` is not supported: a block's value is its last statement's value",
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def f(x):
                        if x > 0:
                            1
                        else:
                            0
                    stdout::writeln(string::from_int(f(1)))
                "},
                &["1"],
            ),
        ],
    ),
    row(
        "`pass`",
        &[
            refused(
                indoc! {"
                    def todo(x):
                        pass
                    todo(1)
                "},
                "Unbound variable: 'pass'",
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    for m in [`a(2), `b(3)]:
                        match m:
                            case `a(n):
                                stdout::writeln(string::from_int(n))
                            case `b(_):
                                ()
                "#},
                &["2"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Cell(Int) := 0
                    def bump(n: Int):
                        x += n
                        n
                    def apply(f, v):
                        f(v)
                    for i in [1]:
                        with begin():
                            apply(bump, i)
                    stdout::writeln(string::from_int(await_final(x)))
                "},
                &["1"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Cell(Int) := 0
                    def bump(n: Int):
                        x += n
                        n
                    def apply(f: (Int => Int requires _ causes _), v: Int):
                        f(v)
                    for i in [1]:
                        with begin():
                            apply(bump, i)
                    stdout::writeln(string::from_int(await_final(x)))
                "},
                &["1"],
            ),
        ],
    ),
    row(
        "a generic function",
        &[
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def first(T, a: T, b: T) => T:
                        a
                    stdout::writeln(string::from_int(first(1, 2)))
                "},
                &["1"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def big(T, a: T, b: T) => T requires Orderable(T, T):
                        if a > b:
                            a
                        else:
                            b
                    stdout::writeln(string::from_int(big(1, 2)))
                "},
                &["2"],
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
        "a `match` with arms only for the cases that can occur",
        &[
            refused(
                indoc! {"
                    def f(o: {Option(Int) where not _.is_none()}) => Int:
                        match o:
                            case Option::some(v): v
                    f(Option::some(4))
                "},
                "`match` over `Option` has no arm for `Option::none`",
            ),
            writes(
                indoc! {"
                    import std::io::stdout
                    import std::string
                    def f(o: {Option(Int) where not _.is_none()}) => Int:
                        match o:
                            case Option::some(v): v
                            case Option::none: unreachable
                    stdout::writeln(string::from_int(f(Option::some(4))))
                "},
                &["4"],
            ),
        ],
    ),
    row(
        "a `yield` generator with setup and several loops",
        &[writes(
            indoc! {r"
                import std::io::stdout
                import std::string
                def gen(xs):
                    for x in xs:
                        yield x + 1
                stdout::writeln(string::from_int(sum(gen([1, 2]))))
            "},
            &["5"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    total := 0
                    for x in [1, 2]:
                        total += x
                    stdout::writeln(string::from_int(total))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    acc := 0
                    for x in [1, 2]:
                        acc += x
                    stdout::writeln(string::from_int(acc))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    pairs = [(1, 2), (3, 4)]
                    t := 0
                    for (a, b) in pairs:
                        t += a * b
                    stdout::writeln(string::from_int(t))
                "},
                &["14"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m = map(["a": 1, "b": 2])
                    t := 0
                    for v in m:
                        t += v
                    stdout::writeln(string::from_int(t))
                "#},
                &["3"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    m = map(["a": 1, "b": 2])
                    t := 0
                    for k in keys(m):
                        t += m[k]!
                    stdout::writeln(string::from_int(t))
                "#},
                &["3"],
            ),
        ],
    ),
    row(
        "`{k: sum(...) for k, g in groupby(...)}`",
        &[writes(
            indoc! {r#"
                import std::io::stdout
                import std::string
                sales = [(region="e", amount=1), (region="w", amount=2), (region="e", amount=3)]
                totals = [sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)]
                for total in totals:
                    stdout::writeln(string::from_int(total))
            "#},
            &["4", "2"],
        )],
    ),
    row(
        "`[[x] for x in xs]`",
        &[
            refused(
                indoc! {r#"
                    import std::io::stdout
                    xs = [1, 2]
                    _ = [[x] for x in xs]
                    stdout::writeln("done")
                "#},
                "a list element must be a constant, but this one varies with `x`",
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    xs = [1, 2]
                    stdout::writeln(string::from_int(sum([p.0 + p.1 for p in [(x, 1) for x in xs]])))
                "},
                &["5"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    m = map(["a": 1])
                    stdout::writeln("true" if not m["a"].is_none() else "false")
                "#},
                &["true"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    xs = [1, 2]
                    x = 1
                    stdout::writeln("true" if sum([1 for y in xs if y == x]) > 0 else "false")
                "#},
                &["true"],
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
        "a loop or `if` that only computes locals, `for x in xs: y = x + 1`",
        &[
            refused(
                indoc! {r#"
                    import std::io::stdout
                    c = 1 > 0
                    if c:
                        y = 1
                    stdout::writeln("done")
                "#},
                "this statement causes nothing and its value is discarded, so it does nothing: \
                 remove it, or write `_ = …` to compute it and keep nothing",
            ),
            refused(
                indoc! {r#"
                    import std::io::stdout
                    for x in [1, 2]:
                        y = x + 1
                    stdout::writeln("done")
                "#},
                "this statement causes nothing, so it does nothing: remove it",
            ),
        ],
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
        &[writes(
            indoc! {r#"
                import std::io::stdout
                acc := ""
                for s in ["a", "b", "c"]:
                    acc := acc + s
                stdout::writeln(acc)
            "#},
            &["abc"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    out: Feed(_)
                    for x in [1, 2]:
                        out << x
                    stdout::writeln(string::from_int(sum(out)))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Cell(Int) := 0
                    for i in [1, 2]:
                        with begin():
                            x += i
                    stdout::writeln(string::from_int(await_final(x)))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def emit(o, v):
                        o << v
                    out: Feed(Int)
                    emit(&out, 1)
                    emit(&out, 2)
                    stdout::writeln(string::from_int(sum(out)))
                "},
                &["3"],
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    def bump(c, n):
                        c += n
                    total := 0
                    for x in [1, 2]:
                        bump(&total, x)
                    stdout::writeln(string::from_int(total))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    run m as r
                    for i in [5]:
                        with begin():
                            r::add(i)
                    stdout::writeln(string::from_int(r::total()))
                "},
                &["5"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Cell(Int) := 0
                    for i in [1]:
                        with begin():
                            x += sum([j for j in [1, 2]])
                    stdout::writeln(string::from_int(await_final(x)))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    run counter as c
                    for i in [1, 2]:
                        with begin():
                            c::bump(i)
                    stdout::writeln(string::from_int(c::total()))
                "},
                &["3"],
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    x: Cell(Int) := 5
                    out: Feed(_)
                    for i in [1]:
                        v = with begin():
                            x += i
                            x
                        out << v
                    stdout::writeln(string::from_int(sum(out)))
                "},
                &["6"],
            ),
        ],
    ),
    row(
        "`with begin(): ()`",
        &[refused(
            indoc! {"
                x: Cell(Int) := 0
                for i in [1]:
                    with begin():
                        ()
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
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::string
                    xs = [1, 2]
                    stdout::writeln(string::from_int(sum([1 for x in xs])))
                "},
                &["2"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    stdout::writeln("true" if string::starts_with("ab", "a") and string::parse_int("12").unwrap_or(0) == 12 else "false")
                "#},
                &["true"],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    stdout::writeln(string::from_int(string::find("abc", "c").unwrap_or(-1)))
                "#},
                &["2"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::string
                    stdout::writeln(string::repeat("ab", 2))
                "#},
                &["abab"],
            ),
        ],
    ),
    row(
        "`base64.b64encode(s)`, `urllib.parse.quote(s)`, `html.escape(s)`, `json.dumps(s)`",
        &[
            refused(
                "import base64\n",
                "no module `base64`: there is no file",
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::encoding
                    stdout::writeln(encoding::base64_encode("hi"))
                "#},
                &["aGk="],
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
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::hash
                    stdout::writeln(hash::sha256_hex("abc"))
                "#},
                &["ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"],
            ),
        ],
    ),
    row(
        "`urlsplit(target).path`, `parse_qs(urlsplit(target).query)`, `parse_qs(body)`",
        &[
            refused("urlsplit(\"/a?q=1\")\n", "Unbound variable: 'urlsplit'"),
            refused("parse_qs(\"q=1\")\n", "Unbound variable: 'parse_qs'"),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::http
                    stdout::writeln(http::path("/a?q=1") + http::query_param("/a?q=1", "q").unwrap_or(""))
                "#},
                &["/a1"],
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
                "import time\n",
                "no module `time`: there is no file",
            ),
            writes(
                indoc! {r"
                    import std::io::stdout
                    import std::time
                    import std::string
                    stdout::writeln(string::from_int(time::as_seconds(time::minutes(2))))
                "},
                &["120"],
            ),
            writes(
                indoc! {r#"
                    import std::io::stdout
                    import std::random
                    x = random::next()
                    stdout::writeln("true" if x == x else "false")
                "#},
                &["true"],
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
            "import x\n",
            "no module `x`: there is no file",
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

/// How long a case's program may run. A habit that compiles may serve HTTP, which runs until it
/// is stopped, so a refused case whose program still runs at the deadline counts as compiled.
const RUN_LIMIT: Duration = Duration::from_secs(60);

/// What a case's program did on this build.
enum Outcome {
    /// The executable refused the program, with this standard error.
    Refused(String),
    /// The program compiled, and its case expects a refusal.
    Compiled,
    /// The program ran and exited, having written this standard output.
    Wrote(String),
    /// The program failed without a diagnostic: the executable panicked or did not exit.
    Failed(String),
}

/// Run `case`'s program through the executable, its root and modules written to a scratch
/// directory.
fn outcome(case: &Case) -> Outcome {
    let dir = ScratchDir::new();
    let root_name = if case.on_disk.is_empty() {
        "main.cambra"
    } else {
        case.on_disk
    };
    let root = dir.write(root_name, case.root);
    for (module, text) in case.modules {
        dir.write(&format!("{module}.cambra"), text);
    }
    let mut command = cli::command();
    command
        .arg(root)
        .stdin(Stdio::null())
        .stdout(dir.create("stdout"))
        .stderr(dir.create("stderr"));
    let mut program = RunningProgram::spawn(&mut command, dir);
    let status = exit_within(&mut program, RUN_LIMIT);
    let read = |name: &str| fs::read_to_string(program.dir.path().join(name)).unwrap_or_default();
    let refused = matches!(case.expect, Expect::Refused(_));
    match status {
        None if refused => Outcome::Compiled,
        None => Outcome::Failed(format!("the program did not exit within {RUN_LIMIT:?}")),
        Some(status) if status.success() && refused => Outcome::Compiled,
        Some(status) if status.success() => Outcome::Wrote(read("stdout")),
        // The executable exits with 1 for a program it refuses, and a panic exits with 101.
        Some(status) if status.code() == Some(1) => Outcome::Refused(read("stderr")),
        Some(status) => Outcome::Failed(format!("exit {status}: {}", read("stderr"))),
    }
}

/// `program`'s exit status, or `None` when it is still running after `limit`.
fn exit_within(program: &mut RunningProgram, limit: Duration) -> Option<ExitStatus> {
    let deadline = Instant::now() + limit;
    loop {
        if let Some(status) = program.child.try_wait().expect("wait on cambra") {
            return Some(status);
        }
        if Instant::now() >= deadline {
            return None;
        }
        thread::sleep(Duration::from_millis(20));
    }
}

/// Whether `stdout` holds exactly `expected`'s lines, in any order: standard output does not
/// specify row order.
fn wrote_lines(stdout: &str, expected: &[&str]) -> bool {
    let mut actual: Vec<&str> = stdout.lines().collect();
    let mut expected = expected.to_vec();
    actual.sort_unstable();
    expected.sort_unstable();
    actual == expected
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
        (Expect::Writes(expected), Outcome::Wrote(actual)) if wrote_lines(&actual, expected) => {
            None
        }
        (Expect::Writes(expected), Outcome::Wrote(actual)) => Some(format!(
            "the CHL form writes {:?}, not {expected:?}:\n        {program}",
            actual.lines().collect::<Vec<_>>()
        )),
        (Expect::Writes(_), Outcome::Refused(message)) => Some(format!(
            "the CHL form is refused ({}):\n        {program}",
            brief(&message)
        )),
        (Expect::Writes(_), Outcome::Compiled) | (Expect::Refused(_), Outcome::Wrote(_)) => {
            unreachable!("`outcome` answers `Compiled` exactly when its case expects a refusal")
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

/// How many cases run at once. Each spawns the executable, which compiles `std` with its program.
const WORKERS: usize = 2;

#[test]
fn every_row_holds_on_main() {
    let table = table_rows();
    // Each case with its row and the row's table entry, in table order. `every_row_is_checked`
    // reports a row the table does not have.
    let cases: Vec<(&Row, &TableRow, &Case)> = ROWS
        .iter()
        .filter_map(|row| {
            let table_row = table
                .iter()
                .find(|table_row| table_row.habit == row.habit)?;
            Some(row.cases.iter().map(move |case| (row, table_row, case)))
        })
        .flatten()
        .collect();
    let next = AtomicUsize::new(0);
    let mut failures: Vec<(usize, String)> = thread::scope(|scope| {
        let workers: Vec<_> = (0..WORKERS)
            .map(|_| {
                scope.spawn(|| {
                    let mut found = Vec::new();
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some((row, table_row, case)) = cases.get(at) else {
                            return found;
                        };
                        if let Some(why) = failure(case, table_row) {
                            found.push((
                                at,
                                format!(
                                    "python-habits.md:{} {}\n    {why}",
                                    table_row.line, row.habit
                                ),
                            ));
                        }
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().expect("a worker runs its cases"))
            .collect()
    });
    failures.sort_by_key(|(at, _)| *at);
    let failures: Vec<String> = failures.into_iter().map(|(_, failure)| failure).collect();
    assert!(
        failures.is_empty(),
        "{} case(s) of `.claude/skills/cambra-coding/references/python-habits.md` do not hold \
         on this build. Correct the row, and the case in `ROWS` with it:\n\n{}\n",
        failures.len(),
        failures.join("\n\n")
    );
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
