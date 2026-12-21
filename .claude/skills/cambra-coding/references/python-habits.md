# Python habits and their CHL forms

Each row compiled on main as written, and a run decides when a row and main disagree. The
diagnostic column is the start of the message main prints, so a diagnostic seen while running a
program can be looked up here. Where a row cites a spec section, that section owns the
rule.

## Contents

- [Values and syntax](#values-and-syntax)
- [Functions](#functions)
- [Loops and comprehensions](#loops-and-comprehensions)
- [State and transactions](#state-and-transactions)
- [Missing builtins and statements](#missing-builtins-and-statements)

## Values and syntax

| Python habit | CHL | Diagnostic for the habit |
| --- | --- | --- |
| `{"a": 1}` or `{a: 1}` as a record | `(a=1, b="x")`; `{…}` is type syntax only (spec [2.4 Atoms](../../../../docs/chl-spec.md#24-atoms)) | `` `{…}` is type syntax: a record type `{field: T}` or a tuple type `{T, U}`; a map is constructed with `map([k: v])` `` |
| `{**cfg, "port": 443}`, `dataclasses.replace(cfg, port=443)` | `cfg.replacing(port=443)` copies `cfg` with the fields it has replaced, and the copy keeps `cfg`'s type, so each new value must fit that type: annotate `cfg: {port: Int, host: String} = (port=80, host="h")` for a field to hold a value other than its literal. `cfg.appending(region="eu")` adds fields `cfg` lacks (spec [Replacing and appending fields](../../../../docs/chl-spec.md#replacing-and-appending-fields)) | `` `{…}` is type syntax ``; without the annotation, ``Type mismatch for Replaces::replacing: expected {Int where _ == 80}, found {Int where _ == 443}`` |
| `t[0]` on a tuple | `t.0` | `Expected a function, found {…}` with a hint to project |
| `s[0]`, `s[1:3]` on a string | no subscript on a string: `string::slice(s, 0, 1)` is the first character, `string::slice(s, 1, 3)` the next two, and `string::slice(s, -2, string::len(s))` the last two | `s[0]`: ``No Indexable instance for Indexable::values: operand 1 is String, and no instance of `Indexable` accepts a type there``; `s[1:3]`: parse error, `found ':', expected binary operator, comparison operator, boolean operator, postfix operation, 'if', '<<', '->', '=>', '\|=>', '**', ']', '!', or ','` |
| `true`, `None` | `True`, `False`; absence is `Option::none` of `Option(T)` | `Unbound variable: 'true'` |
| `7 / 2`, `7 % 2` | `7 // 2`; there are no floats and no `%` operator: `math::mod(7, 2)`, after `import std::math`, is Python's `7 % 2`; `**` is integer power; `&`, `\|`, `^` are `Bool` operators | `lex error`, labelled `unrecognized token` |
| `abs(x)`, `max(a, b)`, `min(a, b)` | `import std::math`, then `math::abs(x)`, `math::max_of(a, b)` and `math::min_of(a, b)`; `max` and `min` are aggregates over one collection | `Unbound variable: 'abs'` / `aggregate functions require exactly one argument` |
| `f"{x}"`, `str(x)` | no formatting: `string::from_int(n)` converts an `Int`, and `+` concatenates `String`s | parse error / `Unbound variable: 'str'` |
| `if x:` on an `Int` | an explicit comparison; there is no truthiness | `Type mismatch for Case guard: expected Bool, found Int` |
| `y = a if c else b` | the same: the ternary is an expression (spec [3.6 Ternary](../../../../docs/chl-spec.md#36-ternary)) | — |
| `y = if c: …` with statements in a branch | an `if` block is a statement, not a value. Write a helper whose body is the `if`/`else` and bind its call; `y = with begin(): …` is the only block allowed on the right of `=` | `found 'else', expected statement` |
| `s == "running"` on a tag | `` s == `running ``: a tag is written with a backtick, not as a string, and variants compare by tag and payload ([Equality and order](../../../../docs/chl-spec.md#equality-and-order)) | ``No Equatable instance for `==`: operand 2 is String, …`` |
| `class Bill:` and `Bill(bill_id="42")` | `type Bill = {bill_id: String}`, built with `Bill::new(bill_id="42")` and read with `b.extract().bill_id`; `type Shape:` with one constructor per line for several, each written `circle(Int)` or `rect(Int, Int)` and built `Shape::circle(2)` ([6.8 Nominal types and methods](../../../../docs/chl-spec.md#68-nominal-types-and-methods)) | parse error |
| `LIMIT = 3` | a capitalized name declares a type alias; name a constant in `snake_case` | `` `LIMIT` is capitalized, so `LIMIT = …` declares a type alias `` |
| `xs: List[int] = [1, 2]` | `xs: List(Int) = box([1, 2])`; a literal is an `Array` until boxed (spec [7.4 `box`](../../../../docs/chl-spec.md#74-box)) | `Annotation mismatch: annotated as List(Int), but inferred as Array(2, Int)` |
| `m: dict = {…}` as a `Map` | `box(map([k: v, …]))`; `map(…)` re-keys a list of pairs, `box` makes it a `Map` | `Annotation mismatch: annotated as Map(String, Int), but inferred as …`; as a `Cell` initializer or an argument, ``(a plain collection reached a sum — a collection becomes a sum only through `box`)`` |
| `m = {}` as an empty map | `m: Map(String, Int) = empty_map()`, or `counts: Cell(Map(String, Int)) := empty_map()`. The annotation gives the key and value types, which an unannotated `empty_map()` has none of | `Nothing determines the type of this expression` |
| `m.get(k)`, `m.get(k, d)` | `m[k]` is an `Option(V)`: `m[k].unwrap_or(d)` is the value, or `d` where the key is absent, and `match` arms `case Option::some(v):` and `case Option::none:` tell the two apart; on a list, `xs[i]!` unwraps where `i` is an `Int` proven inside the list's range, at least 0 and below its length: `xs[1]!`, or `xs[i]! if 0 <= i and i < 3 else 0` under a guard bounding `i`. With the result bound, `r = xs[i]`, the arm `case Option::some(v):` of `match r:` reads the value; a guard `if not r.is_none()` proves nothing (spec [3.9 Subscript and attribute access](../../../../docs/chl-spec.md#39-subscript-and-attribute-access)) | ``no type this module declares or reaches has a method `get` `` |

## Functions

| Python habit | CHL | Diagnostic for the habit |
| --- | --- | --- |
| `lambda x: x + 1`, `(x) => x + 1` | `\x -> x + 1`, `\ -> 3` (spec [3.10 Lambda](../../../../docs/chl-spec.md#310-lambda)) | parse error / `` `T => U` is a function *type* `` |
| `def f(a, b=2)` | no default values. `f(a=1, b=2)` is one record argument, `f((a=1, b=2))`, read as `r.a` (spec [3.8 Function calls](../../../../docs/chl-spec.md#38-function-calls)) | parse error at `=` |
| `f(1, b=2)` | all positional or all named | `a call's arguments are all positional or all named` |
| `return x` | the body's last expression is its value; an `if`/`else`, `match` or `try` whose branches end in values replaces an early return. Lowering refuses every `return`, although the spec's unmarked text describes it | `` `return` is not supported: a block's value is its last statement's value `` |
| `pass` | there is no `pass`: a block that does nothing is `()`, as in `def todo(x): ()` or ``case `none: ()`` (spec [4. Statement semantics](../../../../docs/chl-spec.md#4-statement-semantics)) | ``Unbound variable: 'pass'`` |
| a recursive `def` | no recursion (spec [4.1 `def`](../../../../docs/chl-spec.md#41-def--function-definition)) | `Unbound variable: 'f'` |
| calling a `def` defined further down the file | define a function above its first use; there are no forward references | `Unbound variable: 'g'` |
| `def run(…)` | `run` is a keyword, the statement that runs a module; choose another name | ``found 'run', expected function name`` |
| `f: Callable[[int], int]` on a callback parameter | leave it unannotated, `def apply(f, x)`, so the callback's capabilities are inferred, or write `f: (Int => Int requires _ causes _)`, parenthesized in a parameter list. `f: Int => Int` admits only a function that requires and causes nothing (spec [6.9 Capabilities](../../../../docs/chl-spec.md#69-capabilities)) | ``this has `Transaction`, which the function type it must have does not state`` |
| a generic function | `def first(T, a: T, b: T) => T:`; bounds with `requires Orderable(T, T)` (spec [6.10 Polymorphic types](../../../../docs/chl-spec.md#610-polymorphic-types)) | — |
| `raise E()` after `case …:` on one line | a `case` line takes an expression; put a statement such as `raise` or `x := …` in the arm's indented block | ``found 'raise', expected expression, or indented block`` |
| a `match` with arms only for the cases that can occur | an arm for every constructor, or `case _:` for the rest; for a constructor the scrutinee's type rules out, the arm `case Option::none: unreachable` (spec [4.9 `match`](../../../../docs/chl-spec.md#49-match--tag-dispatch)) | `` `match` over `Option` has no arm for `Option::none` `` |
| a `yield` generator with setup and several loops | one top-level `for` that yields (spec [4.2 generator `def`](../../../../docs/chl-spec.md#42-def--generator-function)) | — |

## Loops and comprehensions

| Python habit | CHL | Diagnostic for the habit |
| --- | --- | --- |
| `total = 0` then `total = total + x` in a loop | `total := 0` then `total += x` (spec [8.1 Mutation](../../../../docs/chl-spec.md#81-mutation-is-explicit-the--operator)) | ``assignment to `total` is mutation: … `=` binds immutably`` |
| a variable that should carry across iterations, first assigned inside the loop | declare it before the loop with `:=`. A `:=` inside a loop body introduces a variable that restarts each iteration ([4.6 `for`](../../../../docs/chl-spec.md#46-for--iteration)); main refuses one in a loop that writes no variable declared outside it | `` `acc` is a mutable variable introduced inside a for-loop body, which is not supported `` |
| `for k, v in m.items()` | a tuple pattern destructures, `for (a, b) in pairs`, but `for v in m` binds a map's values (spec [4.6 `for`](../../../../docs/chl-spec.md#46-for--iteration), the "[Interim]" note). `for k in keys(m)` binds its keys, and `m[k]!` reads the value at one | `A pattern of 2 positions takes apart a 2-tuple, but the value is Int` |
| `{k: sum(...) for k, g in groupby(...)}` | `[sum([s.amount for s in g]) for g in groupby(sales, \r -> r.region)]`; the result is a map keyed by the group key (spec [7.2 `groupby`](../../../../docs/chl-spec.md#72-groupby)) | — |
| `[[x] for x in xs]` | list literal elements are constants; build with a comprehension, e.g. `[(x, 1) for x in xs]` | ``a list element must be a constant, but this one varies with `x` `` |
| `if k in m`, `x in xs` | `not m[k].is_none()`, or `sum([1 for y in xs if y == x]) > 0` (spec [Membership expressions](../../../../docs/chl-spec.md#membership-expressions-decided) is `[Decided]`) | parse error at `in` |
| `while` | a `for` over a collection (spec [13. Reserved for future work](../../../../docs/chl-spec.md#13-reserved-for-future-work)) | parse error |
| a loop or `if` that only computes locals, `for x in xs: y = x + 1` | a statement whose value nothing uses must cause something: feed, write a variable declared outside it, commit a transaction, raise, or call a function that does. Nothing uses a loop's value, nor the last statement of its body. Delete one that does neither (spec [4.8 Expression statement](../../../../docs/chl-spec.md#48-expression-statement)) | a loop: ``this statement causes nothing, so it does nothing: remove it``; an `if`: ``this statement causes nothing and its value is discarded, so it does nothing: remove it, or write `_ = …` to compute it and keep nothing`` |
| statements with side effects run top to bottom | only a dependency orders two statements: one uses the other's result, they share a variable, or the earlier one may raise. Chain the calls' results, or `raise` on failure, to sequence them ([The model](../SKILL.md#the-model); spec [8.5 Ordering and concurrency](../../../../docs/chl-spec.md#85-ordering-and-concurrency)) | — |
| `print(line)` | `import std::io::stdout`, then `stdout::writeln(line)` for a String and a newline or `stdout::write(line)` for the String verbatim. Each call is one row, and rows from separate calls are unordered, even two statements in sequence at the top level, so build a line in one String: `stdout::writeln("Hello, " + name)`, not `write("Hello, ")` then `write(name)` | `Unbound variable: 'print'` |
| a loop relying on iteration order | iterations are unordered and may run in parallel; writing a variable declared outside the loop orders them by position ([Ordered loops](../../../../docs/chl-spec.md#ordered-loops)) | — |

## State and transactions

| Python habit | CHL | Diagnostic for the habit |
| --- | --- | --- |
| `out = []` then `out.append(v)` | `out: Feed(_)` then `out << v`; `defer()` is gone (spec [Declaring a feed](../../../../docs/chl-spec.md#declaring-a-feed)) | `` `defer()` no longer introduces a feed `` |
| a global shared by two handlers | `x: Cell(V) := init`, read and written only inside `with begin():` or a function it calls | ``this requires `Transaction` outside a `with begin():` block`` |
| a list or counter passed to a helper that fills it, `emit(out, v)` | lend the place with `&`: `emit(&out, v)`, `bump(&total, n)`. An argument without `&` is a copy of the value ([Places and values](../../../../docs/chl-spec.md#places-and-values)) | `` `out` goes to a parameter that borrows it; pass `&out` `` |
| a module's global that other files assign, `ledger.balance += n` | a `Mut` or `Feed` declaration is never `pub`. Export a function that writes it, `pub def refund(n: Int): …`, and one that reads it ([9.5 Visibility](../../../../docs/chl-spec.md#95-visibility)) | `a place declaration cannot be public; export a value read or a function instead` |
| a helper that opens its own transaction, called from another | open the block at the outermost caller; a function called inside a block joins its transaction | ``this commits a transaction inside a `with begin():` block's body, directly or through a call; transactions do not nest`` |
| a `for` inside `with begin():` | a block holds no loop, so a transaction writes the keys its code names. Loop outside and open a block per iteration, or read a collection with a comprehension inside the block | ``a `with begin():` block supports mutable writes (`x := …`, `x += …`), local bindings`` |
| importing a module that keeps a counter | `run counter as c`, then call `c::bump(…)` inside a block; a module whose top level writes `Txn` state is run ([9.7 Importing asserts a shareable module](../../../../docs/chl-spec.md#97-importing-asserts-a-shareable-module)) | ``module `counter` is run, since its top level causes `WriteCell(count)`, so importing it is an error: run it instead`` |
| a name assigned inside `with` and used after | `v = with begin(): …` binds the block's last value; a plain binding inside the block ends with it | `Unbound variable: 'got'` |
| `with begin(): ()` | a block writes a `Txn` variable or feeds something | ``this `with begin():` block does nothing`` |
| a mutable field in an object | `Mut` appears only at the top of a declaration or parameter annotation | ``a `Mut(…)` type is written only as the whole type of a declaration or a parameter`` |
| `with lock as t:`, `abort()` | `with begin():`; a guard that writes nothing, or an exception escaping the block, declines (spec [8.7](../../../../docs/chl-spec.md#87-transactions-as-contextual-parameters)) | ``the `with t = begin():` transaction handle is not supported yet`` |
| `del state` across a deploy | load it into a name nothing reads; `@Discard` is `[Decided]` ([reload.md](reload.md)) | `` `@Discard` is not supported yet `` |

## Missing builtins and statements

The builtin functions are `sum`, `max`, `min`, `groupby`, `set`, `map`, `box`, `empty_map`,
`await_final`, `begin` and `summon`; any other name is unbound. `Option` and the
operator traits, `Iterable` and `Indexable`, and `keys(c)` and `values(c)` come from `std` and
need no import. `std::http::serve` is the one std module a program runs. `std::http` holds the
request and response types and the helpers that build a response, such as `http::ok_text`,
`std::string` the string functions, `std::encoding` the encodings, `std::hash` the hashes,
`std::math` the integer functions, `std::time` the clock and durations, `std::random` random
values, and `std::io` standard input and output
([9.16 The std root](../../../../docs/chl-spec.md#916-the-std-root)).

| Python habit | CHL | Diagnostic for the habit |
| --- | --- | --- |
| `len(xs)`, `count(xs)` | `sum([1 for x in xs])` | `Unbound variable: 'len'` |
| `s.split(" ")`, `s.startswith(p)`, `int(s)` | `import std::string`, then `string::starts_with(s, p)`, and `string::parse_int(s)`, an `Option(Int)`. Nothing splits a string: take each value on its own route or input ([7.6 Strings](../../../../docs/chl-spec.md#76-strings)) | ``no type this module declares or reaches has a method `split` `` / `Unbound variable: 'int'` |
| `s.find(p)`, `s * n`, `ord(c)`, `chr(n)`, `s.isdigit()` | `string::find(s, p)`, an `Option(Int)` where Python answers `-1`; `string::repeat(s, n)`; `string::code_point(c)` and `string::from_code_point(n)`, each an `Option`; `string::is_digit(s)`, which accepts ASCII digits only | ``no type this module declares or reaches has a method `find` `` / ``No Multipliable instance for `*`: operand 1 is String, …`` / `Unbound variable: 'ord'` |
| `base64.b64encode(s)`, `urllib.parse.quote(s)`, `html.escape(s)`, `json.dumps(s)` | `import std::encoding`, then `encoding::base64_encode(s)`; `encoding::url_encode(s)`, which encodes `/` too; `encoding::html_escape(s)`; and `encoding::json_quote(s)`, which leaves characters outside ASCII as they are; `encoding::base64_decode(s)` and `encoding::url_decode(s)` are each an `Option(String)` | ``no module `base64`: there is no file `<root directory>/base64.cambra` `` |
| `hashlib.sha256(s.encode()).hexdigest()`, `hmac.new(key, msg, sha256).hexdigest()`, `hash(s)` | `import std::hash`, then `hash::sha256_hex(s)`, `hash::hmac_sha256(hash::hmac_key_utf8(key), msg)` with `hash::hmac_tag_to_hex` or `hash::hmac_tag_to_base64` for its text, `hash::hmac_verify_hex(key, msg, tag)` or `hash::hmac_verify_base64(key, msg, tag)` in place of `hmac.compare_digest`, and `hash::sha256_int(s)`, which is the same in every run where Python's `hash` is not. No function answers a digest's bytes, so `base64.b64encode(hashlib.sha256(s).digest())` has no equivalent | ``no type this module declares or reaches has a method `sha256` `` / `Unbound variable: 'hash'` |
| `urlsplit(target).path`, `parse_qs(urlsplit(target).query)`, `parse_qs(body)` | `import std::http`, then `http::path(r.target())`; `http::query_param(r.target(), "q")` and `http::form_field(r.body(), "q")`, each an `Option(String)` of the first value | `Unbound variable: 'urlsplit'` / `Unbound variable: 'parse_qs'` |
| `os.environ["API_KEY"]`, a config file | configuration is not supported: there is no environment, file or configuration access. Write the value as a literal | `Unbound variable: 'env'` |
| `import time`, `import random` | `import std::time`, then `time::now()`, an `Instant`, and durations such as `time::minutes(30)` ([7.5 Time](../../../../docs/chl-spec.md#75-time-decided)); `import std::random`, then `random::next()`, a random `Int` ([Inputs from outside the program](../../../../docs/chl-spec.md#inputs-from-outside-the-program)) | ``no module `time`: there is no file `<root directory>/time.cambra` `` |
| `del m[k]` | no deletion | parse error |
| `import x` | loads `x.cambra` beside the root file; a module with state is `run`, not imported ([9. Modules](../../../../docs/chl-spec.md#9-modules)) | ``no module `x`: there is no file `<root directory>/x.cambra` `` |
| a module parameter used as a route's port, method or path | declare it `const param path: String`; `std::http::serve` takes constants only | `` `path` is a parameter without `const`, so it is not a constant `` |
| `assert`, `class` | absent (spec [13. Reserved for future work](../../../../docs/chl-spec.md#13-reserved-for-future-work)); use `type`, `raise`, `Option` or variant results | parse error |
| a capitalized entry file | a root file's name starts with a lowercase letter | ``the root file `Main.cambra` does not name a module: module name `Main` must begin with a lowercase letter`` |
