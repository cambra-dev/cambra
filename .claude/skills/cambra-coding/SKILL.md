---
name: cambra-coding
description: Write, edit, or review CHL programs, the Cambra language (`.cambra` files), so they compile and run on Cambra main. Use when writing or changing any `.cambra` source or CHL code, even when the request only says "write a Cambra program".
paths:
  - "**/*.cambra"
---

# Writing CHL

CHL looks like Python and is not Python. A program is a dataflow graph: the compiler turns every
statement into operators over collections, and a live source such as `stdin::lines()` or an HTTP
route keeps the graph running. Most broken CHL is a Python habit, a construct the spec marks as not
implemented, or syntax copied from a program that does not compile.

## The model

- **Collections are unordered bags.** A list literal, a comprehension, a generator's yields and a
  feed are all bags. A `for` loop's iterations run in any order, in parallel included, unless the
  loop writes a variable declared outside it; then they run one at a time in the source's position
  order ([Ordered loops](../../../docs/chl-spec.md#ordered-loops)).
- **Statements are not sequenced by where they are written.** Execution is concurrent by default:
  two statements run in either order, or at once, unless a dependency connects them, and a side
  effect is not a dependency. The three calls in this loop body are unordered, though each causes
  `AffectWorld`, because no call can fail and none uses another's result:

  ```python
  for order in orders:
      financial_client::authorize(order)
      fulfill(order)
      financial_client::charge(order)
  ```

  Three things order one statement before another:
  - **A value.** The later statement consumes what the earlier one returned:
    `auth = authorize(order)`, then `fulfill(auth)`. Matching on a returned `Option` or `Result`
    consumes it too.
  - **A variable.** One statement writes a variable the other reads or writes.
  - **An exception.** The earlier statement may raise (`causes Raise(T)`), so what is written after
    it runs only where it did not raise.

  Appends to a feed commute, so `<<` orders nothing
  ([8.5 Ordering and concurrency](../../../docs/chl-spec.md#85-ordering-and-concurrency)).
- **`=` binds once; `:=` declares and writes a mutable variable.** Declare it before the loop that
  writes it. After the loop, a bare reference is its final value
  ([8.1](../../../docs/chl-spec.md#81-mutation-is-explicit-the--operator)).
- **State shared between loops is `x: Cell(V) := init`.** It is read and written only inside
  `with begin():`, or in a function such a block calls. The transactions of a loop commit in an
  order the runtime picks, and each transaction reads one snapshot plus its own writes.
  Outside a transaction, `history(x)` gives a map of commit positions to the values held after
  each commit that writes `x`. The seed contributes no entry. Both reads take a root cell or a `Ref`.
  If the history is empty, `await_final(x)` gives the seed.
  `await_final(x)` is the only read of a final value ([8. Mutability, transactions, and
  feeds](../../../docs/chl-spec.md#8-mutability-transactions-and-feeds)).
- **`@Materialize` keeps a view's value up to date in each transaction that writes its cells.** A
  view is a top-level `def v() => T requires Transaction:` with no parameters. Its value is an
  expression over sums of comprehensions of `values(c)` or `keys(c)` of a `Map` cell, or a map of
  groups, `box([sum([o.qty for o in g]) for g in groupby(values(c), \o -> o.sku)])`, aggregated
  with `sum`, `max` or `min`, or a set, `box(set([o.sku for o in values(c)]))`. A
  group key, guard, aggregate input or map element may use a helper such as `price_of(o.sku)`
  that matches on another cell's `prices[sku]`, including the missing case. Use total keys
  computed from each source entry.
  Count distinct values with `sum([1 for s in set([o.sku for o in values(c)])])`,
  also within a group. Sum matching pairs from two map cells with
  `sum([sum([o.qty * p.price for p in values(d) if p.cat == o.sku]) for o in values(c)])`.
  A record or tuple may combine these results. Entry writes, removals and whole-cell writes
  maintain the view. Groups may aggregate the results of other groups. A change to one
  price visits all orders indexed by that price key. A grouped maximum with two conditional
  product writes has taken over 9 GiB to compile and run. A whole-cell maximum and a write
  to part of an entry are refused. For a root without parameters, `cambra check` checks the
  view definition
  ([8.11 Views](../../../docs/chl-spec.md#811-views)).
- **`@Materialize(delay=0)` installs changes in separate transactions.** Use one directly
  read `Map` cell and a constant nonnegative delay in nanoseconds or `time::minutes(5)`.
  Write `realm=Analytics` to choose a target other than the default realm. The definition
  requires a transaction in the source realm. Read `(v(), source_version(v))` together
  inside `with begin(Analytics):` in the target. Position zero means the source seed.
  A delay is a scheduling target. Do not read the source and its deferred view in the
  same transaction, which would create a history cycle.
- **`ref(x)` is a value that names the root cell `x`.** It can be stored, passed and compared.
  Inside a transaction in the cell's realm, `*r` is the whole cell `r` names and `r->field` is a
  field: each is read, written (`*r := v`, `r->field += n`) or borrowed (`&*r`) like a variable.
  A function that opens its own `with begin():` takes the caller's cell as a `Ref(V)` parameter
  ([References to root cells](../../../docs/chl-spec.md#references-to-root-cells)).
- **A cell's realm is the commit order its transactions share.** After `import std::txn`, a realm
  is a marker type, declared as the unit type with an instance of `Realm`: `type R = {}` and
  `instance txn::Realm(R)`. `Cell(V, R)` places a cell in it, and `with begin(R):` opens a block
  that supplies `Transaction(R)`. A block touches only cells of its own realm. `Cell(V)`,
  `begin()` and `Transaction` name the default realm
  ([Named realms](../../../docs/chl-spec.md#named-realms)).
- **Output is a feed.** `out: Feed(_)` then `out << v`. A bare `out` is the feed's final collection,
  so `saved = out` copies it and `saved << v` is refused. A `<<` inside a block is sent only if its
  transaction commits ([3.7 Feed operator](../../../docs/chl-spec.md#37-feed-operator-)).
- **`std::io::stdin` reads standard input.** After `import std::io::stdin`,
  `stdin::lines()` returns the data function `stdin::StdinPositions |=> String`, one string per
  input line. The call requires `ObserveWorld`.
- **`std::io::stdout` writes to standard output.** After `import std::io::stdout`,
  `stdout::write(text)` writes a String verbatim, and `stdout::writeln(line)` writes it with a
  newline appended. Both calls cause `AffectWorld`. Each call is one row, and rows from separate
  calls are unordered, even two statements in sequence at the top level: `stdout::writeln("first")`
  then `stdout::writeln("second")` may print `second` first. Build a line in one String,
  `stdout::writeln("Hello, " + name)`, never from several `write` calls
  ([10. Sinks](../../../docs/chl-spec.md#10-sinks)).
- **A function writes a caller's variable or feed only through a borrow.** The call passes `&x`:
  `bump(&total, n)`, `emit(&out, v)`. An argument without `&` is a copy of the value
  ([Places and values](../../../docs/chl-spec.md#places-and-values)).
- **A request/response route is one run of `std::http::serve`.**
  `run std::http::serve(port="8080", method="POST", path="/echo") as route` takes string constants.
  With `import std::http`, `route::respond([http::ok_text(r.body()) for r in route::requests])`
  returns each request's body as a text response ([7.3 Sources](../../../docs/chl-spec.md#73-sources)).
  `http::path(r.target())` is the path before the `?`. `http::query_param(r.target(), name)` and
  `http::form_field(r.body(), name)` are each an `Option(String)` of the first value of `name`.
- **[Interim] Broadcast a String to every connected client.**
  `import std::http::events(port="8080", path="/events") as live` opens a GET route.
  Use a separate port from `std::http::serve`. No cross-origin access headers are added.
  Call `live::send(text)` once per message. Keep an input open while serving.
  The route is public on all IPv4 interfaces. Slow clients can disconnect.
  Reconnects get no replay.
- **String functions are in `std::string`.** After `import std::string`: `string::len(s)` counts
  characters, `string::from_int(n)` writes an `Int`, `string::parse_int(s)` is an `Option(Int)`,
  `string::slice(s, start, end)` takes characters by position as Python's `s[start:end]` does, and
  `string::find(s, part)` and `string::rfind(s, part)` are each an `Option(Int)` where Python's
  `find` and `rfind` answer `-1`. `contains`, `count`, `starts_with`, `ends_with`, `strip_prefix`,
  `strip_suffix`, `replace`, `repeat`, `pad_start`, `pad_end`, `to_lower`, `to_upper`, `casefold`,
  `trim`, `trim_start`, `trim_end`, `is_digit`, `is_alpha`, `is_alnum`, `is_space`, `is_upper`,
  `is_lower`, `code_point` and `from_code_point` are the rest. There is no `s[i]`, splitting,
  joining or formatting ([7.6 Strings](../../../docs/chl-spec.md#76-strings)).
- **Encodings are in `std::encoding`.** After `import std::encoding`: `encoding::base64_encode(s)`,
  `encoding::url_encode(s)` for one URL component, `encoding::html_escape(s)`, and
  `encoding::json_quote(s)`, which is how a `String` enters a JSON body built with `+`. An `Int`
  enters it unquoted, as `string::from_int(n)`.
  `encoding::base64_decode(s)` and `encoding::url_decode(s)` are each an `Option(String)`
  ([7.7 Encoding](../../../docs/chl-spec.md#77-encoding)).
- **Hashes are in `std::hash`.** After `import std::hash`: `hash::sha256_hex(s)`,
  and `hash::sha256_int(s)`, the digest as an `Int` from `0` through 2^256 - 1, the same in
  every run. No function answers a digest's bytes, so a program cannot compute a base64-encoded
  digest. An HMAC is typed: `hash::hmac_sha256(hash::hmac_key_utf8(secret), message)` answers an
  `HmacSha256`, which has no `==`. Check a received tag with
  `hash::hmac_verify_hex(key, message, tag)` or `hash::hmac_verify_base64(key, message, tag)`, and
  write one with `hash::hmac_tag_to_hex` or `hash::hmac_tag_to_base64`
  ([7.8 Hashing](../../../docs/chl-spec.md#78-hashing)).
- **Integer functions are in `std::math`.** After `import std::math`: `math::abs(n)`,
  `math::sign(n)`, `math::max_of(a, b)`, `math::min_of(a, b)`, `math::clamp(n, low, high)`, and
  `math::mod(a, b)`, Python's `a % b`, whose `b` must be known to be nonzero
  ([7.9 Math](../../../docs/chl-spec.md#79-math)).
- **A program produces output through sinks.** Write text with `stdout::writeln` or connect a
  response feed to an HTTP route. Running a program that outputs nothing is an error, and
  `cambra check` accepts it. Every top-level expression statement must cause an effect,
  including the final one. An `if` or `match` written as a statement is an expression statement
  ([9.17 No trailing expressions](../../../docs/chl-spec.md#917-no-trailing-expressions)).
- **A function's type states its capabilities.** `requires` lists what a call takes from where it
  is made, such as `Transaction` or `ReadCell(x)`. `causes` lists what it does besides returning,
  such as `WriteCell(x)`, `Append(out)`, `Raise(T)` or `RunTransaction`. Inference derives both from
  the body and passes them on to every caller, so a contract is written only to bound it. Touching a
  `Txn` variable requires `Transaction`, which only a `with begin():` body supplies; a block causes
  `RunTransaction`, so blocks do not nest. A function-typed parameter annotated without clauses,
  `f: Int => Int`, admits only a function that requires and causes nothing
  ([6.9 Capabilities](../../../docs/chl-spec.md#69-capabilities)).
- **A file is a module.** `import` brings in a shareable module's `pub` members; `run` starts a
  module that holds state or serves routes, once per `run` statement. A module whose top level
  writes `Txn` state is run, never imported. A `Mut` or `Feed` declaration is never `pub`: a module
  exports functions over its state ([9. Modules](../../../docs/chl-spec.md#9-modules)).

## Read an example before writing

Each example is a runnable program whose comments carry the rules. The tests exercise its sinks.
Read the example closest to the task first.

| Example | Shows |
| --- | --- |
| [sales_report.cambra](examples/sales_report.cambra) | records, tags, `map` and `Option` lookup, a nominal type with a method, a refinement, a join, `groupby`, a generator |
| [inventory_service.cambra](examples/inventory_service.cambra) | HTTP routes sharing `Txn` state, a function writing in its caller's transaction and the contract inferred for it, `raise`/`try`, a block's value as the reply |
| [command_stream.cambra](examples/command_stream.cambra) | `stdin::lines()`, a streaming filter, an ordered accumulator loop, when an aggregate over a live source answers |
| [modules/shop.cambra](examples/modules/shop.cambra) | `import`, `run … as`, `param`, private state behind `pub` functions and the contract of one, `await_final` |

[references/python-habits.md](references/python-habits.md) maps each Python habit to its CHL form
and the diagnostic main prints for it; look a diagnostic up there. Hot reload, `@LoadFrom` and the
reload refusals are in [references/reload.md](references/reload.md).

## Run and test every program

`cambra` is the binary `cargo build --release` puts at `target/release/cambra`. Running a program
compiles it first, and every compile error prints before anything runs. Run under `timeout`,
because a run that never finishes prints nothing useful. macOS ships no `timeout`; there it is
`gtimeout`, from coreutils.

- **Finite program:** `cambra prog.cambra`. To print a string, call `stdout::writeln(text)` after
  `import std::io::stdout`. A loop can write a string for each row of a collection or Feed.
- **`stdin::lines()` program:** `printf 'a\nb\n' | cambra prog.cambra`.
- **HTTP program:** start it in the background, `curl` each route, then stop it.

Test a program as in any language. Choose inputs that exercise each path: a literal list, a stdin
file, a sequence of HTTP requests. Work out each expected output by hand before running, keep the
inputs and outputs with the program, and rerun them after every change. Compare the sink output with the expected output. Stdout does not specify row order.

A module that another file runs or imports has no run of its own. `cambra check lib.cambra` checks
it alone and prints its interface: each `pub` member's contract, capabilities included
([9.14 Checking a module on its own](../../../docs/chl-spec.md#914-checking-a-module-on-its-own)).
Test it by running a root that uses it.

## A panic, a hang, or a wrong answer is a compiler bug

A diagnostic is the compiler rejecting the program; fix the program. A Rust panic, a stack overflow,
a run that never finishes, a wrong answer, or `internal compiler error in …` is a defect in the
compiler. Rewriting the program until the symptom disappears hides the defect. For each one:

1. Minimize the program to the smallest one that still fails, and keep it.
2. Find the nearest working neighbour, such as the same shape without the `try`, or over a literal
   list instead of `stdin::lines()`. The difference between the two is the report.
3. Report the repro and its neighbour to the user. A program may use the neighbour's shape as a
   workaround only with a comment naming the bug, and the report lists every workaround.

## Which source says what compiles

Trust these in order; a lower source that disagrees with a higher one is stale.

1. **The compiler**, through a run.
2. **The tests.** `tests/it/compilation_pipeline/` holds the CHL cases, one file per feature. Grep
   there for a construct before writing it.
3. **The unmarked text of [chl-spec.md](../../../docs/chl-spec.md).** Its
   [status markers](../../../docs/chl-spec.md#how-to-read-this-document-status-markers) mean:
   unmarked is implemented; `[Planned]`, `[Decided]`, `[Tentative]` and `[Open]` are not. A marker
   can lag the implementation in either direction.
4. **[design.md](../../../docs/design.md), the README, and the gallery programs under
   `tests/programs/` whose `mod.rs` expects a compile error** are orientation only. Never copy syntax
   from them.
