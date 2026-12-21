# Demo Programs

[`tests/programs/`](../tests/programs/) contains CHL sources and integration tests. The
[program table](#programs) records their intended coverage and status. A program's `mod.rs`
asserts its result or current rejection; the table is not a substitute for running that test.

## Running a program manually

Working programs produce output through stdout or HTTP response sinks. Some directories contain
several source versions. Select the root file explicitly.

```bash
cargo run -- tests/programs/arithmetic/program.cambra
```

To run the program and serve its compiler snapshot and live values:

```bash
cargo run -- --inspect tests/programs/arithmetic/program.cambra
```

To compile and serve the snapshot without driving program execution:

```bash
cargo run -- --inspect-only tests/programs/arithmetic/program.cambra
```

Both server modes accept `=PORT` and default to port 8080. Open the printed URL in a browser;
the command does not open a browser. `--inspect` keeps the inspector available after a finite
program finishes. `--dump-snapshot` prints snapshot JSON and exits, including diagnostics for a
failed compilation. It and `--inspect-only` are mutually exclusive and cannot be combined with
execution flags. The CLI is implemented in [`src/main.rs`](../src/main.rs); pane and transport
details belong to [the inspector reference](inspector.md#running-it).

Some sources require input or test-time substitution:

- **`http_greeter`** uses `{PORT}` as a placeholder so the integration test
  can pick a free TCP port.  Swap it for a literal (e.g. `8080`) before
  running manually:

  ```bash
  sed 's/{PORT}/8080/g' tests/programs/http_greeter/program.cambra > /tmp/greet.cambra
  cargo run -- /tmp/greet.cambra
  # then in another terminal:
  curl localhost:8080/greet
  ```

- **`streaming_echo`** and **`source_accumulator`** read stdin and write to stdout:

  ```bash
  printf 'hello\nworld\n' | cargo run -- tests/programs/streaming_echo/program.cambra
  printf 'hello\nworld\n' | cargo run -- tests/programs/source_accumulator/program.cambra
  ```

Stdout rows have no specified order.

Blocked entries can fail during parsing, lowering or a later stage. Use the program's test for
its expected outcome and [Known issues](#known-issues-surfaced-by-these-programs) for the
distinction from missing features. A source file is not necessarily a supported program.

## Live materialized views

Three services maintain a view of a map in the same transaction as each edit.
Replace `{PORT}` with a free port. The CLI listens on all IPv4 interfaces, without
authentication or TLS. Run these examples on an isolated machine or behind a firewall.
Use public sample data only. Every subscriber to the dashboard sees the same updates.
There is no replay. See
[HTTP event streams](../src/interpreter/design-http-server.md#server-sent-events).

```bash
sed 's/{PORT}/8080/g' tests/programs/live_dashboard/program.cambra > /tmp/dashboard.cambra
cargo run -- /tmp/dashboard.cambra
```

In another terminal run `curl -N http://127.0.0.1:8080/load`. Enter one form per line in the
first terminal. Each line reports the input number, positive meter count and total watts.
A new reading replaces the meter's old one. Nonpositive readings contribute nothing.

```text
meter=hall&watts=10
meter=lab&watts=7
meter=hall&watts=0
meter=lab&op=remove
```

The dashboard reports `1 1 10`, `2 2 17`, `3 1 7`, then `4 0 0`. Enter EOF to stop it.
Run either HTTP service on a free port in its place. Stop an HTTP service with Ctrl-C.
Use a second terminal for requests. Forms use URL encoding. These small demos assume
valid data. Missing text defaults to an empty string, and an invalid number defaults to zero.

```bash
sed 's/{PORT}/8080/g' tests/programs/shared_list/program.cambra > /tmp/list.cambra
cargo run -- /tmp/list.cambra
```

A task has a stable ID. A positive rank queues it in a lane. The next task has least
rank, then least ID. A nonpositive rank marks a task done and keeps its details available.
Submitting an existing ID replaces its details, including its lane and last editor.

```bash
curl -d 'id=tea&lane=home&rank=2&by=ann' http://127.0.0.1:8080/edit
curl -d 'id=milk&lane=home&rank=2&by=bo' http://127.0.0.1:8080/edit
curl 'http://127.0.0.1:8080/next?lane=home'
curl -d 'id=milk&lane=work&rank=1&by=ann' http://127.0.0.1:8080/edit
curl 'http://127.0.0.1:8080/task?id=milk'
curl -d 'id=milk&op=remove' http://127.0.0.1:8080/edit
```

The world keeps each player's current zone and power. Entering a new zone replaces the
player's old position. A zone with no players answers `empty`, even if the last occupant
contributed zero.

```bash
sed 's/{PORT}/8080/g' tests/programs/shared_world/program.cambra > /tmp/world.cambra
cargo run -- /tmp/world.cambra
```

```bash
curl -d 'player=fox&zone=lake&power=4' http://127.0.0.1:8080/move
curl -d 'player=owl&zone=lake&power=3' http://127.0.0.1:8080/move
curl 'http://127.0.0.1:8080/zone?name=lake'
curl -d 'player=fox&zone=hill&power=4' http://127.0.0.1:8080/move
curl 'http://127.0.0.1:8080/player?id=fox'
curl -d 'player=owl&op=leave' http://127.0.0.1:8080/move
```

The live tests run the same programs in process to bind only loopback. They send one edit,
wait for the response, and compare each observation with a fresh computation from the
current rows, including both ends of a move. The dashboard test advances the input
frontier one line at a time and reads each event without closing the source.

The [indexed storefront](../tests/programs/indexed_storefront/) reads one form per line from
stdin. It keeps customers by ID, products by SKU and order lines by line ID. Its materialized view
joins each live line to the current customer and product. Repricing a product or moving a customer
therefore affects existing sales without sending those orders again. Send a replacement with
the same line ID and `status=cancelled` to cancel it. Use distinct IDs for different lines of a
multi-item order. The line records whether it is active when the edit arrives. A single product
lookup supplies both the current category and the price used to compute revenue.

Each receipt gives the input step, then the largest category total and the number of distinct
active customers in Europe and the US, in that order. A region with no sales prints `- -`.
A present category can have zero revenue. The report groups the current joined lines when read.

```bash
cargo run -- tests/programs/indexed_storefront/program.cambra <<'EDITS'
kind=customer&id=ann&region=eu
kind=product&id=book&category=books&price=5
kind=order&id=first&customer=ann&sku=book&qty=2
kind=product&id=book&category=books&price=3
kind=customer&id=ann&region=us
kind=order&id=first&customer=ann&sku=book&qty=2&status=cancelled
EDITS
```

Step 3 reports `3 10 1 - -`. Step 4 reprices the same sale to 6. Step 5 moves it to the US,
and step 6 removes the last customer and sale.

## Timing a compile

[`tests/programs/compile_timing.rs`](../tests/programs/compile_timing.rs) provides three ignored
measurement tests. They enumerate the gallery's `.cambra` files and report the fastest of
`CAMBRA_PERF_REPS` repetitions (default 3 when unset). A supplied value must be a positive integer;
zero, malformed and non-Unicode values fail before measurement starts.
`CAMBRA_TIMING_ONLY` selects labels containing its value; an unmatched filter fails the driver.

| Driver | Timed operation |
| --- | --- |
| `gallery_compile_timing` | `compile_program`, including pane capture, operator conversion and output subscription; not scheduler-driven evaluation. |
| `gallery_infer_timing` | `compile_to` through `Phase::Infer`, including preceding frontend stages. |
| `gallery_post_infer_timing` | Duration through `Phase::Planning` minus duration through `Phase::Infer`, using two `compile_to` calls in each repetition. |

The last driver clamps negative measured differences to zero. Subtracting the separately reported
compile and infer rows does not measure the same interval: `compile_program` also captures panes
and converts operators. Lowering can bind source/sink resources in either entry point; a source
containing `{PORT}` receives a freshly reserved port for each compile.

Run a selected driver in release mode to avoid measuring debug-only checks:

```bash
cargo test --release -p cambra --lib -- --ignored --nocapture gallery_compile_timing
```

To select one program and change the repetition count:

```bash
CAMBRA_TIMING_ONLY=storefront CAMBRA_PERF_REPS=9 \
  cargo test --release -p cambra --lib -- --ignored --nocapture gallery_compile_timing
```

Successful rows are sorted slowest first. A returned compiler error or caught panic stops that
program's repetitions and produces a rejection row after successful rows. Rejection is a reported
measurement outcome, not a failed correctness assertion. A bare `--ignored` selects all three
drivers, which serialize access to the process-wide panic hook and output.

To compare provenance recording costs, alternate configurations on the same machine:

```bash
for i in 1 2 3; do
  CAMBRA_PROVENANCE=1 cargo test --release -p cambra --lib -- --ignored --nocapture gallery_compile_timing
  CAMBRA_PROVENANCE=0 cargo test --release -p cambra --lib -- --ignored --nocapture gallery_compile_timing
done
```

This changes provenance recording, not every snapshot or operator-graph cost.

## Adding to this table

Add a source and `mod.rs` under `tests/programs/<name>/`, register its module in
[tests/programs/mod.rs](../tests/programs/mod.rs), and add a row to [Programs](#programs).
Registration makes its tests part of the library's test build, under `programs::`. They run the
`cambra` executable, which `--test cli` builds: `cargo it programs::` runs them, the alias
`.cargo/config.toml` defines for `cargo test -p cambra --lib --test cli programs::`.

[common/mod.rs](../tests/programs/common/mod.rs) provides `expect_stdout`,
`expect_stdin_program`, `expect_compile_error` and `Server`. Most correctness tests run the
executable entry point in subprocesses: finite programs compare complete stdout lines without
assuming order; HTTP programs serve real requests; rejected programs assert CLI diagnostics.
The reload demonstration posts the replacement to the control port.
Assert the current result or failure. Update that assertion and the status row when behavior
changes.

## The inspector reads this gallery

The inspector uses the same sources rather than a separate example corpus. The frontend's tests
read a fresh `--dump-snapshot` payload of every gallery program, which `write_gallery_snapshots` in
[tests/it/inspector_wire.rs](../tests/it/inspector_wire.rs) writes before they run. A frontend test
names the program it reads, so renaming a program renames it in those tests too.

For each gallery program with an operator graph, the layout tests place it once. They check
edge endpoints, curves, input order, box sizes and labels on the same drawing.

`every_gallery_program_produces_a_valid_payload` in the same file enumerates gallery sources and
checks their snapshot structure, including failed compilations. Runtime results and rejections
remain the program tests' responsibility.

## North-star programs and corpus policy

The gallery's north-star is [`storefront`](../tests/programs/storefront/) —
one operational application spanning transactions, streaming, analytics,
and serving, in two versions (`v0.cambra`, `v1.cambra`) whose diff is a
version upgrade.  Corpus policy: the storefront is **not** staged into
progressive versions-as-tests.  Each capability it needs is isolated by a
small feature-focused satellite program that pins that gap alone
(`discount_contract`, `nonneg_inventory`, `ledger_balance`, alongside the
earlier north-stars `txn_kv`, `reachability`, and `fanout`).  The
satellites keep failures legible — one gap, one red test — while the
storefront keeps the composition honest: features that pass in isolation
must also pass composed, and its single test goes red at each layer of
unblocking to prompt the next pin.  Its
[`mod.rs`](../tests/programs/storefront/mod.rs) documents the orchestration
plan and the full dependency map.

## Programs

| Program | Use case | Exercises | Status | Notes / Blocker |
| --- | --- | --- | --- | --- |
| [indexed_storefront](../tests/programs/indexed_storefront/) | Regional sales | Indexed joins, grouped revenue and distinct buyers | Working | Reprices existing orders and moves buyers between regions. |
| [live_dashboard](../tests/programs/live_dashboard/) | Current meter load | Filtered sums, stdin and SSE | Working | Reads a new count and load before EOF. |
| [shared_list](../tests/programs/shared_list/) | A shared task queue | Grouped minima and keyed reads | Working | Equal ranks break ties by task ID. |
| [shared_world](../tests/programs/shared_world/) | Zone power | Grouped sums over player positions | Working | A move updates the old and new zones. |
| [udf_closure](../tests/programs/udf_closure/) | Call a UDF that closes over an outer binding | `def`, call site, free variable | ✅ working | Prints `13`. One of the inspector's two full-wire fixture canaries (fixture `arithmetic`): `Lit` nodes carry `: Int` and `BinOp` nodes show operator dispatch. |
| [list_min](../tests/programs/list_min/) | Write a list's elements | list literal, stdout | ✅ working | Prints 1, 2, 3 and 4, one per line. The inspector's list-literal full-wire canary. |
| [list_comp](../tests/programs/list_comp/) | Map a list through a comprehension | list comprehension | ✅ working | Prints 2 and 3, one per line. The inspector fixture that carries the comprehension phase's nodes: the comprehension is the loop's source, so no monomorphization clone re-tags them. |
| [polymorphic](../tests/programs/polymorphic/) | Use one lambda at two types | let-polymorphism, monomorphization, inlining, tuple result | ✅ working | Prints `(1, 1)`. `dup` specializes into two clones and `inline` duplicates each body at its call site, so the pre-inference hole in `(x, x)` resolves downstream to a *set* of tuple types — the fan-out that makes the inspector's `paneLinks` carry non-identity edges in two windows. |
| [defer_lift](../tests/programs/defer_lift/) | A UDF that declares, feeds, and returns a feed, fed again from a loop | a feed declared in and returned from a `def`, defer-scope merge, channel union | ✅ working | Prints `10`. Inlining produces the shape `try_lift_defer` rewrites, and the lifted feed head must keep its `NodeId` so its source span survives into the post-channelize span index. The loop's feed is a second site, so the two also fan in to one channel during channelization. |
| [defer_generators](../tests/programs/defer_generators/) | Two `yield` generators feeding one declared feed | `def` + `yield`, `Feed(_)` declaration, `<<` feed | ✅ working | Prints `20`. The two feed sites deliver different shapes into one channel: an aggregate over the first generator, and one position per iteration of a loop over the second. |
| [txn_multi_read](../tests/programs/txn_multi_read/) | Read a transactional store twice per transaction | `Cell(Int)`, `with begin()`, guarded write, `await_final` | ✅ working | Prints `40`. The observation is `await_final(pool)` because that is the only terminal read of a mutable variable: `pool` read in a block that does not write it [reads at that block's place in the commit order](chl-spec.md#83-reads), which the seed satisfies as well as the folded value. |
| [type_error](../tests/programs/type_error/) | A deliberate type error | `and` on `Int` operands | 🚫 rejected, by design | The inspector's degraded-payload canary: source and diagnostics with empty panes and `meta.payloadKind: "failed"` (fixture `failed`). |
| [refinement](../tests/programs/refinement/) | Pass an argument that violates a refined parameter | two written refinement levels over one base, call-site discharge | 🚫 rejected, by design | The source is `nested_refinement.cambra`. The two levels form one refinement set, so the diagnostic names both refinements at one base: `expected {{Int where _ != 0} where _ != 1}`. |
| [arithmetic](../tests/programs/arithmetic/) | Chain two bindings | `let`, binops | ✅ working | Smoke-test for sequencing and reference resolution. |
| [prefix_lines](../tests/programs/prefix_lines/) | Transform a list of strings | list comprehension, string concat | ✅ working | The canonical streaming-pipeline shape; precursor to a real stdin/echo program. |
| [filter_and_aggregate](../tests/programs/filter_and_aggregate/) | "SELECT SUM(score) FROM users WHERE age >= 18" | record literal, field access, comp filter on let-bound source, `sum` | ✅ working | Prints `253`. Exercises a comp filter on a let-bound source — the filter must survive lowering through planning (it rides a `Cast` node on the refined domain). |
| [generator_pipeline](../tests/programs/generator_pipeline/) | Compose two generators (filter then square), then `max` | `def` + `yield`, generator composition, aggregate | ✅ working | Demonstrates UDF call sites being inlined and fused through to operator conversion. |
| [groupby_rollup](../tests/programs/groupby_rollup/) | Group sales records by region and total per region | `groupby` over records, `lambda`, inner projection, `sum` | ✅ working | Simple aggregation example |
| [groupby_filtered_rollup](../tests/programs/groupby_filtered_rollup/) | "SELECT region, SUM(amount) … WHERE qty > 2 GROUP BY region" | `groupby` with a filter *inside* the per-group comprehension | ✅ working | Prints `east: 150`, `north: 0`, `south: 75` and `west: 200`. The filter refines the inner collection's domain, so the survivors differ per group; it compiles to a `Filter` whose predicate holds the partition's two levels, so its mask is over each group's own keys. |
| [inner_join](../tests/programs/inner_join/) | INNER JOIN of users × orders on user-id | hash-join (`if x.id == y.fk`), record fields, multi-source comp | ✅ working | The lowering planner sees the equality filter and lowers to a keyed lookup. |
| [join_then_groupby](../tests/programs/join_then_groupby/) | A hash join and a group-by in one program | two-source comprehension with an equality guard, `groupby`, `sum` | ✅ working | Prints `439`: `425` from the join and `14` from the group-by. The two are summed rather than chained. The program that puts both planning recognizers (`planning/join.rs`, `planning/groupby.rs`) on one tree for the inspector. |
| [http_greeter](../tests/programs/http_greeter/) | Three HTTP endpoints sharing a `prefix` let | `std::http::serve`, nominal responses, complete response definitions, multi-route on one port | ✅ working | The executable answers three successive HTTP requests. Source uses `{PORT}` placeholder. |
| [http_accumulator](../tests/programs/http_accumulator/) | A guestbook: each `POST /sign` adds an entry and replies with every entry so far | a run of `std::http`, `:=` induction accumulator across requests, per-request `<<` reply | ✅ working | The accumulator is an induction variable, not `Txn`: one route owns it. Source uses `{PORT}` placeholder. |
| [http_counter](../tests/programs/http_counter/) | `POST /set` overwrites a value that `GET /get` reads | `Cell(String)` shared across two routes, a read-only transaction feeding a reply | ✅ working | The GET's read is an as-of read latched to the GET request loop, so it answers the latest committed value (`bob` after `alice`, `bob`). A second test replies with a value computed from the read. Source uses `{PORT}` placeholder. |
| [streaming_echo](../tests/programs/streaming_echo/) | Prefix each stdin line with "> " | `stdin::lines()` source, list comprehension | ✅ working | Tested via subprocess so the real OS stdin file descriptor is exercised; compares complete lines on stdout. |
| [source_shared](../tests/programs/source_shared/) | Read `stdin::lines()` twice | two comprehensions over one source, stdout writes | ✅ working | Conversion builds one reader per read, each over an input-free `IterateExtent` whose tiling names `Source(stdin)`; the `source_shared` case in `web/src/wireValidate.test.ts` pins the wire side. Tested via subprocess, like `streaming_echo`. |
| [source_accumulator](../tests/programs/source_accumulator/) | Collect every stdin line into a loop-carried mutable variable | `stdin::lines()` source, `:=` mutation operator, `for` loop | ✅ working | Prints `hello;world;` for two piped lines. The gallery's one program joining a store to a data source: the loop's induction extent is the source's domain, so the accumulator read compiles to a `StoreDenseRead` whose trigger iterates that source: a second `IterateExtent` over its domain, which `tests/it/inspector_wire.rs` asserts. |
| [source_two_runs](../tests/programs/source_two_runs/) | Tag every stdin line from two runs of one module | `run` of a module twice, `stdin::lines()` source | ✅ working | Two sources (`program.cambra`, `lines.cambra` — the module both runs read). Both runs receive every line: the context holds stdin as one source and each run's read subscribes to it. |
| [for_accumulator](../tests/programs/for_accumulator/) | Sum 1..5 into a loop-carried mutable variable | `:=` mutation operator, `for` loop | ✅ working | Prints `15`. The natural imperative shape for "fold". Also the inspector's `Letrec` program: the induction phase's substituted reads and `step_view` scaffolding clones carry freshened, unique `NodeId`s, which `tests/it/inspector_wire.rs` asserts as a dense channelize window. |
| [while_counter](../tests/programs/while_counter/) | Count up with a while loop | `while`, mutability | 🚧 blocked | Parse-blocked: `while` is not a statement keyword. Behind it, while-loop lowering. |
| [reachability](../tests/programs/reachability/) | Transitive closure (recursive query) | self-referential binding, `Set(T)` dedup-by-type, `++`, hash-join in a cycle | 🚧 blocked | North-star recursive query. Parse-blocked on the `rec` binding: `rec` is not a keyword, so `rec reach_comp` reads as two identifiers. Behind it, `Set(T)` and the fixpoint semantics. |
| [fanout](../tests/programs/fanout/) | Forbidden function returning a Feed | `Feed(_)` type, `<<` feed, annotation-only forward decl, element polymorphism | 🚧 blocked | The returned head is collection data and cannot be written. A module can expose input functions; `a_module_feed_fans_out` covers that form. |
| [txn_kv](../tests/programs/txn_kv/) | Transactional KV store over HTTP + a stream-aggregate `/stats` endpoint | `requires Transaction`, `with begin()`, a deny guard, `Cell(...)`, atomic read-modify-write, `Option` lookup, `match`, `\` lambdas/`restrict`/`count`, structured requests | 🚧 blocked | HTTP runs load; indexed response assignment remains unsupported. Subsumes the former standalone `kv_store` (concurrent handlers share state → must be transactional) and `hit_counter` (the request-stream aggregate). |
| [discount_contract](../tests/programs/discount_contract/) | Function contract via boundary asserts | `assert` preconditions + postcondition, lift to CCL refinements, call-site discharge | 🚧 blocked | The CHL contract surface (see [the function-contracts Direction note](chl-spec.md#6-types-informal-sketch)). Parse-blocked on `assert`; behind it, the lift itself. Expected `75` once working. |
| [nonneg_inventory](../tests/programs/nonneg_inventory/) | Stock reservation against a refined store | `Cell(Map(String, {Int where _ >= 0}))` value refinement, entry list `[k: v]`, guarded decrement discharging it, `match`/`Option` | 🚧 blocked | The storefront's oversell invariant in isolation — deleting the guard must be a type error. Parse-blocked on `assert`; behind it, `Map(…)` as an annotation and the map lookup. |
| [ledger_balance](../tests/programs/ledger_balance/) | Deposit ledger + time-pinned `/balance` view | feed written inside transactions, transaction time on feed elements, `restrict(\e -> e.time < t::now())`, `sum` | 🚧 blocked | Lifts `txn_kv`'s `/stats` idiom from request streams to feeds — `e.time` comes from the feed's transaction-time domain, not the feeder. HTTP runs load; indexed response assignment remains unsupported. |
| [hot_reload](../tests/programs/hot_reload/) | Replace a running guestbook with an edited version of itself | `run std::http::serve`, nominal response values, `:=` mutation across a reload, the control port's `/reload` | ✅ working | Two sources (`program.cambra`, `reloaded.cambra` — the diff edits the accumulating loop). The store is rebuilt and resumes from the value it held, so the entries already signed stand and the new rule governs from here. The feature's own suite is [tests/it/hot_reload.rs](../tests/it/hot_reload.rs). |
| [storefront](../tests/programs/storefront/) | **North-star app**: transactional orders + inventory + contract-checked pricing + time-indexed revenue views, in V0 and V1 | everything the four rows above pin, plus type aliases (`Dollars`/`Qty`/`ItemPricing`/`SKU`), record refinements, a value-dependent key type, `FullMap` total lookups, `static assert`, HTTP-lib validation derived from handler types, `groupby` rollup iterated as `key, g` entry pairs, map comprehension `[k: v for …]`, status-code response constructors (`http.ok`/`http.not_found`/`http.conflict`, via `import std::http`), map-valued `/stats` response, version upgrade | 🚧 blocked | Two sources (`v0.cambra`, `v1.cambra` — the diff is the budgeted-flash-sale upgrade) under one orchestrating test; its `mod.rs` documents the full dependency list. See [the corpus policy above](#north-star-programs-and-corpus-policy). Parse-blocked on the membership `in` of `SKU`'s predicate. |

## Known issues surfaced by these programs

Each entry below corresponds to a program in the table that's deliberately
written in its natural shape, which exposes a bug.  The test for the program
pins the current broken behavior; once the bug is fixed, the test goes red
and prompts the author to assert the correct output.

No program is in that state right now: every `🚧 blocked` row in the table is
waiting on a feature named in its own Notes cell, not on a bug pinned here.

## Future-batch wishlist

Programs we want eventually but haven't written yet — these are good seeds for
when you go to add more.

- **Two-input join over HTTP** — mutable variable two HTTP routes, join
  their inputs by a shared key, return the combined response.  Needs:
  multi-way join planning (in progress) and a way to express the join over
  deferred collections.
- **Pipeline of HTTP fetches** — fan out to N URLs, join on result.  Needs:
  HTTP *client* source (not just server).
- **Real-time leaderboard** — sliding-window aggregate over an HTTP-fed stream.
  Needs: time-windowed aggregates and incremental sum.
- **Deep nested-loop perf demo** — triple-nested for-comprehension over
  large literal lists (replacement for the deleted `examples/slow.cambra`).
  Measures how cross-product compilation scales; ideally paired with a
  benchmark harness.
- **Version upgrade** — `storefront` carries `v0.cambra`/`v1.cambra` as two
  files whose diff is the upgrade, exercising version dispatch over persistent
  transactional state at the `t_new` branch point, and `hot_reload` carries the
  pair a running program is swapped between.  Replacing one version with another
  is implemented
  ([program-evolution.md](../src/ccl/design/program-evolution.md#the-reload-lifecycle));
  what is still open is running two at once, which is what the `Versioned` node
  shape and its dispatch semantics are for, and long-term a v2 of *every*
  program (a diffing dimension across the corpus); branch/merge is out of scope
  for now.
