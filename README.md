# Cambra

Cambra is a language and runtime for distributed applications. A Cambra program is the whole
backend (transaction processing, streaming, analytics, serving) written as **one program**. The
compiler checks and optimizes that program as a whole, and the runtime executes it as one system.

Applications grow brittle as they sprawl across a database, queues, caches, a stream processor and
the services between them. The components interact through a model lower than the one they are
written in, so tooling loses its leverage at exactly the boundaries where the hard bugs live. Coding
agents make that sprawl cheap to produce, but no easier to get right. The argument is made at length
in [Composition Shouldn't be this Hard](https://cambra.dev/blog/announcement/).

Cambra removes those boundaries, and the design aims at three results:

- **One program instead of a stack.** One language, one type system, one execution model and
  whole-program tooling. A feature that would touch several services is one change to one program.
- **Changes that are checked before they run.** The type system is built on refinement types:
  types carry predicates (`{Int where _ >= 0}`), and because the whole application lives in one
  model, those predicates compose across what would otherwise be component boundaries. This is
  end-to-end, low-overhead checking of application invariants, not full formal verification of
  the program. A running program can also be replaced in place: the control port's `/reload`
  keeps every unchanged computation running and carries state across the change (see
  [Control port](#control-port)). **Program branching**, which forks the running application,
  logic and state together, to exercise a candidate version before it ships, is the direction
  that builds on this.
- **Performance from the whole program.** Programs compile to a dataflow operator graph, so
  pipelining, incremental computation, parallelization and vectorization are properties of the
  execution model. The planner sees every query and every handler at once. The aim is the
  performance of a hand-tuned system without hand-tuning it; today's runtime is single-node.

Cambra treats **coding agents as first-class programmers**. An agent converges on a correct system
only as fast as the feedback it gets, and the compiler, the refinement checker and the inspector are
built to give it precise feedback on the whole application, not one component at a time.

These features are landing incrementally. Refinement inference and constraint solving are in the CCL
type system today; whole-application contracts on top of them are the driving design direction. The
[demo program library](docs/demo-programs.md) tracks exactly what runs today.

## Status: research preview

This repository is published so the approach can be read, studied, and discussed — **not** because Cambra is ready to use.

- **No releases, no binaries.** If you want to poke at it, build from source (below).
- **Everything is unstable.** The Pythonic surface syntax is itself transitional — CHL is converging toward its own syntax (see the spec's *Direction* notes). Core language, types, and interfaces all change without notice.
- **Not for production.** The interpreter is a single-node runtime under active development; substantial parts of the language are decided but not yet implemented. [docs/demo-programs.md](docs/demo-programs.md) is an honest ledger of what runs today and what doesn't.
- **Closed contribution, open discussion.** We aren't accepting pull requests at this stage, but issues — bug reports, questions, design discussion — are welcome. See [CONTRIBUTING.md](CONTRIBUTING.md).

## How it works

- **Denotationally**, a Cambra program is a term in a pure, dependently-typed functional language.
- **Operationally**, a Cambra program compiles to a dataflow **operator** implementing a producer/consumer interface, and the runtime drives the resulting operator graph with streaming dataflow semantics. Pipelining, incremental computation, parallelization, and vectorization are properties of the execution model, not features bolted onto it.

Programs are written in a Pythonic surface syntax — the Cambra High-level Language (**CHL**) — that lowers into a small core language (**CCL**: literals, records, lambdas, lets, application), where the program is type-checked, optimized, and converted to operators.

The aim is to abstract over memory, threads, and connections the way garbage collection abstracted over allocation: the programmer writes the logic and the high-level architecture; batching, incrementality, join strategies, and scheduling are the runtime's job. Put differently: the elegance that query planners bring to `SELECT` statements, applied to whole programs.

```python
import std::http

products = [
    (sku="espresso", price=3),
    (sku="latte",    price=5),
]

# Orders arrive over HTTP: each POST body is an order record.
run std::http::serve(port="8080", method="POST", path="/order") as order_route
orders = [parse_order(r.body()) for r in order_route::requests]
order_route::respond([http::ok_text("ok\n") for o in orders])

# Rolling revenue, served: the order stream joined to the catalog,
# summed up to each reading transaction's time.
run std::http::serve(port="8080", method="GET", path="/revenue") as revenue_route
revenue_resps: Feed(http::Response)
for req in revenue_route::requests:
    with t = begin():
        so_far = orders.restrict(\o -> o.time < t::now())
        revenue = sum([p.price * o.qty for p in products for o in so_far if p.sku == o.sku])
        revenue_resps << http::ok_text(str(revenue) + "\n")
revenue_route::respond(revenue_resps)
```

The comprehension is not an embedded query DSL, and `orders` is not a list — it's the stream of requests hitting `/order`. The planner notices the equality predicate and lowers the cross product to a keyed hash-join. And note what `/revenue` returns: a bare `sum` over the order stream would denote *total* revenue — a value that exists only once the stream closes — so the handler instead pins the aggregate to its transaction's time, making "revenue to date" a well-defined read at any moment. The pinned view is materializable: the runtime is free to maintain the join-and-sum incrementally as orders arrive rather than rescanning the feed per request.

The ingest half of this program runs today, and so does the batch form of the query — swap the endpoint for an order list and the join-plus-`sum` runs end to end (a `for` loop over `stdin::lines()` that writes each line with `stdout::writeln` is likewise a complete streaming program). The `/revenue` handler is written in the decided-but-still-landing part of the language — transactional reads over feeds with time-pinned aggregates; the [program ledger](docs/demo-programs.md) pins this exact shape (`txn_kv`) and tracks its blockers. The direction ([spec](docs/chl-spec.md)) is the full storefront this example is trimmed from: concurrent handlers over transactional state, promotion budgets as time-pinned views just like this one, and invariants like non-negative inventory discharged by the refinement type system (deleting the guard that maintains them is a type error) — decided and specified, not yet running.

## Reading map

Ordered for a newcomer; each layer is precise about what is implemented versus decided versus tentative.

0. [guide/](guide/README.md) — the guide: what Cambra replaces in a conventional backend, one component per chapter, with programs the test suite runs. Start here if you have not seen the language.
1. [docs/design.md](docs/design.md) — the guided tour: the language feature by feature, the compilation pipeline, and the execution model — with explicit markers for what runs today versus decided direction.
2. [docs/chl-spec.md](docs/chl-spec.md) — the surface-language specification. Status markers separate implemented behaviour from decided-but-unimplemented direction.
3. [docs/operational-semantics/summary.md](docs/operational-semantics/summary.md) — the runtime's formal model: **tilings** (progress algebras of monotonically-growing partial results), **guards** (structural decomposition of a computation), and **operators** (the producer/consumer counterpart of a function). Full definitions in [semantics.md](docs/operational-semantics/semantics.md), a worked end-to-end example in [example.md](docs/operational-semantics/example.md).
4. [docs/demo-programs.md](docs/demo-programs.md) — runnable programs mapped to their status: what works, what's blocked, and on what.
5. [src/design.md](src/design.md) — source layout and the index of per-module design docs.

## Building from source

Requires:

- a recent Rust toolchain, pinned in [rust-toolchain.toml](rust-toolchain.toml);
- cmake 3.26 or newer and a C++20 compiler.

The type checker decides refinement subtyping queries with [Z3](https://github.com/Z3Prover/z3),
linked into the compiler. Running the compiler needs no external solver. The `z3-sys` crate builds
Z3 from its bundled source with cmake on the first build of each Cargo profile in a target
directory. That adds about 4.5 minutes to the build on an Apple M5 Pro and about 23 minutes on
GitHub's 4-core `ubuntu-latest` runner. Cargo builds Z3 again after `cargo clean`, a Rust
toolchain change, or a change to the profile settings Z3 builds with.

On macOS, install the Xcode command-line tools for the compiler and cmake from Homebrew:

```bash
xcode-select --install
brew install cmake
```

On Debian 13 or Ubuntu 24.04 and newer:

```bash
sudo apt install cmake g++
```

Older releases package a cmake older than 3.26; install a newer one from
[Kitware's APT repository](https://apt.kitware.com/) or with `pip install cmake`.

Each clone or worktree of the repository has its own target directory, so each builds Z3 again.
[ccache](https://ccache.dev/) shares the compiled objects between them. Install it
(`brew install ccache`, or `sudo apt install ccache`) and add to `~/.cargo/config.toml`:

```toml
[env]
CMAKE_C_COMPILER_LAUNCHER = "ccache"
CMAKE_CXX_COMPILER_LAUNCHER = "ccache"
# A directory that holds your clones and worktrees. Cargo does not expand `~`.
CCACHE_BASEDIR = "/Users/you"
```

`z3-src` passes the launchers to cmake. ccache rewrites the absolute paths under `CCACHE_BASEDIR`
relative to the build directory, so clones and worktrees at the same depth below it share their
objects, and Z3 then builds in seconds.

```bash
cargo build          # build
cargo test           # run tests
./ci.sh fast         # local gate (fmt + debug clippy + tests + the frontend checks)
./ci.sh              # full CI suite (fmt + clippy in debug & release + doc + tests)
```

Debug builds carry line tables only, so backtraces and profilers name `file.rs:line` but a
debugger cannot show variables. For a debugging session, build with full debug info:

```bash
CARGO_PROFILE_DEV_DEBUG=full cargo build   # likewise cargo test / cargo run
```

To keep it on, export the variable, or set `debug = "full"` under `[profile.dev]` in
`~/.cargo/config.toml`. [CLAUDE.md](CLAUDE.md#debug-symbols) has the details.

Run a program:

```bash
cargo run -- stdlib/tests/io.cambra
```

### Inspector

The inspector serves the source alongside one IR tree pane per compiler stage, cross-linked by node→node provenance, with the operator graph as its terminal pane. Two modes, exclusive by construction.

Pass `--inspect-only` to compile a program and serve that view without running it:

```bash
cargo run -- --inspect-only stdlib/tests/io.cambra
```

`--inspect-only` is exclusive with the flags that run a program (`--inspect`, `--control`): one answers what the program *is*, the other what a run of it *does*.

Pass `--inspect` to run the program and additionally stream the values flowing through its operators over `GET /api/live`.
Save this program as `echo.cambra` to inspect a live stdin stream.

```python
import std::io::stdout
import std::io::stdin

for line in stdin::lines():
    stdout::writeln(line)
```

```bash
printf 'hello\nworld\n' | cargo run -- --inspect echo.cambra
```

The browser's `Values` pane draws them: choose “inspect data” on a source or an operator to watch what it holds. The page holds `/api/live` open while it is loaded, so that is when values are recorded.

Both default to port 8080 (`--inspect=9090` to change it; `--inspect=0` lets the OS pick a free one, and the startup line on stderr names the port it picked). Under `--inspect` values are recorded only while a client holds `/api/live` open, and the process stays alive after the program finishes, so a client connected through the run can still read them; Ctrl+C to exit. `--dump-snapshot` prints the static payload as JSON and exits. See [docs/inspector.md](docs/inspector.md).

### Control port

Pass `--control` to let a running program be diffed against, and replaced by, a new version of its source. Both endpoints take the new source as the query string or the request body:

```bash
sed 's/{PORT}/8080/g' tests/programs/http_greeter/program.cambra > /tmp/greeter.cambra
cargo run -- --control /tmp/greeter.cambra

# in another terminal, with the edited program in v2.cambra:
curl --data-binary @v2.cambra localhost:8081/diff
curl --data-binary @v2.cambra localhost:8081/reload
```

`/diff` reports how the two versions differ and changes nothing. `/reload` replaces the program in place: sockets stay open, every binding whose computation is unchanged keeps running, and a variable whose logic you did edit resumes from the value it was holding. It compares at `channelized` by default; add `phase=<name>&` before the source to compare somewhere else (`lowered`, `inferred`, `inlined`, `channelized`, `lambda-elim`, `planned`).

A reload may change the program's logic freely, add endpoints, and stop serving ones it no longer wants (their addresses then answer 404). A variable may even move to another loop: it keeps its value and starts counting positions in whatever it now iterates. The one thing a reload may not do is break continuity of state: a variable the running program is holding a value for must be one the new version declares, or one it loads under another name with `@LoadFrom`, at a type the value fits, and one the source names well enough to tell from its siblings — or the reload is refused and the running program is left serving. See [program-evolution.md](src/ccl/design/program-evolution.md#state-takeover).

The control port defaults to 8081 (`--control=9090` to change it, `--control=0` for any free port, named on stderr at startup).

## License

Apache 2.0 — see [LICENSE](LICENSE).
