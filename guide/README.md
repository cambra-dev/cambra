# The Cambra guide

Cambra is a programming language and runtime for backends. Its constructs are general: values,
collections, functions, mutable state and transactions. They are enough to express directly what
a backend team usually builds by connecting separate systems, because the runtime is designed to
make program state durable, as a database's is, and to scale execution across machines without a
change to the program. Storing data, querying it, reacting to a stream, serving a request and
running a background job are each a few lines of ordinary code, and one compiler checks all of
it.

As of 2026-12-17, a program runs in one process and holds its state in memory. Durability is
implemented and in review ([design](../docs/durability.md),
[pull requests](https://github.com/cambra-dev/cambra/pull/1123)). Scale-out is a design
([Concurrency and distribution](../src/ccl/design/mutability.md#concurrency-and-distribution)).
[Chapter 9](09-future.md) describes both.

The language has no built-in database, queue or cache. This guide shows how each of those use
cases is written instead, one infrastructure component at a time. Each chapter takes a component
you already run, shows the Cambra code that covers the same need, and lets you change that code
and see what happens.

It is written for engineers who have built and operated a conventional backend. It assumes no
knowledge of Cambra. The syntax looks like Python, and the first chapter introduces what differs.

## The idea in one program

Here is a small inventory service. It takes reservations over HTTP, never oversells, keeps a
running count of what it sold, and hands every request to a background worker for auditing.

In a conventional stack that is an API server, a database, a transaction with a row lock, a
message queue with a worker, and a counter in a cache. The table under the program maps each of
those to the lines that do its job.

<!-- widget: stack-map -->

```python serve
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/reserve",
) as reserve_route
run std::http::serve(
    port="8080", method="GET", path="/status",
) as status_route

stock: Cell(Map(String, Int)) := box(map(["pen": 2, "ink": 1]))
sold: Cell(Int) := 0
audited: Cell(Int) := 0

def reserve(sku: String) => String:
    match stock[sku]:
        case Option::some(n):
            if n > 0:
                stock[sku] := n - 1
                sold += 1
                "reserved " + sku
            else:
                "sold out: " + sku
        case Option::none:
            "unknown sku: " + sku

replies: Feed(http::Response)
for req in reserve_route::requests:
    reply = with begin():
        reserve(req.body())
    replies << http::ok_text(reply)
reserve_route::respond(replies)

for req in reserve_route::requests:
    with begin():
        audited += 1

status: Feed(http::Response)
for req in status_route::requests:
    with begin():
        status << http::ok_text(string::from_int(sold) + " sold, " + string::from_int(audited) + " audited")
status_route::respond(status)
```

```text session
> POST /reserve pen
reserved pen
> POST /reserve pen
reserved pen
> POST /reserve pen
sold out: pen
> POST /reserve ink
reserved ink
> POST /reserve cap
unknown sku: cap
> GET /status
3 sold, 5 audited
```

| Component | Lines | In Cambra |
| --- | --- | --- |
| API server | 4-9, 27-32, 38-42 | A route is a live collection of requests. A handler is a loop or a comprehension over it. [Chapter 4](04-serving.md) |
| Database | 11-13 | A `Cell` is state the program holds. Reads and writes are memory operations, with no round trip. [Chapter 3](03-state.md) |
| Query layer | 16, 24 | A lookup is an expression, typed with the rest of the program. A missing key is an `Option` the code must handle. [Chapter 1](01-queries.md) |
| Transactions and locks | 29-30, 35-36, 40-41 | `with begin():` is one serializable transaction. The check on line 18 and the write on line 19 cannot interleave with another request. [Chapter 3](03-state.md) |
| Message queue | 28, 31, 34 | A stream is a typed collection with any number of readers. Fan-out to a second consumer is line 34, with no broker. [Chapter 2](02-streams.md) |
| Background worker | 34-36 | A loop over a stream runs each job as it arrives, beside the handler. [Chapter 4](04-serving.md) |
| Cache | 12, 20, 41 | `sold` is kept current by the transaction that changes it, so a read never recomputes it and never sees a stale value. [Chapter 4](04-serving.md) |

<!-- /widget -->

Nothing in that program is a client for another system. The compiler sees the handler, the
state, the transaction and the queue as one program, so it can type-check, plan and reload them
together. The rest of the guide's claims follow from that.

## Chapters

| Chapter | The component it replaces | What Cambra does instead |
| --- | --- | --- |
| [1. Queries](01-queries.md) | SQL strings, an ORM, result mapping | A query is an expression. The compiler plans the join. |
| [2. Streams](02-streams.md) | A message queue and its consumers | A live source is a collection. The same query streams. |
| [3. State and transactions](03-state.md) | A transactional database, locks, isolation levels | State is a variable. A transaction is a block, and it is serializable. |
| [4. Serving](04-serving.md) | An API server, a job runner, a cache | Routes, workers and views are loops over streams and state. |
| [5. Refinement types](05-refinements.md) | `CHECK` constraints, validators, defensive code | An invariant is a type. An SMT solver proves it at compile time. |
| [6. Capabilities](06-capabilities.md) | Conventions and code review | What a function may touch is part of its type, inferred and checked. |
| [7. Reload and branching](07-reload.md) | Restarts, schema migrations, staging | The runtime swaps code under running state. A migration is three lines. A branch is a copy of the running program to try a change on. |
| [8. Modules](08-modules.md) | Service boundaries and RPC | A module has private state and a checked interface, with no network between. |
| [9. What comes next](09-future.md) | An autoscaler, a cluster, generated clients, a hosting setup | Direction, not built yet: durable state, scale to zero, scale-out, federation, hosting, Python and Rust interop, indexes. |

The chapters build on each other in order, and each one also stands alone. If you have ten
minutes, read [3](03-state.md), [5](05-refinements.md) and [7](07-reload.md).

## What runs today and what is direction

Cambra is under active development, and the guide marks which is which:

- **Every program in an editor runs.** The repository's test suite compiles and runs each one and
  compares its output with the text beside it, natively and in WebAssembly. A program that stops
  working fails the build.
- **A block labelled "direction" does not run.** It shows a design that is decided and that the
  compiler does not implement yet. A section named "Where this is heading" says what is coming
  and links the design.

## Reading the guide

The guide is Markdown in the repository, so it reads on GitHub as it is. Code, output and
diagnostics are all on the page.

The guide site adds the editors. Build it from a checkout:

```bash
(cd guide/site && npm install)         # the site's packages, Z3 for WebAssembly among them
guide/wasm/build.sh                    # the compiler, as WebAssembly
cd guide/site && npm run dev
```

In the browser the SMT solver is Z3 built for WebAssembly, at the release the native compiler
links. The programs the guide ships are decided from recorded answers, so they run before Z3 has
loaded. The first edit that needs a new answer loads Z3, which is 37 MB.
[wasm/README.md](wasm/README.md) has the details.

The guide changes with the language. [AUTHORING.md](AUTHORING.md) describes the format and the
tests that keep each chapter true.

For the full language, read the [specification](../docs/chl-spec.md). For how the compiler and
runtime work, read the [design overview](../docs/design.md).
