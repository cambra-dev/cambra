# The Cambra guide

Cambra is a programming language and runtime for backends. A Cambra program holds its own state,
serves its own requests, and runs its own queries, streams and transactions. The pieces a backend
team usually assembles from separate systems are constructs in one language, checked by one
compiler.

This guide shows what that buys, one infrastructure component at a time. Each chapter takes a
component you already run, shows the Cambra code that stands in for it, and lets you change that
code and see what happens.

It is written for engineers who have built and operated a conventional backend. It assumes no
knowledge of Cambra. The syntax looks like Python, and the first chapter introduces what differs.

## The idea in one program

Here is a small inventory service. It takes reservations over HTTP, never oversells, keeps a
running count of what it sold, and hands every request to a background worker for auditing.

In a conventional stack that is an API server, a database, a transaction with a row lock, a
message queue with a worker, and a counter in a cache. The table under the program maps each of
those to the lines that replace it.

<!-- widget: stack-map -->

```python serve
import std::http
import std::string

run std::http::serve(port="8080", method="POST", path="/reserve") as reserve_route
run std::http::serve(port="8080", method="GET", path="/status") as status_route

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

requested = [r.body() for r in reserve_route::requests]
for sku in requested:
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
> POST /reserve cap
unknown sku: cap
> GET /status
2 sold, 4 audited
```

| Component | Lines | In Cambra |
| --- | --- | --- |
| API server | 4-5, 23-28, 35-39 | A route is a live collection of requests. A handler is a loop or a comprehension over it. [Chapter 4](04-serving.md) |
| Database | 7-9 | A `Cell` is state the program holds. Reads and writes are memory operations, with no round trip. [Chapter 3](03-state.md) |
| Query layer | 12, 15 | A lookup is an expression, typed with the rest of the program. A missing key is an `Option` the code must handle. [Chapter 1](01-queries.md) |
| Transactions and locks | 25-26, 32-33, 37-38 | `with begin():` is one serializable transaction. The check on line 14 and the write on line 15 cannot interleave with another request. [Chapter 3](03-state.md) |
| Message queue | 23, 27, 30 | A stream is a typed collection with any number of readers. Fan-out to a second consumer is line 30, with no broker. [Chapter 2](02-streams.md) |
| Background worker | 31-33 | A loop over a stream runs each job as it arrives, beside the handler. [Chapter 4](04-serving.md) |
| Cache | 8, 16, 38 | `sold` is kept current by the transaction that changes it, so a read never recomputes it and never sees a stale value. [Chapter 4](04-serving.md) |

<!-- /widget -->

Nothing in that program is a client for some other system. The compiler sees the handler, the
state, the transaction and the queue together, and that is where the rest of the guide's claims
come from: it can check them together, plan them together, and change them together.

## A first program to run

The examples in this guide are live on the [guide site](#reading-the-guide): the editor runs the
real Cambra compiler in your browser. This one is a join, written as a comprehension.

```python run
orders = [(sku="espresso", qty=2), (sku="latte", qty=1), (sku="espresso", qty=3)]
prices = [(sku="espresso", price=3), (sku="latte", price=5)]

sum([p.price * o.qty for p in prices for o in orders if p.sku == o.sku])
```

```text output
20
```

<!-- try: Order 30 espressos | (sku="espresso", qty=3)] => (sku="espresso", qty=30)] -->

```text output try
101
```

## Chapters

| Chapter | The component it replaces | What Cambra does instead |
| --- | --- | --- |
| [1. Queries](01-queries.md) | SQL strings, an ORM, result mapping | A query is an expression. The compiler plans the join. |
| [2. Streams](02-streams.md) | A message queue and its consumers | A live source is a collection. The same query streams. |
| [3. State and transactions](03-state.md) | A transactional database, locks, isolation levels | State is a variable. A transaction is a block, and it is serializable. |
| [4. Serving](04-serving.md) | An API server, a job runner, a cache | Routes, workers and views are loops over streams and state. |
| [5. Refinement types](05-refinements.md) | `CHECK` constraints, validators, defensive code | An invariant is a type. An SMT solver proves it at compile time. |
| [6. Capabilities](06-capabilities.md) | Conventions and code review | What a function may touch is part of its type, inferred and checked. |
| [7. Hot reload](07-reload.md) | Restarts, schema migrations, staging | The runtime swaps code under running state. A migration is three lines. |
| [8. Modules](08-modules.md) | Service boundaries and RPC | A module has private state and a checked interface, with no network between. |

The chapters build on each other in order, and each one also stands alone. If you have ten
minutes, read [3](03-state.md), [5](05-refinements.md) and [7](07-reload.md).

## What runs today and what is direction

Cambra is under active development. This guide is honest about the line between the two:

- **Every program in an editor runs.** The repository's test suite compiles and runs each one and
  compares its output with the text beside it, natively and in WebAssembly. A program that stops
  working fails the build.
- **A block labelled "direction" does not run.** It shows syntax that the language specification
  has decided and the compiler does not implement yet. Each chapter ends with a section that
  says what is coming and links the specification.
- **The largest gap is durability.** State lives in memory today. It survives a code change
  through hot reload, and it does not survive a restart. Durable state is designed
  ([durability.md](../docs/durability.md)) and not built. Read "replaces the database" in this
  guide as a statement about the programming model, which is real, and about the storage engine,
  which is coming.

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
