# 7. Reload and branching

**Replaces:** the deploy pipeline's restart, the schema migration tool, and the staging
environment.

Changing a conventional backend takes coordinated steps. A migration changes the database's
shape. A deploy replaces the server processes. In between, old code runs against the
new schema or new code against the old one, and the migration has to be written so both work.
Trying a change against production data means copying production.

A Cambra program holds its state, so the runtime can do two things a stateless server cannot.

- **Reload** replaces the code of a running program and keeps the state. The new version is
  compiled against the old one, and the compiler decides what carries over.
- **Branching** runs a second version beside the first, starting from a copy of its state, so a
  change is tried against real data before it replaces anything.

## Changing logic

This is version 1 of a shop. Every order adds 3 to `revenue`.

```python serve id=shop
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/order",
) as order_route
run std::http::serve(
    port="8080", method="GET", path="/revenue",
) as revenue_route

revenue: Cell(Int) := 0
orders: Cell(Int) := 0

order_replies: Feed(http::Response)
for req in order_route::requests:
    with begin():
        revenue += 3
        orders += 1
    order_replies << http::ok_text("ok")
order_route::respond(order_replies)

revenue_replies: Feed(http::Response)
for req in revenue_route::requests:
    with begin():
        revenue_replies << http::ok_text(string::from_int(revenue) + " from " + string::from_int(orders) + " orders")
revenue_route::respond(revenue_replies)
```

```text session
> POST /order a
ok
> POST /order b
ok
> GET /revenue
6 from 2 orders
```

Version 2 raises the price to 5. One line changes. The program keeps running, and both cells
keep their values.

```python reload
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/order",
) as order_route
run std::http::serve(
    port="8080", method="GET", path="/revenue",
) as revenue_route

revenue: Cell(Int) := 0
orders: Cell(Int) := 0

order_replies: Feed(http::Response)
for req in order_route::requests:
    with begin():
        revenue += 5
        orders += 1
    order_replies << http::ok_text("ok")
order_route::respond(order_replies)

revenue_replies: Feed(http::Response)
for req in revenue_route::requests:
    with begin():
        revenue_replies << http::ok_text(string::from_int(revenue) + " from " + string::from_int(orders) + " orders")
revenue_route::respond(revenue_replies)
```

```text session
> GET /revenue
6 from 2 orders
> POST /order c
ok
> GET /revenue
11 from 3 orders
```

The two old orders are still counted at 3 each, and the new one at 5. In
`revenue: Cell(Int) := 0`, the `0` is the cell's initializer. It ran once, when version 1
started, and a reload does not run it again.

A reload is a change to a dataflow graph. The runtime compares the two versions, keeps every
operator that did not change along with its state, and replaces the ones that did. Requests in
flight are not dropped, because the route itself is one of the operators that was kept.

## Migrating state

Version 3 moves from whole units to cents. `revenue` goes away, and `revenue_cents` replaces
it. `@LoadFrom(revenue)` reads the old cell's value once, as the new version takes over.

```python reload
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/order",
) as order_route
run std::http::serve(
    port="8080", method="GET", path="/revenue",
) as revenue_route

@LoadFrom(revenue)
revenue_units: Int
revenue_cents: Cell(Int) := revenue_units * 100
orders: Cell(Int) := 0

order_replies: Feed(http::Response)
for req in order_route::requests:
    with begin():
        revenue_cents += 500
        orders += 1
    order_replies << http::ok_text("ok")
order_route::respond(order_replies)

revenue_replies: Feed(http::Response)
for req in revenue_route::requests:
    with begin():
        revenue_replies << http::ok_text(string::from_int(revenue_cents) + " cents from " + string::from_int(orders) + " orders")
revenue_route::respond(revenue_replies)
```

```text session
> GET /revenue
1100 cents from 3 orders
> POST /order d
ok
> GET /revenue
1600 cents from 4 orders
```

The migration is three lines in the program, written in the language the rest of the program is
written in, and type-checked with it. There is no window where old code sees new data: the
state and the code that reads it change in one step.

## A reload that would lose data is refused

A version that stops declaring a cell holding state does not load. This one drops `orders`:

```python reload
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/order",
) as order_route
run std::http::serve(
    port="8080", method="GET", path="/revenue",
) as revenue_route

revenue_cents: Cell(Int) := 0

order_replies: Feed(http::Response)
for req in order_route::requests:
    with begin():
        revenue_cents += 500
    order_replies << http::ok_text("ok")
order_route::respond(order_replies)

revenue_replies: Feed(http::Response)
for req in revenue_route::requests:
    with begin():
        revenue_replies << http::ok_text(string::from_int(revenue_cents) + " cents")
revenue_route::respond(revenue_replies)
```

```text error
`orders` is no longer declared
```

A refused reload changes nothing. The previous version is still running, with its state:

```text session
> GET /revenue
1600 cents from 4 orders
```

The same holds for a version with a type error, or one that changes a cell's type without a
migration. A deploy that fails does so before it touches the running program. There is no
half-migrated state to roll back.

## Branches

The runtime can also run a second version beside the first. A branch starts from its parent's
state at the moment it is created, receives the same requests, and keeps its own state from then
on. It is a staging environment that starts with production's data and costs one more program in
the same process.

Branches run through the native control port, so the guide site does not run this part.
Start a program with `--control`, then post a version to a branch name:

```bash
cambra --control=9090 shop.cambra &
curl -X POST --data-binary @shop_staging.cambra localhost:9090/branch/staging
curl localhost:9090/branches
curl -X POST localhost:9090/branch/staging/delete
```

`POST /reload` on the same port takes the next version of a program. It is the reload shown
earlier in this chapter.

## Where this is heading

- **Branching as a workflow.** Branches exist in the runtime. Choosing which branch answers a
  client, promoting a branch, and protecting `main` are design work in progress
  ([program-evolution.md](../src/ccl/design/program-evolution.md)).
- **`@Discard`.** Dropping a cell on purpose is spelled `@Discard`, decided and not implemented
  ([8.9 `@Discard`](../docs/chl-spec.md#89-discard-decided)).
- **Reloading a program of several modules.** A reload takes a single-file program today
  ([9.18](../docs/chl-spec.md#918-reloading-a-program-of-modules)).

Next: [Modules](08-modules.md).
