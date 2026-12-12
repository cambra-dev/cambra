# 4. Serving

**Replaces:** the API server and its framework, the background-job runner, and the cache in
front of the database.

A three-tier app has a stateless server between the client and the database. Because the server
is stateless, everything it would like to remember moves somewhere else: work that outlives a
request moves to a job queue, and an answer that is expensive to recompute moves to a cache.
Each of those is another system to deploy, to keep consistent with the database, and to warm up
after a restart.

A Cambra program serves requests itself, and it has state ([chapter 3](03-state.md)) and streams
([chapter 2](02-streams.md)). This chapter builds the three pieces from those parts.

## A route

`run std::http::serve(...)` starts a route. Its requests are a live collection, and its replies
are a collection the program hands back.

```python serve
import std::http

run std::http::serve(
    port="8080", method="POST", path="/echo",
) as echo
run std::http::serve(
    port="8080", method="GET", path="/hello",
) as hello

echo::respond([http::ok_text("you said " + r.body()) for r in echo::requests])

hello::respond([
    http::ok_text("hello, " + http::query_param(r.target(), "name").unwrap_or("stranger"))
    for r in hello::requests
])
```

```text session
> POST /echo hi
you said hi
> GET /hello?name=ada
hello, ada
> GET /hello
hello, stranger
> GET /nope
404 Not Found
```

A handler is a comprehension over the route's requests. It is the query from chapter 1 and the
stream from chapter 2: one reply per request, produced as each request arrives.

## Routes over shared state

Three routes share one cell. Each request does its read, check and write in one transaction, so
concurrent reservations cannot oversell.

```python serve id=inventory
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/reserve",
) as reserve_route
run std::http::serve(
    port="8080", method="POST", path="/restock",
) as restock_route
run std::http::serve(
    port="8080", method="GET", path="/stock",
) as stock_route

stock: Cell(Map(String, Int)) := box(map(["pen": 2, "ink": 0]))

def reserve(sku: String) => String:
    match stock[sku]:
        case Option::some(n):
            if n > 0:
                stock[sku] := n - 1
                "reserved " + sku
            else:
                "sold out: " + sku
        case Option::none:
            "unknown sku: " + sku

reserve_replies: Feed(http::Response)
for req in reserve_route::requests:
    reply = with begin():
        reserve(req.body())
    reserve_replies << http::ok_text(reply)
reserve_route::respond(reserve_replies)

def restock(sku: String, body: String) => http::Response:
    match string::parse_int(body):
        case Option::some(qty):
            match stock[sku]:
                case Option::some(n):
                    total = n + qty
                    stock[sku] := total
                    http::ok_text(sku + ": " + string::from_int(total))
                case Option::none:
                    http::Response::new(404, box([]), "unknown sku: " + sku)
        case Option::none:
            http::Response::new(400, box([]), "the body must be a quantity")

restock_replies: Feed(http::Response)
for req in restock_route::requests:
    reply = with begin():
        restock(http::query_param(req.target(), "sku").unwrap_or(""), req.body())
    restock_replies << reply
restock_route::respond(restock_replies)

stock_replies: Feed(http::Response)
for req in stock_route::requests:
    with begin():
        sku = http::query_param(req.target(), "sku").unwrap_or("")
        stock_replies << http::ok_text(string::from_int(stock[sku].unwrap_or(0)))
stock_route::respond(stock_replies)
```

```text session
> POST /reserve pen
reserved pen
> POST /reserve pen
reserved pen
> POST /reserve pen
sold out: pen
> GET /stock?sku=pen
0
> POST /restock?sku=ink 5
ink: 5
> POST /reserve ink
reserved ink
> GET /stock?sku=ink
4
> POST /restock?sku=ink lots
400 the body must be a quantity
> POST /reserve cap
unknown sku: cap
```

The whole service is this file. It has no schema file, connection pool or ORM model, so a
handler's idea of a row cannot differ from the table's.

`with begin():` is an expression here: `reply = with begin(): ...` is the value of the block if
it commits. The reply is built from that value after the transaction, so a client is never told
"reserved" for a transaction that did not commit.

## A background job

Work that outlives a request is a loop over a feed. The route appends the job and answers at
once. The worker loop runs each job as it arrives and records the result in cells. A second route
reads those cells.

```python serve
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/jobs",
) as submit
run std::http::serve(
    port="8080", method="GET", path="/status",
) as status

jobs: Feed(String)

submit_replies: Feed(http::Response)
for req in submit::requests:
    jobs << req.body()
    submit_replies << http::ok_text("queued " + req.body())
submit::respond(submit_replies)

done: Cell(Int) := 0
bytes: Cell(Int) := 0
for job in jobs:
    size = string::len(job)
    with begin():
        done += 1
        bytes += size

status_replies: Feed(http::Response)
for req in status::requests:
    with begin():
        status_replies << http::ok_text(string::from_int(done) + " done, " + string::from_int(bytes) + " bytes")
status::respond(status_replies)
```

```text session
> POST /jobs resize-photo
queued resize-photo
> POST /jobs send-email
queued send-email
> GET /status
2 done, 22 bytes
```

The queue is `jobs`, a typed value in the program. The worker is the `for` loop. It needs no
broker and no serialization format, and the worker cannot run a different version from the
server. The compiler checks the producer against the consumer because they are in one program.

## A view instead of a cache

A cache exists because recomputing an answer from the database on every read is too slow. It
brings two problems: it can be stale, and something has to fill it before it is useful.

In Cambra the answer is a view. A view is a function that reads cells, so it requires a
transaction, and calling it computes the answer from the snapshot its caller reads. Here
`revenue` and `order_count` are views over two cells that the order handler keeps.

```python serve
import std::http
import std::string

run std::http::serve(
    port="8080", method="POST", path="/order",
) as order_route
run std::http::serve(
    port="8080", method="GET", path="/revenue",
) as revenue_route

espressos: Cell(Int) := 0
lattes: Cell(Int) := 0

def revenue() => Int:
    espressos * 3 + lattes * 5

def order_count() => Int:
    espressos + lattes

order_route::respond([http::ok_text("ok") for r in order_route::requests])

for req in order_route::requests:
    sku = req.body()
    with begin():
        if sku == "espresso":
            espressos += 1
        if sku == "latte":
            lattes += 1

revenue_replies: Feed(http::Response)
for req in revenue_route::requests:
    line = with begin():
        string::from_int(revenue()) + " from " + string::from_int(order_count()) + " orders"
    revenue_replies << http::ok_text(line)
revenue_route::respond(revenue_replies)
```

```text session
> POST /order latte
ok
> POST /order espresso
ok
> POST /order tea
ok
> GET /revenue
8 from 2 orders
```

A view cannot be stale. The read is a transaction, and both views are computed from the one
snapshot it reads, so the revenue and the count always describe the same set of orders. A view
is also not a second copy of the data, so nothing has to invalidate it or fill it.

The compiler infers that `revenue` requires a transaction, because it reads cells. Calling it
outside `with begin():` is a compile error ([chapter 6](06-capabilities.md)).

## Where this is heading

**Views the compiler maintains.** These two views are cheap because they read two integers. A
view over a collection, such as revenue summed over every order ever placed, should not be
recomputed on each read. The decided design marks such a view `@Materialize`, and the runtime
then keeps its value current incrementally, inside each transaction that changes what the view
reads. A read is still a function call in a transaction and still cannot be stale. Caches and
indexes are both materialized views in this design
([Views](../src/ccl/design/mutability.md#views)).

```python direction
orders: Cell(List(Order)) := []

@Materialize
def revenue() => Int requires Transaction:
    sum([o.qty * o.unit_price for o in orders])
```

**Scheduled work.** A cron job is a loop over a timer source. Timers are specified as alarms and
not built ([chapter 2](02-streams.md#where-this-is-heading)), so today a background job starts
when a request or a feed element arrives.

**Structured requests.** A request is a method, a target and a body of text today. Parsing JSON
into typed records at the boundary is planned ([7.3 Sources](../docs/chl-spec.md#73-sources)).

Next: [Refinement types](05-refinements.md).
