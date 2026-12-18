# Services

## A service

A program that serves HTTP routes runs until it is stopped. Start it, then send the requests below.

```python serve
import std::http
run std::http::serve(port="8080", method="POST", path="/reserve") as reserve_route
run std::http::serve(port="8080", method="GET", path="/last") as last_route

stock: Cell(Map(String, Int)) := box(map(["pen": 1, "ink": 0]))
last_sold: Cell(String) := "(none)"

reserve_replies: Feed(http::Response)
for req in reserve_route::requests:
    sku = req.body()
    reply = with begin():
        match stock[sku]:
            case Option::some(n):
                if n > 0:
                    stock[sku] := n - 1
                    last_sold := sku
                    "reserved " + sku
                else:
                    "sold out: " + sku
            case Option::none:
                "unknown " + sku
    reserve_replies << http::ok_text(reply)
reserve_route::respond(reserve_replies)

last_replies: Feed(http::Response)
for req in last_route::requests:
    with begin():
        last_replies << http::ok_text(last_sold)
last_route::respond(last_replies)
```

```text session
> POST /reserve pen
reserved pen
> POST /reserve pen
sold out: pen
> GET /last
pen
> GET /missing
404 Not Found
```

<!-- try: Let a sold-out item through | if n > 0: => if true: -->

## Reloading

The next version adds a route. Reloading keeps the running program's state.

```python reload
import std::http
run std::http::serve(port="8080", method="POST", path="/reserve") as reserve_route
run std::http::serve(port="8080", method="GET", path="/last") as last_route
run std::http::serve(port="8080", method="GET", path="/stock") as stock_route

stock: Cell(Map(String, Int)) := box(map(["pen": 1, "ink": 0]))
last_sold: Cell(String) := "(none)"

reserve_replies: Feed(http::Response)
for req in reserve_route::requests:
    sku = req.body()
    reply = with begin():
        match stock[sku]:
            case Option::some(n):
                if n > 0:
                    stock[sku] := n - 1
                    last_sold := sku
                    "reserved " + sku
                else:
                    "sold out: " + sku
            case Option::none:
                "unknown " + sku
    reserve_replies << http::ok_text(reply)
reserve_route::respond(reserve_replies)

last_replies: Feed(http::Response)
for req in last_route::requests:
    with begin():
        last_replies << http::ok_text(last_sold)
last_route::respond(last_replies)

stock_replies: Feed(http::Response)
for req in stock_route::requests:
    with begin():
        stock_replies << http::ok_text(string::from_int(len(stock)))
stock_route::respond(stock_replies)
```

```text output
added route GET /stock
```

```text session
> GET /last
pen
> GET /stock
2
```

A version that changes a cell's type is refused, and the running program keeps its state:

```python reload
import std::http
run std::http::serve(port="8080", method="GET", path="/last") as last_route

last_sold: Cell(Int) := 0

last_replies: Feed(http::Response)
for req in last_route::requests:
    with begin():
        last_replies << http::ok_text(string::from_int(last_sold))
last_route::respond(last_replies)
```

```text error
last_sold
```

## Standard input

A program that reads `stdin()` answers when its input ends.

```python serve
commands = [c for c in stdin() if c != ""]
total := 0
for c in commands:
    if c == "inc":
        total += 1
    elif c == "dec":
        total -= 1
total
```

```text session
> stdin inc
> stdin inc
> stdin dec
> stdin inc
> stdin-close
= 2
```
