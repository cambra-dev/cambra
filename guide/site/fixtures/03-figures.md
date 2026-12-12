# Figures

## One program for the stack

<!-- widget: stack-map -->

```python fragment
import std::http
run std::http::serve(port="8080", method="POST", path="/reserve") as reserve_route

stock: Cell(Map(String, Int)) := box(map(["pen": 1, "ink": 0]))

reserve_replies: Feed(http::Response)
for req in reserve_route::requests:
    sku = req.body()
    reply = with begin():
        match stock[sku]:
            case Option::some(n):
                if n > 0:
                    stock[sku] := n - 1
                    "reserved " + sku
                else:
                    "sold out: " + sku
            case Option::none:
                "unknown " + sku
    reserve_replies << http::ok_text(reply)
reserve_route::respond(reserve_replies)
```

| Component | Lines | In Cambra |
| --- | --- | --- |
| API server | 1-2, 7-8, 20 | A route is a source of requests, and its replies are a feed. |
| Postgres | 4 | A root cell holds durable state. |
| Transactions | 9-18 | `with begin():` is one serializable transaction. |
| Queue | 6, 19 | `Feed(T)` buffers the replies until the route sends them. |
| Migrations | 4 | Reloading a new version keeps the cell; a type change is refused. |

<!-- /widget -->

## Two ways to write it

<!-- widget: tabs -->

The same counter, with a conventional stack and in Cambra.

#### Conventional stack

A web framework, a database table, and a migration:

```bash
psql -c 'create table counter (n int not null)'
```

```text
POST /inc -> UPDATE counter SET n = n + 1 RETURNING n
```

#### Cambra

```python run
total := 0
for c in ["inc", "inc", "dec"]:
    if c == "inc":
        total += 1
    else:
        total -= 1
total
```

```text output
1
```

<!-- /widget -->

A widget the site does not know keeps its fallback:

<!-- widget: no-such-widget -->

This paragraph is the fallback.

<!-- /widget -->
