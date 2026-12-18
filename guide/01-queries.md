# 1. Queries

**Replaces:** the query layer. SQL in strings, an ORM, the result-mapping code between them and
your types.

In a conventional backend, application code and queries live in two languages. The application
builds a SQL string, the database plans and runs it, and a mapping layer turns rows back into
values. The compiler of the application language sees a string. The database sees one query at a
time.

In Cambra a query is an expression in the language. A collection is a value, a comprehension is a
query, and the planner that picks a join strategy is the same compiler that type-checks the rest
of the program.

## A filter and an aggregate

Records are written `(field=value, ...)`. A comprehension has a `for` clause for each collection
it reads and an `if` clause for each condition. A program's output is what it writes:
`stdout::writeln` writes one line of text.

```python run
import std::io::stdout
import std::string

orders = [
    (sku="latte", qty=2, price=5, paid=True),
    (sku="espresso", qty=1, price=3, paid=False),
    (sku="scone", qty=4, price=2, paid=True),
]

paid = sum([o.qty * o.price for o in orders if o.paid])
stdout::writeln(string::from_int(paid))
```

```text output
18
```

That is `SELECT SUM(qty * price) FROM orders WHERE paid`. A field that does not exist is a
compile error, not a runtime `KeyError` or a `NULL`.

<!-- try: Misspell a field | o.qty * o.price => o.quantity * o.price -->

```text error try
quantity
```

## A join

A join is two `for` clauses and an equality between them. The comprehension below says "every
pair of a customer and an order where the ids match". The compiler does not enumerate the
pairs. It sees the equality, keys both sides on it, and plans a hash join.

```python run id=join
import std::io::stdout
import std::string

customers = [
    (id=1, name="ada", city="Lisbon"),
    (id=2, name="bo", city="Oslo"),
]
orders = [
    (id=1, customer=1, total=10),
    (id=2, customer=2, total=4),
    (id=3, customer=1, total=6),
    (id=4, customer=9, total=99),
]

joined = [
    (order=o.id, name=c.name, city=c.city, total=o.total)
    for c in customers
    for o in orders
    if c.id == o.customer
]

for j in joined:
    stdout::writeln(
        "order " + string::from_int(j.order) + ": " + j.name + ", " + j.city + ", "
        + string::from_int(j.total)
    )
```

```text output
order 1: ada, Lisbon, 10
order 3: ada, Lisbon, 6
order 2: bo, Oslo, 4
```

Order 4 names a customer that does not exist, so it has no pair and drops out, as in an inner
join.

Collections are unordered bags, and a `for` loop's iterations run in any order. The three lines
above can come out in any order, and a program cannot depend on the one it sees. That is what
leaves the planner free to pick the join strategy, and to run the join in parallel.

## Lookups are `Option`

A map lookup may miss. The lookup's type is `Option`, so the program has to say what a miss
means before it can use the value. A missing value cannot pass into arithmetic unnoticed, as a
`NULL` can.

```python run
import std::io::stdout
import std::string

prices = map(["latte": 5, "espresso": 3])
cart = [
    (sku="latte", qty=2),
    (sku="scone", qty=1),
    (sku="espresso", qty=3),
]

def line_total(sku: String, qty: Int) => Int:
    match prices[sku]:
        case Option::some(p):
            p * qty
        case Option::none:
            0

total = sum([line_total(c.sku, c.qty) for c in cart])
unpriced = sum([1 for c in cart if prices[c.sku].is_none()])
stdout::writeln(
    "total " + string::from_int(total) + ", unpriced " + string::from_int(unpriced)
)
```

```text output
total 19, unpriced 1
```

<!-- try: Forget the missing case | p * qty\n        case Option::none:\n            0 => p * qty -->

```text error try
Option::none
```

Deleting the `Option::none` arm is refused, and the report names the constructor no arm handles.

## Grouping

`groupby` takes a collection and a key function and gives a map from each key to its group. A
comprehension over that map aggregates each group. This is the join from above, priced from a
map, grouped by city:

```python run
import std::io::stdout
import std::string

customers = [
    (id=1, name="ada", city="Lisbon"),
    (id=2, name="bo", city="Oslo"),
    (id=3, name="cy", city="Lisbon"),
]
orders = [
    (customer=1, sku="latte", qty=2),
    (customer=2, sku="espresso", qty=1),
    (customer=3, sku="latte", qty=1),
    (customer=3, sku="scone", qty=4),
    (customer=9, sku="latte", qty=5),
]
prices = map(["latte": 5, "espresso": 3])

def price(sku: String) => Int:
    prices[sku].unwrap_or(0)

lines = [
    (city=c.city, amount=price(o.sku) * o.qty)
    for c in customers
    for o in orders
    if c.id == o.customer
]

by_city = [
    (city=max([l.city for l in g]), amount=sum([l.amount for l in g]))
    for g in groupby(lines, \l -> l.city)
]
for row in by_city:
    stdout::writeln(row.city + ": " + string::from_int(row.amount))
```

```text output
Lisbon: 15
Oslo: 3
```

`\l -> l.city` is a lambda. Every line of a group has the same city, so `max` over the group's
cities is that city. `price` is an ordinary function called from inside the query. The
function is part of the same program as the query, so the planner sees through the call.

## What is different from SQL

- **The query is typed with the program.** A renamed field breaks every query that reads it, at
  compile time, in the same pass that checks the handlers that call the query.
- **The planner sees the whole program.** It plans a comprehension together with the code around
  it. The same comprehension over a live source is a streaming query ([chapter 2](02-streams.md)),
  and over transactional state it is a consistent read ([chapter 3](03-state.md)).
- **Collections have no order.** There is no `ORDER BY` today. `sum`, `max`, `min` and `groupby`
  run today. `count`, `len` and `avg` are planned, and a count is written
  `sum([1 for x in xs])` until they land.

The language reference for this chapter is
[3.12 Comprehensions](../docs/chl-spec.md#312-comprehensions) and
[7.1 Aggregates](../docs/chl-spec.md#71-aggregates).

Next: [Streams](02-streams.md).
