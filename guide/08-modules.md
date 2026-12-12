# 8. Modules

**Replaces:** service boundaries. The network call between two services, the client library
that wraps it, and the interface definition both sides are generated from.

Teams split a backend into services to get boundaries: private state, a defined interface, and
independent ownership. The cost is that every call across a boundary becomes a network request,
with a serialization format, a timeout, a retry policy and a partial-failure mode. A transaction
cannot span the boundary at all.

A Cambra module is a file. It gives the same boundaries, and the compiler still sees across
them.

## A library module

A module with no state is imported. `pub` exports a member, and everything else is private to
the file.

```python check name=money.cambra group=checkout
import std::string

pub type Cents = {Int where _ >= 0}

pub def with_tax(c: Cents, pct: {Int where 0 <= _ and _ <= 100}) => Int:
    c.extract() + c.extract() * pct // 100

def two_digits(n: Int) => String:
    "0" + string::from_int(n) if n < 10 else string::from_int(n)

pub def format(c: Int) => String:
    string::from_int(c // 100) + "." + two_digits(c - c // 100 * 100)
```

```text output
module money
pub type Cents = {Int where _ >= 0}
pub with_tax: (Cents, {Int where 0 <= _ and _ <= 100}) => Int
pub format: Int => String
```

That output is the module's interface, as `cambra check money.cambra` prints it. The
refinements are part of it: an importer that passes a tax rate of 150 gets a compile error in
its own file.

```python run name=main.cambra group=checkout root
import std::io::stdout
import money

basket = [money::Cents::new(450), money::Cents::new(305)]
total = sum([money::with_tax(c, 20) for c in basket])
stdout::writeln(money::format(total))
```

```text output
9.06
```

<!-- try: Call a private function | money::format(total) => money::two_digits(total) -->

```text error try
`two_digits` is private to module `money`
```

## A module with state

A module that declares a cell holds state, so it is run. Each `run` statement is a separate
instance with its own arguments and its own state. `param` declares what a run passes in.

```python check name=till.cambra group=stores
param tax_pct: {Int where 0 <= _ and _ <= 100}

takings: Cell(Int) := 0

pub def ring_up(cents: Int):
    takings += cents + cents * tax_pct // 100

pub def closing() => Int:
    await_final(takings)
```

```text output
module till
param tax_pct: {Int where 0 <= _ and _ <= 100}
pub ring_up: Int => {} requires Transaction, ReadCell(Module::*) causes WriteCell(Module::*)
pub closing: () => Int
run, since its top level causes `WriteCell(takings)`
```

A cell is never `pub`. Other modules reach `takings` only through `ring_up` and `closing`, and
the interface says what each one does to it.

```python run name=main.cambra group=stores root
import std::io::stdout
import std::string

run till(tax_pct=20) as lisbon
run till(tax_pct=0) as portland

for cents in [450, 305]:
    with begin():
        lisbon::ring_up(cents)
        portland::ring_up(cents)

stdout::writeln(
    "lisbon " + string::from_int(lisbon::closing()) + ", portland "
    + string::from_int(portland::closing())
)
```

```text output
lisbon 906, portland 755
```

The loop body is one transaction that writes state in two modules. Across two services that is
a distributed transaction, or a saga with compensating actions. Here it is a block, and it is
atomic because both writes commit in it.

The parameter's refinement is checked where the module is run:

<!-- try: Run a till at 150% tax | till(tax_pct=20) => till(tax_pct=150) -->

```text error try
{Int where 0 <= _ and _ <= 100}
```

## A service as a module

A module can serve routes. Running it twice gives two services in one process, each with its own
route and its own count.

```python serve name=visits.cambra group=sites
import std::http
import std::string

const param path: String
param site: String

visits: Cell(Int) := 0

run std::http::serve(
    port="8080", method="POST", path=path,
) as visit_route

replies: Feed(http::Response)
for req in visit_route::requests:
    n = with begin():
        visits += 1
        visits
    replies << http::ok_text(site + " visit " + string::from_int(n))
visit_route::respond(replies)
```

```python serve name=main.cambra group=sites root
run visits(path="/blog", site="blog") as blog
run visits(path="/shop", site="shop") as shop
```

```text session
> POST /blog
blog visit 1
> POST /blog
blog visit 2
> POST /shop
shop visit 1
```

A route's path is fixed before the program runs, so `path` is a `const param`, and its argument
must be a constant. Two runs that claim one route are refused at compile time.

## What a boundary costs

A module boundary is checked by the compiler and erased by it. A call across it is a function
call. The planner optimizes across it, a transaction spans it, and a capability bound
([chapter 6](06-capabilities.md)) holds across it. What the boundary keeps is what teams wanted
from services: private state, a stated interface, and a unit of ownership.

The language reference is [9. Modules](../docs/chl-spec.md#9-modules).

Next: [What comes next](09-future.md).
