# Proposed CHL rules for sequencing, time and completion

This document proposes how CHL decides when an effect happens, in what order effects happen, and
when a result that depends on a collection is available. Nothing in it is implemented. Its status
markers have the meanings in
[How to read this document](chl-spec.md#how-to-read-this-document-status-markers), and
[Changes to other documents](#changes-to-other-documents) lists the sections that the rules
replace.

Each topic states its model first and its consequences after it. The model is the set of rules
that define the constructs. A consequence is behavior that follows from those rules, and it names
the rules that it follows from.

## The problem

```python
for order in shop::orders:
    financial_client::authorize(order)
    fulfill(order)
    financial_client::charge(order)
```

Under [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency), these three calls are
unordered, because no data passes between them. The dependency between `authorize` and `charge`
exists only at the bank, so no data dependency in the program can carry it.

Three other rules make order hard to read from the source:

- **Order comes from constructs that the source does not mark.** A write to a `Mut` declared
  outside a loop orders the loop. So does an exception that leaves the body, including one raised
  three calls down ([Ordered loops](chl-spec.md#ordered-loops)). Nothing in the loop's text says
  so.
- **A top-level external call has no defined count.** Program start is an event, so a call at a
  module's top level runs. Nothing says whether it runs once per process, once per deployed version
  or once per restart.
- **A loop can wait forever without saying so.** A loop that continues a `Mut` written by an
  earlier loop over a source that never ends never starts.

## Overview

The proposal adds four mechanisms:

- **Temporality** represents the idea of data or computation that is anchored in time, meaning that
  it depends transitively on an event that comes from outside of the program, such as an element
  from a source. Temporal functions require `Temporal` as a capability. Temporal data implements
  the `Temporal` trait [Open]. Every event **happens before** the computation and data that it
  anchors, and all anchored computation and data **eventually happens**. A computation can be
  anchored by zero or more events. Reading an element that carries events, such as an element of a
  source's stream, creates a `Temporal` context ([Temporal positions](#temporal-positions)).
  Computation that observes or affects the world or that runs transactions can only run in a
  temporal context.
- **Concurrent vs sequential composition depends on the context.** Every context holds a
  `Concurrency` capability, which is `sequential` or `concurrent`. Two statements written one after
  another run sequentially where it is `sequential`, and concurrently where it is `concurrent`
  ([Sequential and concurrent contexts](#sequential-and-concurrent-contexts)).
- **`InOrder`** is a capability that marks a function as meant to be called from a sequential
  context. A function requires it when its callers must order its calls with their other such calls.
  `with concurrency::sequential():` creates one, and `with concurrency::unlimited():` removes it, so
  a concurrent context holds none
  ([Which functions require `InOrder`](#which-functions-require-inorder)).
- **External transactions** run a block of external calls to completion across crashes and reloads,
  and acquire the locks that their calls require. They are deferred to the next reload redesign
  ([External transactions](#external-transactions)).

`with txn::begin():` is the new spelling of `with begin():`, so that every `with` names the module
whose context it sets up. A transaction keeps its meaning. It also sets `sequential` for its body
and requires `Temporal` ([Transactions](#transactions)).

A `with` block changes only the context of its body. It supplies and removes capabilities and sets
`Concurrency`. The order of the statements in its body follows from that context. `Temporal` does
not come from a `with` block. Reading an element that carries events supplies it, as an iteration
of a `for` loop over a source's stream does ([Values carry events](#values-carry-events)).

Ordering and `Temporal` are independent:

| Operation | Context it needs | Requires `InOrder` | Requires `Temporal` |
| --- | --- | --- | --- |
| Writing a `Mut` | Sequential | No | No |
| Observing the world | Either | No | Yes |
| Affecting the world | Either | Depends on the API | Yes |

## Sequential and concurrent contexts

### The context model

#### Juxtaposition

**[Decided]**

- **Every context holds a `Concurrency` capability, which is `sequential` or `concurrent`.** It is
  the context's concurrency configuration. A context is **sequential** where it holds `sequential`,
  and **concurrent** where it holds `concurrent`.
- **Statements written one after another in a block are juxtaposed.** The iterations of a loop and
  the elements of a comprehension are juxtaposed as if they were adjacent statements, one for each
  position of the source.
- **In a sequential context, juxtaposed statements run in written order.** The program behaves as
  if `𝑠₁` ran to its end before `𝑠₂` started. This document writes that composition `𝑠₁ ; 𝑠₂`. The
  table below gives the end of each kind of statement.
- **In a sequential context, a loop's iterations are juxtaposed in its source's position order.**
  [Ordered loops](chl-spec.md#ordered-loops) defines that order for each kind of source: ascending
  index for a list, the key type's order for a set or a map, and arrival order for a source. A
  comprehension's elements follow the same order.
- **In a concurrent context, juxtaposed statements are unordered.** `𝑠₁` and `𝑠₂` run in either
  order, interleaved, or in parallel. This document writes that composition `𝑠₁ | 𝑠₂`.
- **Data dependencies order effects in both contexts.** An effect whose inputs depend on the
  outputs of another effect runs after that effect.
- **`sequential` and `concurrent` define semantics.** The compiler need not keep them at run time.
- **Parallelism is the run's choice in either context.** Running statements in parallel gives a
  result that the context allows. In a sequential context, the run does so only where it proves
  the result the same as in written order.

| Statement | Done when |
| --- | --- |
| An external call that returns a reply | its reply has been saved ([durability.md](durability.md#a-call-made-outside-the-program)) |
| A call to a sink that sends no reply | the sink has released all of its input |
| A `with txn::begin():` block | it has committed |
| A call to a function | every effect it causes is done |
| A loop | every iteration is done; a loop over an unbounded source may never finish |

**[Tentative]** **Only a source whose positions are orderable has a position order.** A
concatenation `a ++ b` has none, and neither does a map whose key type is not `Orderable`. In a
sequential context, a loop over such a source is an error where its body writes a `Mut` declared
outside it or calls the world, because nothing fixes the order of those effects. Where the body does
neither, every order gives the same result, and the loop needs no order. A loop that should run one
iteration at a time in any order is written inside `with concurrency::limit(1):`.
[Ordered loops](chl-spec.md#ordered-loops) already requires `Orderable` where the body writes a
`Mut` declared outside the loop. This rule adds calls to the world.

#### Where `Concurrency` comes from

**[Decided]**

- **The run gives a module's top level `concurrent`.**
- **A function body starts with `sequential`, unless the function requires `Concurrency`.**
- **A function that requires `Concurrency` takes its caller's.** The requirement is always written
  and never inferred, as a trait requirement on a type parameter is
  ([Writing requirements and effects](chl-spec.md#writing-requirements-and-effects)).
- **A `with` block sets `Concurrency` for its body, and supplies and removes capabilities.** It
  changes nothing else in the context.

| Block | `Concurrency` in its body | Supplies to its body | Removes from its body |
| --- | --- | --- | --- |
| `with concurrency::sequential():` | `sequential` | a new `InOrder` | nothing |
| `with concurrency::unlimited():` | `concurrent` | nothing | `InOrder`, `WriteLock(*)`, and writes to `Mut`s declared outside it |
| `with txn::begin():` | `sequential` | `Transaction` | `RunTransaction` |
| `with external::begin():` | `sequential` | a new `InOrder`, and the locks its body requires | nothing |

- **Any other block takes the `Concurrency` of the block around it.** A loop body and the branches
  of an `if` or a `match` take it.

**[Tentative]** **A module whose top level requires `InOrder` is a script.** Its top level is
`sequential`, because where an `InOrder` holds, `Concurrency` is `sequential`. The module states the
requirement. It is not inferred, because it changes the top level's `Concurrency`, as
`requires Concurrency` changes a function body's. A command that runs a script once, such as
`cambra exec` (a placeholder), gives its top level `sequential`, a new `InOrder` and `Temporal`
([Anchors](#anchors)). It refuses a module that does not require `InOrder`. `cambra run` gives a
module's top level `concurrent` and no `InOrder`, so it refuses a script.

#### Which functions require `InOrder`

**[Decided]**

- **`InOrder` is a capability.** `with concurrency::sequential():` and `with external::begin():`
  supply a new one to their bodies. `with concurrency::unlimited():` removes it from its body, and
  `cambra run` supplies none to a module's top level.
- **`requires InOrder` marks a function as meant to be called from a sequential context.** It is
  part of the function's contract, chosen by its author. Neither `AffectWorld` nor `ObserveWorld`
  implies it.
- **`InOrder` is inferred as every requirement is.** A function that calls a function that
  requires `InOrder` requires it too, unless the call is inside a block that supplies one.

**[Open]** — which std APIs require `InOrder`. A proposed policy:

| API | `InOrder` | `Temporal` | Reason |
| --- | --- | --- | --- |
| A write to a file at a path | Yes | Yes | The file's content depends on the order of writes. |
| A sink that writes a feed to a file | No | Through the feed | The feed's positions order its elements. |
| Append to an unordered log | No | Yes | Its lines need no order. |
| A clock reading | No | Yes | It observes the world and affects nothing. |
| A random value from the world | No | Yes | Its entropy comes from outside the program. |
| A pseudo-random value from a seed | No | No | It is a function of its seed and does not require `ObserveWorld`. |
| A cell read or write | No; it requires `Transaction` | Through the transaction | A transaction's body is sequential. |
| A feed contribution | No | No | Contributions commute. |

#### `Mut`s in a concurrent context

**[Decided]**

- **`Mut`s cannot be declared or written to in a concurrent context.** Nested sequential blocks in a
  concurrent block still count as being in a concurrent block, so `Mut`s declared outside of the
  concurrent block cannot be written from sequential blocks nested in it either.
- **A `Mut` parameter requires nothing.** Passing `&x` writes `x` at the call
  ([Discharging requirements and effects](chl-spec.md#discharging-requirements-and-effects)), so
  the rule above applies at the call.
- **`Read(x)` and `Write(x)` stay in signatures.** They say which `Mut`s a function reads and
  writes. Order does not depend on them.

#### Transactions

**[Decided]**

- **`with txn::begin():` is the spelling of `with begin():`.** `txn` names the module that supplies
  `Transaction`, as `concurrency` names the module that sets `Concurrency`.
- **A transaction's body starts with `sequential`.** The cells that a transaction reads and writes
  behave as `Mut`s in its body.
- **A transaction requires `Temporal`.** A cell never supplies it.
- **A transaction does not supply `InOrder`.**

#### Limits on a concurrent context

**[Tentative]** `with concurrency::limit(𝑛):` works just like `unlimited` but it bounds the
statements, loop iterations and comprehension elements in progress at once to the given number. A
function that requires `Concurrency` can read it. It is a concurrency limit, which an external API
can observe. A limit on worker threads would be parallelism, which the run chooses.

```python
for req in server::requests:
    with concurrency::sequential():
        urls = parse_urls(http::get(req.index_url))
        with concurrency::limit(8):
            pages = [http::get(u) for u in urls]   # at most 8 gets at once
        archive::store(pages)                      # after every get is done
```

`with concurrency::limit(1):` is not `with concurrency::sequential():`. It runs one statement at a
time in any order, holds no `InOrder`, and refuses writes to `Mut`s declared outside it.

**[Open]** — whether a concurrent context nested in another draws from the enclosing limit. A limit
on calls to an external API needs it to. With a fixed number of slots, every slot can be held by a
statement that waits for a statement in a nested concurrent context, unless a waiting statement
lends its slot. A limit on the calls to one API counts those calls, not the statements that wait for
them, so it may belong on the API, as a counted lock beside `ReadLock(𝑙)` and `WriteLock(𝑙)`.

**[Open]** — reading the available parallelism. It is parallelism, not concurrency: a program
needs it only to choose a concurrency limit. It changes when a deployment scales or reloads, so
a value computed from it differs between runs. Reading it would observe the world, and require
`ObserveWorld` and `Temporal` as a clock reading does.

#### Two effects in one statement

**[Tentative]** In a sequential context, a statement contains at most one sub-expression that writes
a `Mut` or calls a function that causes `AffectWorld` or requires `ObserveWorld`. If `f` and `g`
both write `&total`, or both call out, `h(f(x), g(x))` is an error, and the two calls are written
as separate statements.

Within a statement, only short-circuit `and` and `or` and conditional expressions order
sub-expressions that have effects. In `k in m.keys() and m[k]! > 0`, the guard establishes that the
lookup is valid.

**[Open]** — whether a statement may hold two calls that can raise and cause nothing else.
[Exceptions](chl-spec.md#exceptions) lets the first one written escape.

### Consequences of the context model

#### A sequential context

**[Decided]** These follow from `;` and from the places that give `sequential`
([The context model](#the-context-model)).

- **Pure statements can be unobservably reordered.** The compiler is free to use dataflow analysis
  to prove which reorderings don't change the result, and apply any such reordering.
- **Calls to the world run in written order.** In a sequential context, a call that causes
  `AffectWorld` or requires `ObserveWorld` starts after its preceding statement finishes. This holds
  regardless of whether the function requires `InOrder`. The compiler cannot prove that another
  order leaves the world in the same state.
- **A function's meaning does not depend on its caller,** unless the function requires
  `Concurrency`. Its body starts with `sequential` wherever it is called.

The opening example orders its calls with a block in the loop body:

```python
for order in shop::orders:
    with concurrency::sequential():
        financial_client::authorize(order)
        fulfill(order)
        financial_client::charge(order)
```

The loop is at the top level, so orders run concurrently. The block makes each order's three calls
run in written order, and makes each order a sequence of its own
([Steps and jobs](#steps-and-jobs)). Without the block, the loop body takes `concurrent` from the
top level. If `authorize` and `charge` require `InOrder`, that is an error, since a concurrent
context holds no `InOrder`. If they do not, the three calls run concurrently. A loop body that calls
one function, such as `handle(order)`, needs no block, because a function body starts with
`sequential`.

#### A concurrent context

**[Decided]** These follow from `|`, from the places that give `concurrent`, and from what
`with concurrency::unlimited():` removes ([The context model](#the-context-model)).

- **A concurrent context holds no `InOrder`.** `cambra run` supplies none to a module's top level,
  and `with concurrency::unlimited():` removes it from its body.
- **`with concurrency::unlimited():` keeps every capability that it does not remove,** such as
  `Transaction`, `Temporal` and `ReadLock(𝑙)`.
- **A call to a function is one statement, whatever its body holds.** The body has a context of its
  own.
- **In a concurrent context, nested loops all run their iterations concurrently,** because a loop
  body takes the `Concurrency` of the block around it.
- **A `Mut` in scope can be read in a concurrent block.** The whole block runs at one point in the
  enclosing sequence, so the `Mut` has one value throughout the block.
- **A `with concurrency::sequential():` inside a concurrent block starts a new sequence.** Its steps
  are ordered with each other and with no step outside it. It restores nothing that
  `with concurrency::unlimited():` removed.

#### What `InOrder` guarantees

**[Decided]** These follow from the places that supply and remove `InOrder`
([Which functions require `InOrder`](#which-functions-require-inorder)).

- **A call to a function that requires `InOrder` is ordered with every other call that holds the
  same `InOrder`.** Every context between the `with concurrency::sequential():` that creates an
  `InOrder` and a call that holds it is sequential, because a concurrent context holds none. So
  each juxtaposition between them runs as `;`. Nesting inside some `with concurrency::sequential():`
  is not enough: a `with concurrency::unlimited():` in between removes the `InOrder`.
- **A requirement for `InOrder` that reaches a concurrent context is an error.**
- **Where an `InOrder` holds, `Concurrency` is `sequential`.** Only the top level,
  `with concurrency::unlimited():` and `with concurrency::limit(𝑛):` give `concurrent`, and none of
  them leaves an `InOrder` in its body. So `requires Concurrency, InOrder` means the same as
  `requires InOrder`, and an author has no reason to write both. The pair appears when a call
  sets a clause variable. A function that requires `Concurrency` and calls a parameter
  `f: (𝐴 => 𝐵 requires 𝑅)` requires `Concurrency, 𝑅`. A call that passes a step for `f` sets `𝑅`
  to `InOrder`. That call runs where `Concurrency` is `sequential`, so the function calls the
  step in order.
- **`InOrder` does not set the order of statements.** A function body is sequential whether or
  not the function requires `InOrder`. An inferred `InOrder` can cause an error at a
  concurrent context, and changes nothing else.

#### Steps and jobs

**[Decided]** These follow from
[Which functions require `InOrder`](#which-functions-require-inorder). A function's signature
records whether its callers have to order it:

- **A step requires `InOrder`.** Its caller calls it where an `InOrder` holds, and the call is
  ordered with the other calls that hold the same `InOrder`.
- **A job does not require `InOrder`.** Where its body calls steps, it calls them inside
  `with concurrency::sequential():`, which creates a new `InOrder` for them. Its author declares
  that callers need not order it against their other effects.

```python
def pay(o: Order):             # a step: requires InOrder, inferred from bank::debit
    bank::authorize(o)
    bank::debit(o)

def purchase(o: Order):        # a job
    with concurrency::sequential():
        pay(o)
        ship(o)
```

Both bodies run in written order. The `with concurrency::sequential():` block decides the contract,
not the order.

In a sequential context, every call to the world is ordered, including a call to a job. In a
concurrent context, calls to jobs run concurrently. Two jobs that interact only through the world,
such as `purchase` and a `send_receipt` written the same way, are ordered only where a sequential
context juxtaposes them.

#### Loops

**[Decided]** These follow from the juxtaposition of a loop's iterations
([Juxtaposition](#juxtaposition)).

- **A loop's iterations run in its source's position order in a sequential context, and
  concurrently in a concurrent one.** A comprehension evaluates its elements in the same way.
- **A loop in a concurrent context writes no `Mut` declared outside it, and its body does not
  require `InOrder`.** Its body takes `concurrent`. Its body also lets no exception escape
  ([Exceptions and loop order](#exceptions-and-loop-order)).
- **A sequential context does not change a loop's result.** The compiler may run the iterations of
  `total += x` in parallel where it proves the result the same.
- **No loop needs a header that sets its order.** `with concurrency::unlimited():` around a loop
  asserts that its iterations need no order, and the compiler checks the assertion, since a
  concurrent context refuses writes to `Mut`s declared outside it. A sequential context runs a
  loop's iterations in order.
- **A std function that requires `Concurrency` and applies a function to each element of a
  collection orders its calls where its caller is sequential,** as a loop does.

**[Tentative]** A group-by gives order within each group of equal keys and none across groups:

```python
for sku -> reqs in groupby(requests, \r -> r.sku):   # SKUs run concurrently
    with concurrency::sequential():
        for r in reqs:                                 # in order within one SKU
            reserve(r)
```

#### Transactions in sequential and concurrent contexts

**[Decided]** These follow from the rules under [Transactions](#transactions).

- **Two transactions juxtaposed in a sequential context commit in written order, and two
  juxtaposed in a concurrent context stay unordered.**
- **A step called inside a transaction takes `InOrder` from the context around the transaction.**
- **A concurrent context inside a transaction writes no cell,** since the transaction's cells behave
  as `Mut`s. Concurrent writers of shared state each run their own transaction inside a concurrent
  context.
- **A configuration lookup reads a cell inside a transaction that some event triggered,** since a
  cell never supplies `Temporal`.

#### Moving code into and out of functions

**[Decided]** These follow from the places that give `sequential` and `concurrent`
([Where `Concurrency` comes from](#where-concurrency-comes-from)).

- **Moving statements from a concurrent context into a function body orders them.** The body starts
  with `sequential`, so their juxtaposition changes from `𝑠₁ | 𝑠₂` to `𝑠₁ ; 𝑠₂`. Each run of
  `𝑠₁ ; 𝑠₂` in which `𝑠₁` finishes is a run that `𝑠₁ | 𝑠₂` allows. The move removes concurrency, and
  the program can produce no result after it that it could not produce before.
- **Where the compiler knows that `𝑠₁` may not finish, the source shows it.** An effect after a
  loop over an unbounded source is an error ([Which waits are errors](#which-waits-are-errors)), and
  a call that may not return is written with `await`
  ([Calls that may not return](#calls-that-may-not-return)).
- **A function that requires `Concurrency` keeps the meaning of the statements moved into it.** Its
  body takes its caller's `Concurrency`, so statements moved out of a concurrent context stay
  concurrent.
- **A concurrent context shows the change.** Statements moved out of a block in a concurrent context
  into one function become one call, which is one statement of the block
  ([A concurrent context](#a-concurrent-context)).
- **Moving statements from a function body into a concurrent context removes their order.** A call
  to a step is then an error, since a concurrent context holds no `InOrder`. Calls to jobs run
  concurrently, which their contracts allow ([Steps and jobs](#steps-and-jobs)).

**[Decided]** The language server's action that extracts a function writes `requires Concurrency`
when the selected statements are in a concurrent context.

## Exceptions

### The exception model

#### Marking a call that can raise

**[Decided]** A call to a function that can raise is written with `try`, as in Swift:

```python
if enabled and try validate(req):
    accept(req)
```

- **A call that can raise and is written without `try` is an error.** The rule covers a call made
  through a callback.
- **`try` is required where the compiler could infer it,** as `&` is required at a borrow.

**[Tentative]** The marker coexists with the `try:` handler block
([Exceptions](chl-spec.md#exceptions)). The token after `try` tells them apart: a `:` opens the
block, and no expression starts with `:`. A call that can raise inside the block is still written
with `try`, as a call in Swift's `do` block is.

#### Exceptions and loop order

**[Decided]** A loop whose body lets an exception escape runs only in a sequential context. In a
concurrent context it is an error, as a loop that writes a `Mut` declared outside it is. A
comprehension whose element lets an exception escape follows the same rule. The rule does not apply
to an exception that the body catches.

### Consequences of the exception model

**[Decided]** These follow from the rules under [The exception model](#the-exception-model).

- **In `enabled and try validate(req)`, `validate` can raise only where `enabled` is true.** The
  exception propagates to the nearest enclosing `except` that matches it.
- **A handler around a loop sees every iteration before the one that raised, and none after it.**

A program that wants every iteration to run and every failure kept calls a std function instead,
here named `try_each` as a placeholder. It applies a function that can raise to each element. It
returns a collection over the same positions that holds each element's result or exception:

```python
outcomes = try_each(orders, charge)    # one result or exception per order
```

Each failure is held at its element's position. Over an unbounded source, the collection is live.

## Temporal positions

### The temporal model

#### Anchors

**[Decided]**

- **An event anchors the computations that it triggers.** A request reaching a source is an
  event, and so is a startup event. An event happens before every computation that it anchors. A
  computation is anchored by zero or more events.
- **An external call, a reading and a transaction require `Temporal`.** `Temporal` holds where at
  least one event anchors the computation.
- **Iterating a collection whose keys carry events discharges `Temporal`.** A source's stream is
  one. A `for` loop over one discharges `Temporal` for its body, and a comprehension over one does
  the same for its element. [Values carry events](#values-carry-events) extends this to every read
  of an element.
- **`Temporal` is separate from `AffectWorld` and from `InOrder`.** No construct discharges
  `AffectWorld` ([Output outside the program](chl-spec.md#output-outside-the-program)).
- **A collection's keys carry events, and a function requires `Temporal`.** These are two
  properties.
  [The `Temporal` trait and capability](#the-temporal-trait-and-capability) gives the mechanism for
  each.
- **No event anchors the top level.** std provides sources of startup events, such as
  `sys::started()` for each start of the run or `sys::version_started()` for each deployed
  version. Both names are placeholders.

**[Tentative]** A module may require `Temporal` at its top level, and running it then has to supply
the capability. A command that runs a script once, such as `cambra exec` (a placeholder), supplies
it. `cambra run`, which starts a program that keeps running, does not.

#### Values carry events

**[Tentative]**

- **A value carries the events that anchor the computation that made it.** A computation is
  anchored by the events of its position's keys and of the values it uses. In a sequential
  context, it is also anchored by the events of the statements before it, because it starts after
  they end.
- **Storing a value in a collection does not anchor the collection.** The collection carries the
  events of the computation that made it, and each of its elements keeps its own events.
- **Reading an element anchors the computation that reads it** with the element's events. A `for`
  loop and a comprehension read every element, a lookup `𝑐[𝑘]` reads one, and an aggregate such as
  `len(𝑐)` reads all of them.
- **A computation that reads elements of several collections is anchored by all of their events.**
  It runs after the last of those events, so the read of an earlier element waits for the later
  one.

**[Open]** — how much of this the type system tracks. `Temporal` asks only whether at least one
event anchors a computation, so no encoding has to say which events. Scheduling and
[Stable values](#stable-values) need the events themselves, and the compiler derives them from
dataflow. Three encodings answer the question for `Temporal`:

1. **Domains only.** The compiler tracks events through domains, as under
   [The `Temporal` trait and capability](#the-temporal-trait-and-capability). A read outside a loop
   anchors nothing, so a call that uses a looked-up value at a position that is not temporal is an
   error.
2. **Within a body.** The checker also records, for each value in a function body, whether it
   carries an event. An element read from a collection whose domain is temporal carries one. The
   value of an expression carries one where one of its operands or arguments does. In a sequential
   context, each statement after an anchored statement is anchored. A call is anchored where its
   position is temporal or one of its arguments carries an event. Signatures do not change, so a
   function that reads an element and returns a value derived from it gives its caller a value that
   carries no event.
3. **In signatures.** A function type also records whether its result carries an event. It is
   inferred as a `causes` clause is, with a variable where the result carries the events of the
   arguments. A function that reads an element then passes the element's events to its caller.

The second is the proposal. It accepts every read within a body and changes no signature. A
function whose caller needs the events of an element takes the element as an argument.

#### Positions are domains

**[Tentative]** [Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program)
defines the position of an evaluation as the run's start at the top level, extended by one
iteration for each loop around the evaluation.
[3.7 Feed operator `<<`](chl-spec.md#37-feed-operator-) holds each contribution of a feed at its
position, so a feed's keys are positions. This document reads a position as a domain. The top
level's position is `()`, and each loop extends the enclosing position with the domain of the
collection it iterates.

Two operations convert between control and data:

- **Iteration turns data into control.** `for x in c` extends the position with a key of the
  domain of `c`.
- **`<<` and comprehension results turn control into data.** They store a value at the current
  position, and that position becomes a key of the collection's domain.

#### The `Temporal` trait and capability

**[Tentative]**

```python
trait Temporal(D)    # every key of D carries at least one event
```

- **A collection `D |=> V` provides time** where `Temporal(D)` holds.
- **The capability `Temporal` is `Temporal` of the current position.** `requires Temporal`, with no
  argument, says that the caller's position must be temporal.

Signatures use forms that the spec already has. A domain is a type parameter, as in
`def both(D, a: D |=> Int, b: D |=> Int)`
([6.3 Direction: collection types](chl-spec.md#63-direction-collection-types-decided)). Trait
requirements and capabilities share one `requires` clause. Requirements are inferred, and writing
one states a contract:

```python
@Builtin
def post(url: String, body: String) -> String requires InOrder, Temporal, ObserveWorld
    causes AffectWorld

def notify_all(D, events: D |=> Event) requires Temporal(D):
    for e in events:           # the position is extended by D, so the body is temporal
        with concurrency::sequential():
            notify(e)
```

The compiler derives the instances from the structure of a domain:

| Domain | `Temporal` |
| --- | --- |
| A source's domain | Yes: std declares the instance for each source |
| A position extension or product `(𝑃, 𝐷)` | If either side is temporal; a key carries the events of both sides |
| A feed's domain, a sum over its sites' positions | If every site's position is temporal |
| A refinement `{𝐷 \| 𝑝}` | If `𝐷` is temporal |
| A group-by's domain, the group keys present in its input | If the input's domain is temporal; a key carries the events of its group's elements |
| `()`, a literal range, a base type such as `String` | No |

**[Open]** — whether the property is a trait. Instances on literal ranges and nominal types may be
hard to keep out, and the compiler can track the property itself instead. The capability, which
signatures show, is the same either way.

#### Declaring a source or a sink

**[Tentative]** Opening a source and binding a sink are allowed at the top level, because neither
happens at a point in time:

- **Opening a source declares a stream.** Each of its elements carries the event that produced it.
- **Binding a sink sends each element of a feed at that element's position.** Each send is anchored
  through data, so the feed's domain must be temporal. A sink bound to a feed fed at the top level
  is an error.

The spec gives opening a source `ObserveWorld` and binding a sink `AffectWorld`
([7.3 Sources](chl-spec.md#73-sources)), the same effects as a reading and a call. **[Open]** —
whether `AffectWorld` and `ObserveWorld` split into a declaration and an occurrence, or the
declarations get a requirement of their own.

#### Stable values

**[Open]** A temporal domain does not give a stable value at each key. In
`[(r, len(reqs)) for r in reqs]` the domain is temporal, but `len(reqs)` changes as requests
arrive. An external call's arguments have to be fixed by the events that anchor it. Either a
transaction pins them, or a rule limits an external call's arguments to values those events fix.
Under [Values carry events](#values-carry-events), `len(reqs)` carries the event of every request,
later ones included. An external call that uses it in the iteration for `r` waits for the end of
`reqs`, and [Which waits are errors](#which-waits-are-errors) rejects that wait. The call waits
until its arguments are fixed, so no separate rule on its arguments is needed. Whether a transaction
may pin a live value instead remains open.

### Consequences of the temporal model

#### When an anchored effect runs

**[Decided]** These follow from the rules under [Anchors](#anchors).

- **An effect runs after every event that anchors it, and once at each position at which it is
  evaluated** ([Positions are domains](#positions-are-domains)).
- **Pure code needs no anchor.** It gives the same result whenever it runs, so the compiler may run
  it early, late or more than once. Time matters only where a value reaches an effect.
- **The top level is not temporal.** A program that acts at startup iterates a source of startup
  events:

```python
for _ in sys::started():
    log::info("started")
```

#### How an anchor travels

**[Tentative]** An anchor travels two ways:

- **Through control.** `for r in server::requests:` anchors everything in its body to the event
  that produced `r`, including calls whose arguments do not mention `r`.
- **Through data.** A feed fed in that body and iterated elsewhere anchors its consumer's body too,
  although the consumer has its own control flow.

```python
run std::http(port="8080", method="POST", path="/buy") as server
out: Feed(_)
for r in server::requests:    # anchored by r's event
    purchase(parse(r))
    out << tag(r)             # out holds this contribution at r's position
for x in out:                 # anchored: every key of out carries an r's event
    notify(x)                 # once per x, so once per r
```

A literal collection carries no events. Iterating one in an anchored body multiplies the positions
without adding events, and iterating one at the top level anchors nothing:

```python
for r in server::requests:
    for u in urls:
        http::get(u)          # once per (r, u), after r's event
```

#### What the `Temporal` instances give

**[Tentative]** These follow from the instances under
[The `Temporal` trait and capability](#the-temporal-trait-and-capability). The rules reject these
calls:

```python
purchase(fixed_order)          # error: purchase requires Temporal; position () is not temporal
for u in ["a", "b"]:           # position 0..2: not temporal
    with concurrency::sequential():
        http::post(u, "")      # error
```

If `out` in the example under [How an anchor travels](#how-an-anchor-travels) were also fed at the
top level, one of its sites would have the position `()`. The feed's domain would then not be
temporal, and the error would appear at `notify`.

A function that preserves its argument's domain preserves the anchor, and its signature never
mentions `Temporal`:

```python
def tagged(D, xs: D |=> T) -> D |=> (T, Tag): ...
```

`tagged(server::requests)` returns a collection over the source's domain, so iterating the result
is anchored. An aggregate reads every element of its input, so its result carries all of their
events, and a call that uses it runs after the last of them
([Values carry events](#values-carry-events)). Over an unbounded input there is no last event, and
[Which waits are errors](#which-waits-are-errors) rejects the call.

## Completion

### The completion model

**[Tentative]** Track whether a collection is bounded and what input a result needs to become
available. A collection is **bounded** when the compiler knows that it ends, and **unbounded** when
it may stay open for as long as the program runs. An input limited to one element can stay silent
forever. Membership can establish presence on the first match in an unbounded collection. Absence
is known once every position that could contain a match is final.

#### Which waits are errors

**[Tentative]**

- **A live result needs the end of its own input.** Reject a per-request reply that reads `total`
  after the credit loop, even if the replying loop iterates the same requests. A reply from inside
  the credit loop can use the running total. A transaction can read a cell's snapshot while writers
  are live. Reject `await_final(cell)` in the reply's dependencies if a writer of that cell stays
  live for the service's lifetime. Report the read and the writer.
- **A consumer needs an entire live collection.** At the sum in a balance reply, report "This reply
  needs all deposits. The deposit endpoint remains open while serving requests." A filtered sum can
  settle earlier under
  [Completing a group in an unbounded collection](#completing-a-group-in-an-unbounded-collection). A
  transaction that stores a whole collection has the same completion requirement as any other
  consumer of its final value.
- **An effect follows a loop that never ends.** In a sequential context, an effect written after a
  loop over an unbounded source never runs. Report the effect and the loop.
- **Completion depends on itself.** Reject a write whose input requires its own writer to finish,
  even over a finite source. For example, suppose `a` is a cell and `b` is seeded with
  `await_final(a)`. If a writer of `a` needs `b`, report the dependency from the write through the
  seed and back to the writer. Apply the check only where the value is demanded. A skipped operand
  of `and` or `or` introduces no wait.

A batch command can wait for EOF on standard input to print a total. Its result is available if EOF
arrives, and the call that waits is written with `await`
([Calls that may not return](#calls-that-may-not-return)). **[Open]** — for waits whose completion
the compiler cannot establish, whether `await` is enough, or whether an interface that promises a
result, such as a reply, requires proof that the wait ends.

**[Open]** A generic batch function could declare `requires Completes(xs)`. A caller would have to
establish that `xs` reaches completion under its input assumptions. A limit on the number of
elements alone would not discharge it. The requirement could first be inferred, and gain a spelling
if callers need to state it in a public contract.

#### Calls that may not return

**[Tentative]**

- **A function's signature records whether a call to it may not return.** A call **may not
  return** when the function's body, given the call's arguments, waits on an unbounded collection
  or holds another call that may not return. A loop over an unbounded collection waits on it, as do
  a consumer of the whole collection, such as `sum`, and a membership test on it. The compiler
  infers the property, as it infers requirements, and checks a signature that states it against the
  body.
- **A call that may not return is written with `await`.** `await` marks a point where the
  statements that wait for the call can wait forever, as `try` marks a point where control can
  leave ([Marking a call that can raise](#marking-a-call-that-can-raise)). A call without it is an
  error.

```python
def deploy(build):
    cluster::start(build)
    await check_ready(build)     # waits for a ready report, which may never arrive
    traffic::shift(build)
```

`deploy` holds a call that may not return, so a call to it is written `await deploy(build)`.

**[Open]** — how a signature states the property for a generic function, such as `sum`, whose
calls may not return only where an argument is unbounded. `requires Completes(xs)`, under
[Which waits are errors](#which-waits-are-errors), is one form.

**[Open]** — whether an external call may not return, since its reply can fail to arrive. It
depends on whether every external call takes a deadline ([Open questions](#open-questions)).

**[Open]** — whether an effect written after `await` on a call whose body loops over an unbounded
source is an error, as an effect written after the loop itself is.

### Consequences of the completion model

#### Two loops writing the same variable

**[Tentative]** Reject a second loop that continues the history of a `Mut` written by a first loop
over an unbounded source. All writes in the first loop precede the first write in the second, even
when both loops receive the same requests. This is a case of the effect rule under
[Which waits are errors](#which-waits-are-errors): the second loop's writes follow a loop over an
unbounded source.

```python
with concurrency::sequential():
    total := 0
    for req in requests:
        total += req.credit
    for req in requests:
        total -= req.debit
```

At `total -= req.debit`, report "This update needs the final value of `total` from the first loop
over `requests`, which can stay open." Point to that loop. A helper that writes `&total` has the
same dependency. A completed first batch can seed a live second loop. Two live loops with
independent accumulators can both advance.

A cell (`Mut(Int, Txn)`) admits both writers when each update is inside `with txn::begin():`. Each
transaction reads the value at its commit position. Either loop can commit while the other is still
receiving requests. To require each credit followed by its own debit in request order, put both
updates in one loop.

#### Completing a group in an unbounded collection

**[Tentative]** Infer from filters which inputs can contribute to a requested group, including
filters inside a helper. This applies the rule for absence under
[The completion model](#the-completion-model) to a group. A ledger importer assigns each finite
batch a receipt day at intake and preserves that day on retry. The ledger accepts a posting until
two days after its posting day, inclusive.

```python
def admitted(batches):
    [p for b in batches for p in b.postings if b.received_day <= p.day + 2]

def daily_total(batches, account, day):
    sum([p.amount for p in admitted(batches) if p.account == account and p.day == day])
```

For day 4, the filter gives `b.received_day <= 6`. Batches can run in any order, so a day-6 batch
can contribute after a day-7 batch has been processed. The sum settles once two conditions hold:
every importer that can supply the account has finished supplying batches through day 6, and the
sum includes every qualifying posting from those batches. At that point an empty group sums to
zero. Grouping by `(account, day)` gives each present group the same completion condition while new
groups can still appear.

An importer can leave receipt day 6 open indefinitely. A caller may require a guaranteed reply
where the checker cannot establish progress from the adjustments importer. The checker then reports
"This day-4 total waits for adjustments to finish supplying batches through receipt day 6."

## External transactions

**[Decided]** The direction below. Its design in detail and its implementation are deferred until
reloads need it.

### The external transaction model

- **An external transaction is a block of external calls that runs to its end.** It is neither
  retried nor rolled back. After a crash, the run continues it. During a reload, the old version
  finishes the blocks it has started, and computations that new events anchor run on the new
  version.
- **It sets `sequential` for its body and supplies a new `InOrder`.**
- **Locks are capabilities.** `WriteLock(𝑙)` gives exclusive use of the lock `𝑙`, and the
  dedicated capability `ReadLock(𝑙)` gives shared use. A function that needs exclusion requires
  the capability, as a function that reads a transactional variable requires `ReadTxn(x)`. Both
  names are placeholders.
- **A lock is named by a path, as a transactional variable is.** The tops apply as they do for
  cells: `WriteLock(*)` covers every lock, and `WriteLock(inv::*)` every lock of the run `inv`
  ([6.9 Capabilities](chl-spec.md#69-capabilities)).
- **A lock is not a parameter of `AffectWorld` or `ObserveWorld`.**
- **`with external::begin():` acquires its locks automatically.** It infers the locks that its
  body requires, as a transaction infers its footprint. It acquires all of them, in a fixed order,
  before the block starts, and holds them until the block ends.
- **Readers share and writers exclude.** Blocks that hold `ReadLock(𝑙)` run at the same time. A
  block that holds `WriteLock(𝑙)` excludes every other block that holds either capability for `𝑙`.
  For the same reason, `with concurrency::unlimited():` keeps `ReadLock(𝑙)` in its body and removes
  `WriteLock(𝑙)` ([Where `Concurrency` comes from](#where-concurrency-comes-from)).

The working name is external transaction, and the working spelling is `with external::begin():`.
"Critical section" means a mutex to some readers and uninterruptible code to others.

**[Open]** — how a program declares a lock, and whether a resource outside the program, such as a
lock file that another tool reads, can back one.

### Consequences of the external transaction model

These follow from the rules under [The external transaction model](#the-external-transaction-model).

- **An external transaction is not a `with txn::begin():` transaction,** since it is neither
  retried nor rolled back.
- **It is the unit that a reload does not split.**
- **Acquiring its locks cannot deadlock.** Acquiring every lock first, in a fixed order, is
  conservative two-phase locking.
- **A block whose body requires no lock excludes no other block,** so concurrency is unchanged.
  Each iteration of a loop runs its own block.

```python
def update_config(req) requires WriteLock(config_lock):
    cfg = fs::read(config_path)
    fs::write(config_path, apply(cfg, req))

for req in server::requests:
    with external::begin():      # acquires WriteLock(config_lock) before it starts
        update_config(req)
    audit::record(req)           # outside the block, so it holds no lock
```

Two requests run their read and write of the configuration one at a time, so no update is lost.

## Changes to other documents

- [Collections are unordered](chl-spec.md#collections-are-unordered) and
  [Ordered loops](chl-spec.md#ordered-loops): an ordered loop occurs only in a sequential context.
  A loop whose body lets an exception escape is an error in a concurrent context. No loop has a
  header that sets its order.
- [Evaluation order is unspecified](chl-spec.md#evaluation-order-is-unspecified) and
  [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency): program start is not an
  event. Juxtaposed statements run in written order in a sequential context and concurrently in a
  concurrent one, and a module's top level is concurrent. A sequential context also orders effects
  that share no data. Within a statement, one sub-expression at most has an effect that a sequential
  context orders.
- [Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program): a reading
  requires `Temporal`, so the top-level `t = time::now()` example is an error.
- [Output outside the program](chl-spec.md#output-outside-the-program) and
  [7.3 Sources](chl-spec.md#73-sources): opening a source and binding a sink are declarations, and
  require no `Temporal`.
- [Exceptions](chl-spec.md#exceptions): a call that can raise is written with `try`.
- [8.2 Transactions](chl-spec.md#82-transactions-with-begin): `with begin():` is spelled
  `with txn::begin():`, sets `sequential` for its body and requires `Temporal`. Its body may hold
  `with concurrency::sequential():` and `with concurrency::unlimited():` blocks, which the rule
  against a nested `with` does not cover. Every `with begin():` in the spec, the design docs and the
  programs becomes `with txn::begin():`.
- [Surface language](../src/ccl/design/mutability.md#surface-language) in the mutability design,
  whose design commitment says that transactional mutability is unordered: two transactions
  juxtaposed in a sequential context commit in written order.
- [Collections are unordered](design.md#collections-are-unordered) in the design overview: data
  dependencies no longer order iterations.
- [Mutability, time, and transactions](design.md#mutability-time-and-transactions) calls the model
  of state "temporal functional mutation". A `Mut`'s domain is sequential and not temporal in this
  document's sense, so the phrase needs rewording.

## Open questions

1. **Spelling.** The blocks keep `with`, and `concurrency`, `txn` and `external` are modules. The
   name `begin` is open.
2. **Running a module.** How a module states `requires InOrder`, which commands supply `Temporal`,
   and the name of the command that runs a script.
3. **The std audit.** Which std APIs require `InOrder`, starting from the table under
   [Which functions require `InOrder`](#which-functions-require-inorder).
4. **The mechanism for `Temporal`.** A trait on domains or a property that the compiler tracks,
   and where the checker records the events that values carry
   ([Values carry events](#values-carry-events)).
5. **The name `Temporal`.** Temporal is also the name of a durable-execution product, so a reader
   may take `requires Temporal` for an integration with it. "Time-anchored" was also proposed.
6. **Boxed collections.** `List`, `Collection` and boxed values put their domain in a sum witness.
   Boxing a source's collection keeps its anchor only if a witness kind can carry a trait instance.
7. **Inference of source domains.** Whether inference keeps a source's domain through derived
   collections, and tells an aggregate from a result over the same domain, has not been checked.
8. **Deadlines.** A reply that never arrives holds a sequential block, and the reply to the request
   that started it, open without limit. Whether every external call takes a deadline is open.
9. **Limits on concurrent contexts.** Whether a nested concurrent context draws from the enclosing
   limit, and whether a program can read the available parallelism
   ([Limits on a concurrent context](#limits-on-a-concurrent-context)).
10. **Calls that may not return.** How a signature states the property, and whether the keyword
    is `await`. `await_final(x)` is a call that may not return where a writer of `x` stays live, so
    the two spellings overlap ([Calls that may not return](#calls-that-may-not-return)).

## Prior art

- **C's as-if rule.** An implementation may reorder anything except volatile accesses and I/O. A
  sequential context applies the same rule within its block.
- **Haskell's `IO`.** `IO` both decides that an effect happens and orders it. `Temporal` does the
  first and a sequential context the second.
- **Programmable semicolons.** Haskell's `do` notation gives juxtaposition the meaning of the monad
  in scope, as `Concurrency` gives it the meaning that the context holds. Haxl (Marlow et al., ICFP
  2014) runs the independent statements of a `do` block concurrently through `Applicative`.
- **Process calculi.** CSP and CCS call `𝑃 | 𝑄` parallel composition, although it means
  interleaving. This document keeps the notation `|` for concurrent composition.
- **Concurrent separation logic.** Its rule for parallel composition splits the resources between
  the two threads. `with concurrency::unlimited():` keeps only what the statements in its block can
  share.
- **Rust's `Sync`.** A scoped thread cannot borrow state whose type is not `Sync`, as a concurrent
  context holds no `InOrder`.
- **Kotlin's `CoroutineContext`.** `withContext` merges elements into the context of its block.
  Its `limitedParallelism(n)` limits a dispatcher's threads, which is parallelism.
- **Go's `errgroup`.** `Group.SetLimit(n)` limits the goroutines active in a group, a concurrency
  limit, as `concurrency::limit(𝑛)` does.
- **Haskell's `par` and `Control.Concurrent`.** `par` is deterministic parallelism, which never
  changes a result, as the run's parallelism in a sequential context does not. `Control.Concurrent`
  gives concurrency, which a concurrent context sets. Marlow's *Parallel and Concurrent Programming
  in Haskell* draws the same line.
- **Swift's `try` and `await`.** Swift requires `try` before each call that can throw, and `await`
  before each call that can suspend. Every point where control can leave a function, and every
  point where it can wait, is marked in its source.
- **Koka's `div` effect.** Koka gives a function that may not terminate the effect `div` in its
  type, and infers it.
- **FRP.** reactive-banana's `reactimate` attaches effects only to an `Event`. A temporal collection
  plays the role of an event.
- **Clock calculus.** Lustre and Lucid Synchrone type each stream with a clock, which propagates
  through data and through activation. `Temporal` propagates the same two ways, with a yes or no in
  place of a clock.
- **Timely dataflow.** An operator that receives a message at time 𝑡 holds a capability for 𝑡, and
  may emit output at 𝑡 only while it holds it.
- **Lock inference.** Autolocker (McCloskey et al., POPL 2006) infers the locks an atomic section
  needs from the locations it touches, as `with external::begin():` does.
