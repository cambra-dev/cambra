# Proposed CHL rules for sequencing, time and termination

This document proposes rules for three questions. When does an effect happen? In what order do
effects happen? Which computations may not end? Nothing in this document is implemented.

The status markers have the meanings in
[How to read this document](chl-spec.md#how-to-read-this-document-status-markers).
[Changes to other documents](#changes-to-other-documents) lists the sections that these rules
replace.

Each topic states its model first and its consequences after it. The model is the set of rules that
define the constructs. A consequence is behavior that follows from those rules. Each consequence
names the rules that it follows from.

## The problem

```python
for order in shop::orders:
    financial_client::authorize(order)
    fulfill(order)
    financial_client::charge(order)
```

Under [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency), these three calls are
unordered, because no data passes between them. `charge` depends on `authorize`, but only at the
bank. No data dependency in the program carries that dependency.

Three other rules make order hard to see in the program text:

- **Constructs that the program text does not mark can order a loop.** A write to a `Mut` declared
  outside a loop orders the loop. An exception that leaves the body also orders the loop, even when
  it is raised three calls down. The loop's text shows neither. See
  [Ordered loops](chl-spec.md#ordered-loops).
- **A top-level external call runs an unknown number of times.** Program start is an event, so a
  call at a module's top level runs. Nothing says whether it runs once per process, once per
  deployed version or once per restart.
- **A loop can wait forever without saying so.** Suppose a first loop writes a `Mut` and iterates a
  source that never ends. A second loop that continues the same `Mut` never starts.

## Overview

The proposal adds six mechanisms:

- **A computation waits only for the parts of values that it uses.** A value becomes available in
  parts, such as the elements of a collection, and different parts become available at different
  times. So a computation can use one element of a feed before the others arrive. In a sequential
  context, a statement also waits for the effects of the statement before it. Temporality and
  termination are both defined on these waits. See [Waits](#waits).
- **Temporality anchors data and computation in time.** A computation or a part of a value is
  anchored when it waits, directly or through other computations, for an event from outside the
  program. The arrival of an element at a source is such an event, and so is the end of a source's
  stream. Every event **happens before** the data and computation that it anchors. A computation can
  be anchored by zero or more events. A function that must run anchored requires the capability
  `Temporal`. `Temporal(𝐷)` holds for a domain when events anchor all of its keys. Temporality
  propagates from anchored data to every computation that uses it. Every element of a source's
  stream is anchored. So a computation that uses such an element runs in a temporal context. An
  external call, a reading and a transaction run only in a temporal context. Opening a source and
  binding a sink are declarations, and need none. See [Temporal positions](#temporal-positions).
- **The context decides how statements compose.** Every context holds a `Concurrency` capability.
  Its value is `sequential` or `concurrent`. Two statements written one after another run in written
  order where the value is `sequential`. They run concurrently where the value is `concurrent`. See
  [Sequential and concurrent contexts](#sequential-and-concurrent-contexts).
- **`InOrder` marks a function whose calls its callers must order.** A function requires `InOrder`
  when the order of its calls matters to its callers. `with concurrency::sequential():` creates an
  `InOrder`. `with concurrency::unlimited():` removes it. A concurrent context holds no `InOrder`.
  See [Which functions require `InOrder`](#which-functions-require-inorder).
- **`await` makes a wait on something that may not end explicit.** `await 𝑒` waits until `𝑒` has
  ended and all of its value is available. A computation that causes an effect waits for something
  that may not end only through an `await`. The `await` goes on the use of a value that may never
  be available, or on a statement before the use. Where a statement waits for one before it that
  may not end, the `await` goes on the statement before it. A loop over a source that never ends is
  such a statement. A deadline stops a block that has not ended by a given time. See
  [Termination](#termination).
- **An external transaction runs a block of external calls to its end.** The block runs to its end
  across crashes and reloads. It acquires the locks that its calls require. The design is deferred
  to the next reload redesign. See [External transactions](#external-transactions).

`with txn::begin():` is the new spelling of `with begin():`. With it, every `with` names the module
that sets up its context. A transaction keeps its meaning. It also sets `sequential` for its body
and requires `Temporal`. See [Transactions](#transactions).

A `with` block changes only the context of its body. It sets `Concurrency`, and it supplies and
removes capabilities. The order of the statements in the body follows from that context. No `with`
block supplies `Temporal`. Using an anchored element supplies `Temporal`, because the element's
temporality propagates to the computation that uses it. For example, each iteration of a `for` loop
over a source's stream uses one element. See [Temporality propagates](#temporality-propagates).

Ordering and `Temporal` are independent:

| Operation | Context it needs | Requires `InOrder` | Requires `Temporal` |
| --- | --- | --- | --- |
| Writing a `Mut` | Sequential | No | No |
| A reading | Either | No | Yes |
| An external call | Either | Depends on the API | Yes |

## Sequential and concurrent contexts

### The context model

#### Juxtaposition

**[Decided]**

- **Every context holds a `Concurrency` capability.** Its value is `sequential` or `concurrent`. A
  context is **sequential** where the value is `sequential`. A context is **concurrent** where the
  value is `concurrent`.
- **Statements written one after another in a block are juxtaposed.** The iterations of a loop are
  juxtaposed in the same way, one for each position of the source. The elements of a comprehension
  are juxtaposed in the same way too.
- **In a sequential context, juxtaposed statements run in written order.** The program behaves as if
  `𝑠₁` ended before `𝑠₂` started. This document writes that composition `𝑠₁ ; 𝑠₂`. The table below
  says when each kind of statement ends.
- **In a sequential context, a loop's iterations run in the position order of its source.**
  [Ordered loops](chl-spec.md#ordered-loops) defines that order for each kind of source. A list uses
  ascending index. A set or a map uses the order of its key type. A source uses arrival order. A
  comprehension's elements use the same order.
- **In a concurrent context, juxtaposed statements are unordered.** `𝑠₁` and `𝑠₂` run in either
  order, interleaved or in parallel. This document writes that composition `𝑠₁ | 𝑠₂`.
- **Data dependencies order effects in both contexts.** An effect whose inputs depend on the outputs
  of another effect runs after that effect.
- **`sequential` and `concurrent` define semantics.** The compiler need not keep them at run time.
- **The run chooses parallelism in either context.** A parallel run must give a result that the
  context allows. In a sequential context, the run executes statements in parallel only where it
  proves that the result is the same as in written order.

| Statement | Ends when |
| --- | --- |
| An external call that returns a reply | its reply has been saved ([durability.md](durability.md#a-call-made-outside-the-program)); without a timeout, the reply may never arrive ([Termination](#termination)) |
| A call to a sink that sends no reply | the sink has released all of its input |
| A `with txn::begin():` block | it has committed; its body must end ([Which waits are errors](#which-waits-are-errors)) |
| A call to a function | every effect that it causes has ended; its result need not be available |
| A loop | every iteration has ended; a loop over an unbounded source may not end ([Termination](#termination)) |
| A statement that holds `await 𝑒` | also, `𝑒` has ended and every part of its value is available ([Marking what may not end](#marking-what-may-not-end)) |

**[Tentative]** **Only a source whose positions are orderable has a position order.** A
concatenation `a ++ b` has no position order. A map whose key type is not `Orderable` has none
either. In a sequential context, a loop over such a source is an error if its body writes a `Mut`
declared outside the loop. It is also an error if its body calls the world. Nothing fixes the order
of those effects. If the body does neither, every order gives the same result, and the loop needs no
order. To run one iteration at a time in any order, write the loop inside
`with concurrency::limit(1):`. [Ordered loops](chl-spec.md#ordered-loops) already requires
`Orderable` where the body writes a `Mut` declared outside the loop. This rule adds calls to the
world.

#### Where `Concurrency` comes from

**[Decided]**

- **A module's top level is concurrent.**
- **A function body starts with `sequential`.**
- **A function that requires `Concurrency` takes its caller's value in a `with` block.** The
  requirement is always written. It is never inferred. A trait requirement on a type parameter
  follows the same rule, except `Temporal(𝐷)`, which the compiler infers. See
  [Writing requirements and effects](chl-spec.md#writing-requirements-and-effects) and
  [How the compiler checks `Temporal`](#how-the-compiler-checks-temporal).
- **A `with` block sets `Concurrency` for its body.** It also supplies and removes capabilities. It
  changes nothing else in the context.

| Block | `Concurrency` in its body | Supplies to its body | Removes from its body |
| --- | --- | --- | --- |
| `with concurrency::sequential():` | `sequential` | a new `InOrder` | nothing |
| `with concurrency::unlimited():` | `concurrent` | nothing | `InOrder`, `WriteLock(*)`, and writes to `Mut`s declared outside it |
| `with txn::begin():` | `sequential` | `Transaction` and a new `InOrder` | `RunTransaction` |
| `with external::begin():` | `sequential` | a new `InOrder`, and the locks its body requires | `RunExternalTransaction` |
| `with 𝑐:`, where the function `requires 𝑐: Concurrency` | the caller's value | nothing | nothing |

- **Every other block takes the `Concurrency` of the block around it, except a `try:` block.** Loop
  bodies take it. The branches of an `if` or a `match` take it too.

**[Tentative]** **A function that requires `Concurrency` names the capability and sets it with a
`with` block.** It writes `requires 𝑐: Concurrency`. A `with 𝑐:` block in its body sets the
caller's value for that block's body. The rest of the body is sequential, as in any function body.
So a reader sees in the body, not only in the signature, where the body takes its caller's
`Concurrency`:

```python
def each(xs, f) requires c: Concurrency:
    with c:
        for x in xs:          # concurrent where the caller is concurrent
            f(x)
```

**[Tentative]** **The body of a `with 𝑐:` block must be valid under both values of `𝑐`.** The
compiler checks it once where `𝑐` is `sequential` and once where `𝑐` is `concurrent`. So the block
refuses what a concurrent context refuses, even where every caller is sequential:

- an exception that escapes a statement;
- a requirement for `InOrder`;
- a write to a `Mut` declared outside the block.

The rules cover a call through a parameter too. So `each`'s parameter `f` takes only a function that
does not raise, does not write a `Mut` declared outside the block, and does not require `InOrder`.
The bound is part of `each`'s type, as an `except` on the clause variables of `f`'s type. See
[Kinds and bounds](chl-spec.md#kinds-and-bounds). A call to `each` that passes a step or a function
that can raise is an error at the call.

**[Open]** — checking some of these rules at each call instead. A call fixes `𝑐`. A `with 𝑐:` block
could then call a step through a parameter, or let a parameter's exception escape, at each call
where `𝑐` is `sequential`. The rule above stays until programs show that it is too restrictive.

**[Decided]** **A `try:` block sets `sequential` for its body and its `except` handlers, and
supplies a new `InOrder` to them.** The body and the handlers share that `InOrder`. So the
statements and loop iterations in its body run in written order in every context, and an exception
stops the ones after it. A handler around a loop sees every iteration before the one that raised,
and none after it, even where the `try:` block is in a concurrent context. A step can be called in
the block in a concurrent context:

```python
for e in events:              # concurrent
    try:
        try step1(e)          # step1 and step2 require InOrder
        try step2(e)
    except Failed:
        handle(e)
```

So a function that calls its steps only inside `try:` blocks is a job, as one that calls them inside
`with concurrency::sequential():` is. Two `try:` blocks in a concurrent context each supply their
own `InOrder`, so the steps in one are not ordered with the steps in the other.

#### Which functions require `InOrder`

**[Decided]**

- **`InOrder` is a capability.** `with concurrency::sequential():` supplies a new `InOrder` to its
  body. `with txn::begin():` and `with external::begin():` also supply a new `InOrder` to their
  bodies. A `try:` block supplies a new `InOrder` to its body and its handlers.
  `with concurrency::unlimited():` removes `InOrder` from its body. A module's top level holds no
  `InOrder`.
- **`requires InOrder` marks a function as meant to be called from a sequential context.** It is
  part of the function's contract. The function's author chooses it. Neither `AffectWorld` nor
  `ObserveWorld` implies it.
- **`InOrder` is inferred like every requirement.** A function that calls a function that requires
  `InOrder` also requires `InOrder`. The exception is a call inside a block that supplies an
  `InOrder`.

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

- **A concurrent context cannot declare or write a `Mut`.** A sequential block nested in a
  concurrent block is still inside the concurrent block. So it cannot write a `Mut` declared outside
  the concurrent block. A cell, `Cell(𝑉, 𝑅)`, is not a `Mut`
  ([Cells](../src/ccl/design/mutability-model.md#cells)), so this rule does not cover it.
- **A `Mut` parameter requires nothing.** Passing `&x` writes `x` at the call. So the rule above
  applies at the call. See
  [Discharging requirements and effects](chl-spec.md#discharging-requirements-and-effects).
- **`Read(x)` and `Write(x)` stay in signatures.** They say which `Mut`s a function reads and
  writes. Order does not depend on them.

#### Transactions

**[Decided]**

- **`with txn::begin():` is the new spelling of `with begin():`.** `txn` names the module that
  supplies `Transaction`. In the same way, `concurrency` names the module that sets `Concurrency`.
- **A transaction's body starts with `sequential`.** In the body, the cells that the transaction
  reads and writes behave as `Mut`s.
- **A transaction requires `Temporal`.** A cell never supplies `Temporal`.
- **A transaction supplies a new `InOrder` to its body.** The body runs its steps in written order.
  A transaction is atomic, and it has no side effects. Its commit position places it among the other
  transactions. So the steps in its body need no order from the context around it.

#### Limits on a concurrent context

**[Tentative]** `with concurrency::limit(𝑛):` works like `with concurrency::unlimited():`, with one
difference. It allows at most `𝑛` statements, loop iterations and comprehension elements in progress
at once. The `Concurrency` capability holds the limit, so a function that requires `Concurrency` can
use it. The limit is a concurrency limit, and an external API can observe it. A limit on worker
threads would be a parallelism limit. The run chooses parallelism.

```python
for req in server::requests:
    with concurrency::sequential():
        urls = parse_urls(http::get(req.index_url))
        with concurrency::limit(8):
            pages = [http::get(u) for u in urls]   # at most 8 gets at once
        archive::store(pages)                      # after every get has ended
```

`with concurrency::limit(1):` is not `with concurrency::sequential():`. It runs one statement at a
time, in any order. It holds no `InOrder`. It refuses writes to `Mut`s declared outside it.

**[Open]** — whether a concurrent context nested in another one draws from the enclosing limit. A
limit on calls to an external API needs it to. The slots can run out: every slot can be held by a
statement that waits for a statement in a nested concurrent context. To prevent that, a waiting
statement would lend its slot. A limit on the calls to one API counts those calls, not the
statements that wait for them. So that limit may belong on the API, as a counted lock beside
`ReadLock(𝑙)` and `WriteLock(𝑙)`.

**[Open]** — a reading of the available parallelism. It is parallelism, not concurrency. A program
needs it only to choose a concurrency limit. It changes when a deployment scales or reloads, so a
value computed from it differs between runs. Like a clock reading, it would require `ObserveWorld`
and `Temporal`.

#### Interacting sub-expressions in one statement

**[Tentative]** In a sequential context, two sub-expressions of one statement that interact must be
ordered. The constructs in the next paragraph order them.

- **Two sub-expressions interact where the footprint of one writes what the footprint of the other
  reads or writes.** A footprint is a computation's read requirements and write effects
  ([Footprints](../src/ccl/design/mutability-model.md#footprints-are-requirements-and-effects)). The
  table below lists what each footprint reads and writes.
- **Two calls that hold the same `InOrder` interact.** The author of each function declared that its
  calls need an order.
- **Reads do not interact with each other.** Contributions to a feed commute, so they interact with
  nothing.

| Place | Read | Write |
| --- | --- | --- |
| A `Mut` `x` | `Read(x)` | `Write(x)` |
| A cell at the place `𝑝` | `ReadCell(𝑝)` | `WriteCell(𝑝)` |
| The world | `ObserveWorld` | `AffectWorld` |

Two cell places interact only where they overlap. Suppose `f` and `g` both write `&total`, or both
call out. Then `f(g(x))` is allowed: `f` waits for its argument, so `g` runs first. `h(f(x), g(x))`
is an error, because the two sibling calls interact and nothing orders them. Write sibling calls as
separate statements.

Within a statement, four constructs order sub-expressions that have effects: short-circuit `and`,
short-circuit `or`, conditional expressions, and a call, which waits for each argument that causes
an effect ([What a computation uses](#what-a-computation-uses)). No other construct orders them. In
`k in m.keys() and m[k]! > 0`, the guard makes the lookup valid.

**[Open]** — whether a statement may hold two calls that can raise and cause nothing else.
[Exceptions](chl-spec.md#exceptions) lets the first one written escape, which orders the calls.
Under this document, an effect causes no order.

### Consequences of the context model

#### A sequential context

**[Decided]** These follow from `;` and from the places that give `sequential`. See
[The context model](#the-context-model).

- **Pure statements can be reordered where no one can observe it.** The compiler can use dataflow
  analysis to prove that a reordering does not change the result. It can then apply that reordering.
- **Calls to the world run in written order.** In a sequential context, a call that causes
  `AffectWorld` or requires `ObserveWorld` starts after the statement before it ends. This holds
  whether or not the function requires `InOrder`. The compiler cannot prove that another order
  leaves the world in the same state.
- **A function's meaning does not depend on its caller, unless the function requires
  `Concurrency`.** Its body starts with `sequential` wherever it is called. Only a `with 𝑐:` block
  in it takes the caller's value.

The opening example orders its calls with a block in the loop body:

```python
for order in shop::orders:
    with concurrency::sequential():
        financial_client::authorize(order)
        fulfill(order)
        financial_client::charge(order)
```

The loop is at the top level, so orders run concurrently. The block runs each order's three calls in
written order. The block also makes each order a sequence of its own. See
[Steps and jobs](#steps-and-jobs). Without the block, the loop body takes `concurrent` from the top
level. Then, if `authorize` and `charge` require `InOrder`, the loop is an error, because a
concurrent context holds no `InOrder`. If they do not require `InOrder`, the three calls run
concurrently. A loop body that calls one function, such as `handle(order)`, needs no block, because
a function body starts with `sequential`.

#### A concurrent context

**[Decided]** These follow from `|`, from the places that give `concurrent`, and from what
`with concurrency::unlimited():` removes. See [The context model](#the-context-model).

- **A concurrent context holds no `InOrder`.** A module's top level holds none.
  `with concurrency::unlimited():` removes it from its body.
- **`with concurrency::unlimited():` keeps every capability that it does not remove.**
  `Transaction`, `Temporal` and `ReadLock(𝑙)` are examples.
- **A call to a function is one statement, whatever its body holds.** The body has a context of its
  own.
- **In a concurrent context, nested loops all run their iterations concurrently.** A loop body takes
  the `Concurrency` of the block around it.
- **A concurrent block can read a `Mut` in scope.** The whole block runs at one point in the
  enclosing sequence. So the `Mut` has one value throughout the block.
- **A `with concurrency::sequential():` inside a concurrent block starts a new sequence.** Its steps
  are ordered with each other. They are not ordered with any step outside the block. The block does
  not restore what `with concurrency::unlimited():` removed.

#### What `InOrder` guarantees

**[Decided]** These follow from the places that supply and remove `InOrder`. See
[Which functions require `InOrder`](#which-functions-require-inorder).

- **A call to a function that requires `InOrder` is ordered with every other call that holds the
  same `InOrder`.** Take a `with concurrency::sequential():` that creates an `InOrder`, and a call
  that holds that `InOrder`. Every context between them is sequential, because a concurrent context
  holds no `InOrder`. So each juxtaposition between them runs as `;`. Nesting inside some
  `with concurrency::sequential():` is not enough. A `with concurrency::unlimited():` in between
  removes the `InOrder`.
- **A requirement for `InOrder` that reaches a concurrent context is an error.**
- **Where an `InOrder` holds, `Concurrency` is `sequential`.** Three places give `concurrent`: the
  top level of a module, `with concurrency::unlimited():` and `with concurrency::limit(𝑛):`.
  None of them leaves an `InOrder` in its body. So `requires Concurrency, InOrder` means the same as
  `requires InOrder`, and an author has no reason to write both. The pair appears in an inferred
  signature, where a function that requires `Concurrency` calls a step outside its `with 𝑐:` block.
  Inside the block, no call requires `InOrder`. See
  [Where `Concurrency` comes from](#where-concurrency-comes-from).
- **`InOrder` does not set the order of statements.** A function body is sequential whether or not
  the function requires `InOrder`. An inferred `InOrder` can cause an error at a concurrent context.
  It changes nothing else.

#### Steps and jobs

**[Decided]** These follow from
[Which functions require `InOrder`](#which-functions-require-inorder). A function's signature
records whether its callers must order its calls:

- **A step requires `InOrder`.** Its caller calls it where an `InOrder` holds. The call is ordered
  with the other calls that hold the same `InOrder`.
- **A job does not require `InOrder`.** A job calls its steps inside
  `with concurrency::sequential():`, inside a `try:` block or inside a transaction. Each of them
  creates a new `InOrder` for the steps. The job's author declares that callers need not order the
  job against their other effects.

```python
def pay(o: Order):             # a step: requires InOrder, inferred from bank::debit
    bank::authorize(o)
    bank::debit(o)

def purchase(o: Order):        # a job
    with concurrency::sequential():
        pay(o)
        ship(o)
```

Both bodies run in written order. The `with concurrency::sequential():` block decides the contract.
It does not decide the order.

In a sequential context, every call to the world is ordered, including a call to a job. In a
concurrent context, calls to jobs run concurrently. Take two jobs that interact only through the
world, such as `purchase` and a `send_receipt` written the same way. They are ordered only where a
sequential context juxtaposes them.

#### Loops

**[Decided]** These follow from the juxtaposition of a loop's iterations. See
[Juxtaposition](#juxtaposition).

- **In a sequential context, a loop's iterations run in the position order of its source.** In a
  concurrent context, they run concurrently. A comprehension evaluates its elements in the same way.
- **In a concurrent context, a loop writes no `Mut` declared outside it, and its body does not
  require `InOrder`.** The loop body takes `concurrent`. The body also lets no exception escape. See
  [Exceptions and loop order](#exceptions-and-loop-order).
- **A sequential context does not change a loop's result.** The compiler can run the iterations of
  `total += x` in parallel where it proves that the result is the same.
- **No loop needs a header that sets its order.** `with concurrency::unlimited():` around a loop
  asserts that its iterations need no order. The compiler checks the assertion, because a concurrent
  context refuses writes to `Mut`s declared outside it. A sequential context runs a loop's
  iterations in order.
- **A std function can order its calls like a loop.** Take a std function that requires
  `Concurrency` and applies a function to each element of a collection. Where its caller is
  sequential, the function orders its calls.

**[Tentative]** A group-by gives order within each group of equal keys. It gives no order across
groups:

```python
for sku -> reqs in groupby(requests, \r -> r.sku):   # SKUs run concurrently
    with concurrency::sequential():
        for r in reqs:                                 # in order within one SKU
            reserve(r)
```

#### Transactions in sequential and concurrent contexts

**[Decided]** These follow from the rules under [Transactions](#transactions).

- **In a sequential context, two juxtaposed transactions commit in written order.** In a concurrent
  context, two juxtaposed transactions stay unordered.
- **A step called inside a transaction holds the transaction's `InOrder`.** A transaction refuses
  `AffectWorld` ([durability.md](durability.md#transactions-are-keyed-by-their-site-and-position)),
  so the steps that it calls write cells or send outputs. An output inside it is sent only if the
  transaction commits. See [Output outside the program](chl-spec.md#output-outside-the-program). So
  a transaction in a concurrent context can call such a step, and the step is ordered with the other
  steps in the body. An external transaction can also call a step that affects the world.
- **A concurrent context inside a transaction writes no cell.** The transaction's cells behave as
  `Mut`s. Concurrent writers of shared state each run their own transaction inside a concurrent
  context.
- **A configuration lookup reads a cell inside a transaction that an event triggered.** A cell never
  supplies `Temporal`.

#### Moving code into and out of functions

**[Decided]** These follow from the places that give `sequential` and `concurrent`. See
[Where `Concurrency` comes from](#where-concurrency-comes-from).

- **Moving statements from a concurrent context into a function body orders them.** The body starts
  with `sequential`. So the juxtaposition changes from `𝑠₁ | 𝑠₂` to `𝑠₁ ; 𝑠₂`. Every run of
  `𝑠₁ ; 𝑠₂` in which `𝑠₁` ends is also a run that `𝑠₁ | 𝑠₂` allows. The move removes concurrency.
  After the move, the program cannot produce a result that it could not produce before.
- **Where `𝑠₁` may not end, the program text shows it.** In `𝑠₁ ; 𝑠₂`, `𝑠₂` waits for `𝑠₁`. In
  `𝑠₁ | 𝑠₂`, `𝑠₂` does not wait for `𝑠₁`. So the move can create a wait on a loop, call, lookup or
  membership test that may not end. That wait is written with `await`. See
  [Marking what may not end](#marking-what-may-not-end). A loop moved from a module's top level into
  a function body can need an `await` that it did not need before. The compiler reports the missing
  `await`.
- **A function that requires `Concurrency` keeps the meaning of the statements moved into it.** The
  statements go inside its `with 𝑐:` block, which takes its caller's `Concurrency`. So statements
  moved out of a concurrent context stay concurrent.
- **A concurrent context shows the change.** Statements moved from a block in a concurrent context
  into one function become one call. That call is one statement of the block. See
  [A concurrent context](#a-concurrent-context).
- **Moving statements from a function body into a concurrent context removes their order.** A call
  to a step is then an error, because a concurrent context holds no `InOrder`. Calls to jobs run
  concurrently, and the jobs' contracts allow that. See [Steps and jobs](#steps-and-jobs).

**[Decided]** The language server has an action that extracts selected statements into a function.
When the statements are in a concurrent context, the action writes `requires c: Concurrency` on the
new function and puts its body in a `with c:` block.

## Exceptions

### The exception model

#### Marking a call that can raise

**[Decided]** A call to a function that can raise is written with `try`, as in Swift:

```python
if enabled and try validate(req):
    accept(req)
```

- **A call that can raise and is written without `try` is an error.** The rule covers a call through
  a callback.
- **`try` is required even where the compiler could infer it.** The marker shows the reader where
  control can leave. `&` is required at a borrow in the same way.

**[Tentative]** The `try` marker coexists with the `try:` handler block. See
[Exceptions](chl-spec.md#exceptions). The token after `try` tells them apart. A `:` opens the block,
and no expression starts with `:`. Inside the block, a call that can raise is still written with
`try`. A call in Swift's `do` block works the same way. `try` before a `with` marks a deadline
block, from which `Timeout` can leave. See [Deadlines](#deadlines).

#### Exceptions and loop order

**[Decided]** A loop whose body lets an exception escape runs only in a sequential context. In a
concurrent context, such a loop is an error. A loop that writes a `Mut` declared outside it is an
error there in the same way. A comprehension whose element lets an exception escape follows the same
rule. The rule does not apply to an exception that the body catches.

**[Tentative]** No exception escapes a statement in a concurrent context. In `𝑠₁ | 𝑠₂`, each
statement catches every exception that it can raise. So `Raise` is used only in a sequential
context. The context orders it, not the effect. The rule above is the case where the statements are
the iterations of a loop. So a concurrent context needs no rule for which of two exceptions escapes,
or for whether the effects of `𝑠₂` happen when `𝑠₁` raises. To catch the exceptions of several
statements in a concurrent context, a program puts them in a `try:` block, whose body is sequential.

### Consequences of the exception model

**[Decided]** These follow from the rules under [The exception model](#the-exception-model).

- **In `enabled and try validate(req)`, `validate` can raise only where `enabled` is true.** The
  exception propagates to the nearest enclosing `except` that matches it.
- **A handler around a loop sees every iteration before the one that raised, and none after it.**

Some programs need every iteration to run and every failure to be kept. Such a program calls a std
function instead. This document calls it `try_each`, a placeholder. `try_each` applies a function
that can raise to each element. It returns a collection over the same positions. Each position holds
its element's result or exception:

```python
outcomes = try_each(orders, charge)    # one result or exception per order
```

Each failure is held at its element's position. Over an unbounded source, the collection is live.

## Waits

### The wait model

#### Parts of a value

**[Tentative]** A value becomes available in **parts**. A part becomes available all at once.
Different parts of one value can become available at different times, so a computation can use one
part of a value before the others are available. Waits hold between parts, and the language tracks
no finer granularity. A feed's name denotes its final collection
([8.4 Deferred collections](chl-spec.md#84-deferred-collections)), and each of its elements reaches
a consumer when that element's parts are available.

| Value | Parts |
| --- | --- |
| A scalar, such as an `Int` or a `String` | The whole value |
| A record or a tuple | The parts of each field |
| A variant, including an `Option` | The tag, then the parts of the payload |
| A domain `𝐷` | None where the type fixes `𝐷`. Otherwise, for each key, whether the key is in `𝐷` |
| A collection `𝐷 \|=> 𝑉` | The parts of `𝐷`, and for each key of `𝐷`, the parts of its element |
| A function value `𝐴 => 𝐵` | Its result at each argument |

- **A collection ends when every one of its parts is available.** Its end is not a part of its own.
- **A collection that may lack an element at a key has optional mappings.** Its type is
  `𝐷 |=> Option(𝑉)`, and an absent element is a mapping whose tag is `None`. This is the
  collection's denotation.
  [6.3 Direction: collection types](chl-spec.md#63-direction-collection-types-decided) describes its
  runtime representation, a sum over the keys that are present.
- **A source's domain is known only at run time.** Standard input's domain is a `UIntRange` whose
  upper bound the compiler does not know. Each part of it says whether one position is in the
  domain. [Temporality propagates](#temporality-propagates) gives the events that make those parts
  available.

**[Open]** — how a program names a source's domain. Each source has its own domain, which could be a
type in the module that holds the source. It resembles the witness of a sum such as
`Σ (𝐷 : UIntRanges). 𝐷 ⤇ 𝑇`, except that the program has only one domain of that type.

**[Open]** — whether a function value has a part for each argument, as its tiling does in
[Instances](operational-semantics/semantics.md#instances), or is one part.

#### What a computation waits for

**[Tentative]** A computation **waits** for a part when it cannot run before the part is available.
It waits for another computation when it cannot run before the other one ends. A computation waits
in only two ways:

- **In `𝑠₁ ; 𝑠₂`, `𝑠₂` waits for `𝑠₁` to end.** This is juxtaposition in a sequential context. A
  statement ends when its effects have ended, as the table under [Juxtaposition](#juxtaposition)
  says. So `𝑠₂` does not wait for the values that `𝑠₁` computes, and it can use their parts as they
  become available. In a sequential context, each iteration of a loop waits for the iteration before
  it in the same way.
- **A computation that uses a part of a value waits for that part.** This is data dependence. It
  holds in both contexts. A computation that uses one part of a value does not wait for the other
  parts.

`𝑠₁ | 𝑠₂` adds no wait. In a concurrent context, only data dependence makes a computation wait.
[Temporal positions](#temporal-positions) and [Termination](#termination) are both defined on this
relation.

An operation makes a part of its result available once the available parts of its inputs determine
that part. The operation's definition says when they do. The part waits for the parts that determine
it. Where different sets of parts can determine it, the part waits, in each run, for the set that
made it available. For example:

- **`len(𝑐)` is available once the parts of its domain determine `|𝐷|`.** That can be before any
  element of `𝑐` is available.
- **A lookup of an absent element is available once the element's tag is known to be `None`.** It
  does not wait for the other mappings.

**[Tentative]** A result is available before the whole of its input only through operations that are
homomorphisms
([Streaming via Homomorphisms](operational-semantics/semantics.md#streaming-via-homomorphisms)).
Each of them makes a part of its result from particular parts of its input. Per-element computation
is one: a comprehension's element at `𝑘` waits only for the parts of its input at `𝑘`. `len` over a
collection whose domain is known only at run time is another, because it reads only the domain. An
aggregate returns a scalar, which is one part. So a compound expression around an aggregate cannot
end before the aggregate ends. `len(stdin::lines) > 10` waits for the end of standard input.

**[Open]** — the limits of early termination, and how the types make them explicit. A feed is an
LVar (Kuper and Newton, FHPC 2013), and a read of one of its elements is a threshold read
([Other merge laws](../src/ccl/design/mutability-model.md#other-merge-laws)). A threshold on a count
or a sum would need an LVar of its own, in another lattice, and its type would show it.
[Membership expressions](chl-spec.md#membership-expressions-decided) is a case to settle: it answers
`true` once an equal item is present, before the collection is final.

#### What a computation uses

**[Tentative]**

- **Use is defined on the program after inlining, and before optimization.** So a call does not wait
  for a pure argument that the function's body does not use. An optimization that removes a use,
  such as rewriting `x - x` to `0`, does not remove the wait.
- **An effect causes no order.** Effects are ordered only by a sequential context, by data
  dependence, by short-circuit `and`, `or` and conditional expressions, and by a call, which waits
  for each argument that causes an effect. In each case a construct orders the effects. An effect
  does not order itself or anything else.
- **A computation waits only for what it uses on the path that it takes.** A branch that is not
  taken adds no wait.
- **The computation that stores an element of a collection makes the element's parts available.**

These computations wait as follows:

| Computation | Waits for |
| --- | --- |
| An iteration of a `for` loop or a comprehension at key `𝑘`, including everything in its body | The part that says `𝑘` is in the domain, whether or not the body uses the element at `𝑘` |
| An `if`, `match`, `and` or `or` | The condition, matched value or operands that select the path |
| A call | Each argument that causes an effect, whether or not the body uses it |
| A call through a function value that inlining does not resolve | The function value, as a `match` waits for the value that it matches |
| The body of a closure | Each captured value that the body uses. The body runs at the position of the call |
| A read of a `Mut` or a cell | The writes that it reads |
| `await_final(x)` ([8.6 `await_final`](chl-spec.md#86-await_final)) | The end of every writer of `x` |

Effects are strict: a call waits for each argument that causes an effect to end, whether or not the
body uses the argument. The call orders the argument's effect before its body.

## Temporal positions

### The temporal model

#### Anchors

**[Decided]**

- **An event anchors the computations that it triggers.** The arrival of an element at a source is
  an event, such as a request that reaches a server. Program start is not an event, but a source can
  give an event at each start. An event happens before every computation that it anchors. A
  computation is anchored by zero or more events.
- **An external call, a reading and a transaction require `Temporal`.** `Temporal` holds where at
  least one event anchors the computation.
- **Iterating a collection whose keys are anchored discharges `Temporal`.** A source's stream is
  such a collection. A `for` loop over it discharges `Temporal` for the loop body. A comprehension
  over it discharges `Temporal` for the element. [Temporality propagates](#temporality-propagates)
  extends this rule to every use of an element.
- **`Temporal` is separate from `AffectWorld` and from `InOrder`.** No construct discharges
  `AffectWorld`. See [Output outside the program](chl-spec.md#output-outside-the-program).
- **"A collection's keys are anchored" and "a function requires `Temporal`" are two properties.**
  [The `Temporal` trait and capability](#the-temporal-trait-and-capability) gives the mechanism for
  each.
- **No event anchors the top level.** std provides two sources of startup events. `sys::start` gives
  an event at each start of the run. `sys::version_start` gives an event for each deployed version.
  Both names are placeholders.

#### Temporality propagates

**[Tentative]**

- **An event makes parts available.** The arrival of an element at a source makes available that the
  element's position is in the source's domain, and the element itself. The end of a source's stream
  makes available that no later position is in the domain.
- **An event anchors every part and every computation that waits for it, directly or through other
  computations.** A computation waits for an event when it waits for a part that the event makes
  available. [Waits](#waits) defines what a computation waits for. So a computation runs after every
  event that anchors it.
- **Temporality propagates through parts.** It propagates from a computation to the parts that it
  makes available, and from those parts to every computation that uses them. So the end of standard
  input anchors `len(stdin::lines)`, even where no line arrives.

A function body waits for a parameter only where it uses the parameter:

```python
def notify_user(user, msg):
    http::post(user.url, msg)    # anchored by the call's position, by user or by msg

def ping(user):
    http::post("/ping", "")      # anchored only by the call's position
```

#### Positions are domains

**[Tentative]** [Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program)
defines the position of an evaluation. At the top level, the position is the run's start. Each loop
around the evaluation extends the position by one iteration.
[3.7 Feed operator `<<`](chl-spec.md#37-feed-operator-) holds each contribution of a feed at its
position. So a feed's keys are positions. This document treats a position as a domain. The top
level's position is `()`. Each loop extends the enclosing position with the domain of the collection
that it iterates.

Two operations convert between control and data:

- **Iteration turns data into control.** `for x in c` extends the position with a key of the domain
  of `c`.
- **`<<` and comprehension results turn control into data.** They store a value at the current
  position. That position becomes a key of the collection's domain.

#### The `Temporal` trait and capability

**[Tentative]**

```python
trait Temporal(D)    # at least one event anchors every key of D
```

- **A collection `D |=> V` provides time where `Temporal(D)` holds.**
- **Only a domain's keys are anchored through a type.** `Temporal(𝐷)` covers the parts of `𝐷`, which
  say which keys a collection over `𝐷` has. Whether an event anchors any other part is not part of a
  type. A field of a request and an aggregate over a source are examples. The compiler tracks such
  parts on the program after inlining. At a module's boundary, a signature states them only as lists
  of parameters. See [How the compiler checks `Temporal`](#how-the-compiler-checks-temporal).
- **The capability `Temporal` holds where a computation waits for an event.** A computation at a
  temporal position does. `requires Temporal`, with no argument, says that the call must wait for an
  event. See [How the compiler checks `Temporal`](#how-the-compiler-checks-temporal).

Signatures use forms that the spec already has. A domain is a type parameter, as in
`def both(D, a: D |=> Int, b: D |=> Int)`. See
[6.3 Direction: collection types](chl-spec.md#63-direction-collection-types-decided). Trait
requirements and capabilities share one `requires` clause. Requirements are inferred. Writing a
requirement states a contract:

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
| A position extension or product `(𝑃, 𝐷)` | If either side is temporal; the events that anchor both sides anchor a key |
| A feed's domain, a sum over its sites' positions | If every site's position is temporal |
| A refinement `{𝐷 \| 𝑝}` | If `𝐷` is temporal |
| A group-by's domain, the group keys present in its input | If the input's domain is temporal; the events that anchor its group's elements anchor a key |
| `()`, a literal range, a base type such as `String` | No |

**[Tentative]** The compiler derives `Temporal(𝐷)` from the structure of `𝐷`, by the table above. No
program declares an instance. std declares one for each source's domain, and a signature writes
`Temporal(𝐷)` only as a requirement on a domain parameter. So no instance on a literal range or a
nominal type can exist.

#### How the compiler checks `Temporal`

**[Tentative]** The compiler proves `Temporal` for each effect on every path on which the effect
runs. The check is exact within a module. At a module's boundary, it uses only what signatures
state.

- **Within a module, the check treats a call to the module's own function as if the call were
  inlined.** It follows every wait, through closures and polymorphic functions too. Where branches
  merge, a value is anchored where the condition is anchored, or where the value of every branch is
  anchored. So moving code into a function of the same module never changes which programs the check
  accepts. Inference already runs on the linked program ([docs/modules.md](modules.md)), so this
  precision adds nothing to any type.
- **At a module's boundary, the check uses the callee's signature.** This covers a call to a
  function of another module and a call through a module parameter. A call through a function value
  that inlining does not resolve uses the requirements in the value's function type in the same way.
  `cambra check` on one module and a run both use the signature at a boundary, so the two accept the
  same programs.
- **Domains carry temporality across every boundary.** An iteration over a collection whose domain
  is temporal is anchored in any module, because the domain is part of the collection's type.
- **`requires Temporal` holds at a call that waits for an event.** A call at a temporal position
  waits for the events that anchor the position's keys. In a sequential context, a call after a
  statement whose effects wait for an event waits for that event too.

A signature states temporality in the forms below. The compiler infers each one, as it infers a
`causes` clause. Writing one states a contract.

| Form | Meaning |
| --- | --- |
| `Temporal(𝐷)` on a domain parameter | The domain is temporal |
| `requires Temporal` | Each effect of the function is anchored only where the call waits for an event |
| `requires Temporal(𝑦₁, …, 𝑦ₙ)` | Each effect of the function is anchored where the call waits for an event, or where any one of the listed arguments is anchored |

- **The compiler lists a parameter only where an anchored argument for it anchors every effect of
  the function.** In the example under [Temporality propagates](#temporality-propagates),
  `notify_user` infers `requires Temporal(user, msg)`, and `ping` infers `requires Temporal`.
- **An argument is anchored only where every part of it is anchored.**
- **A signature also lists the parameters that anchor the function's result.** Each listed
  parameter, where its argument is anchored, anchors the result. The compiler infers this list in
  the same way.
- **Nothing else about temporality crosses a module's boundary.**

**[Open]** — the spelling of the list of parameters that anchor a result. It is a guarantee about
the result, not a requirement on the caller, so it may not belong in `requires`.

At a boundary, the check refuses two shapes of program that the exact check accepts. Both matter
only at a position that is not temporal. Moving a function to another module can change which
programs the check accepts in these two shapes:

- **Anchoring that needs a conjunction.** An `if` waits for its condition, so only `c` anchors both
  effects of `either`, below, and it infers `requires Temporal(c)`. Within its own module,
  `either(flag, a, b)` is accepted where `flag` is not anchored and `a` and `b` both are. From
  another module, the same call must wait for an event or pass an anchored `flag`.
- **An argument that is anchored in part.** A record with one field from a request and one literal
  field is not anchored. This holds even where the callee uses only the field from the request.

```python
def either(c, x, y):          # infers requires Temporal(c)
    if c:
        http::post(x, "")
    else:
        http::post(y, "")
```

#### Declaring a source or a sink

**[Tentative]** Opening a source and binding a sink are allowed at the top level. Neither happens at
a point in time:

- **Opening a source declares a stream.** The event that produced each element of the stream anchors
  that element.
- **Binding a sink sends each element of a feed at that element's position.** Each send waits for
  the part that puts its element's key in the feed's domain. So the feed's domain must be temporal.
  A sink bound to a feed that is fed at the top level is an error.

The spec gives opening a source `ObserveWorld` and binding a sink `AffectWorld`. These are the same
effects as a reading and a call. See [7.3 Sources](chl-spec.md#73-sources). **[Open]** — whether
`AffectWorld` and `ObserveWorld` split into a declaration and an occurrence, or whether the
declarations get a requirement of their own.

### Consequences of the temporal model

#### When an anchored effect runs

**[Decided]** These follow from the rules under [Anchors](#anchors).

- **An effect runs after every event that anchors it.** It runs once at each position at which it is
  evaluated. See [Positions are domains](#positions-are-domains).
- **Pure code need not be anchored.** It gives the same result whenever it runs. So the compiler may
  run it early, late or more than once. Time matters only where a value reaches an effect.
- **The top level is not temporal.** A program that acts at startup iterates a source of startup
  events:

```python
for _ in sys::start:
    log::info("started")
```

#### How temporality propagates

**[Tentative]** These follow from [Temporality propagates](#temporality-propagates) and from the
waits under [What a computation uses](#what-a-computation-uses). Temporality propagates only through
waits.

- **An iteration at key `𝑘` waits for the part that says `𝑘` is in the domain.** In
  `for r in server::requests:`, the arrival of `r` makes that part available. So the event that
  produced `r` anchors everything in the body, including calls whose arguments do not mention `r`.
- **A loop over a feed waits for the feed's domain parts in the same way.** `<<` makes each key of
  the feed available at its position. So the events that anchor those positions anchor the body of
  a loop over the feed, although that loop is written elsewhere.

```python
run std::http(port="8080", method="POST", path="/buy") as server
out: Feed(_)
for r in server::requests:    # anchored by the event that produced r
    purchase(parse(r))
    out << tag(r)             # out holds this contribution at r's position
for x in out:                 # each key of out is anchored by the event that produced its r
    with concurrency::sequential():
        notify(x)             # once per x, so once per r
```

No event anchors a literal collection. A loop over one at the top level is not anchored. A loop over
one in an anchored body multiplies the positions, but it adds no events:

```python
for r in server::requests:
    for u in urls:
        http::get(u)          # once per (r, u), after the event that produced r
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

Suppose `out` in the example under [How temporality propagates](#how-temporality-propagates) were
also fed at the top level. Then one of its sites would have the position `()`. The feed's domain
would not be temporal, and the error would appear at `notify`.

Temporality propagates through a function that preserves its argument's domain. The function's
signature never mentions `Temporal`:

```python
def tagged(D, xs: D |=> T) -> D |=> (T, Tag): ...
```

`tagged(server::requests)` returns a collection over the source's domain. So iterating the result is
anchored. An aggregate waits for the parts of its input that determine it. So the events that made
those parts available anchor the aggregate, and a call that uses the aggregate runs after them. See
[Temporality propagates](#temporality-propagates).

## Termination

### The termination model

#### Bounded and unbounded collections

**[Tentative]**

```python
trait Bounded(D)    # every part of D becomes available
```

- **A collection `D |=> V` is bounded where `Bounded(D)` holds.** A collection is unbounded where
  `Bounded(D)` does not hold. It may stay open for as long as the program runs.
- **The compiler derives `Bounded(𝐷)` from the structure of `𝐷`, by the table below.** It derives
  `Temporal(𝐷)` in the same way. See
  [The `Temporal` trait and capability](#the-temporal-trait-and-capability). No program declares an
  instance. std declares one for each source whose stream ends. A signature writes `Bounded(𝐷)` only
  as a requirement on a domain parameter.
- **The compiler does not tell a domain that never ends from one that may end.** Both are unbounded.
- **A limit on the number of elements does not make a collection bounded.** An input limited to one
  element can stay silent forever.
- **A refinement of an unbounded domain is unbounded.** A filter does not show which keys can still
  arrive. See
  [When a group in an unbounded collection ends](#when-a-group-in-an-unbounded-collection-ends).

| Domain | `Bounded` |
| --- | --- |
| A source's domain | Where std declares it. A server's requests and standard input are not bounded |
| A domain that its type fixes, such as `()` or the range of a literal list | Yes |
| A position extension or product `(𝑃, 𝐷)` | If both sides are bounded |
| A sum, such as a concatenation's domain or a feed's domain over its sites' positions | If every summand is bounded |
| A refinement `{𝐷 \| 𝑝}` | If `𝐷` is bounded |
| A group-by's domain, the group keys present in its input | If the input's domain is bounded |

- **Whether a membership test on an unbounded collection can be true before the collection ends is
  open.** See [What a computation waits for](#what-a-computation-waits-for).
  [Membership expressions](chl-spec.md#membership-expressions-decided) answers `true` at the first
  match. A membership test is `false` only once every position that could hold a match is final.

#### What may not end

**[Tentative]** A computation **may not end** when the compiler cannot show that it ends:

- **A loop over an unbounded collection may not end.**
- **An aggregate over an unbounded collection may not end.** A membership test on an unbounded
  collection may not end either.
- **A lookup may not end where the binding at its key may never be available.**
- **`await_final(x)` may not end where a writer of `x` may not end.**
- **A call may not end when its function's body may not end.**
- **An external call with no timeout may not end.** Its reply can fail to arrive. An ergonomic API
  sets a timeout itself, so its calls end and need no `await`. An API that causes `NonTermination`
  is a low-level building block that leaves the timeout to its caller.
- **A block may not end when it holds a loop, call, lookup or membership test that may not end.**
  The body of a loop is a block. So a loop over a bounded collection may not end for the same
  reason.
- **A computation may not end when it waits for a part that may never be available, or for a
  computation that may not end.**

#### Marking what may not end

**[Tentative]** `await` makes a wait on something that may not end explicit. The mark goes where the
wait happens, not on the computation that may not end. In the same way, `try` marks a place where
control can leave. See [Marking a call that can raise](#marking-a-call-that-can-raise).

- **`await 𝑒` waits for all of `𝑒`.** It ends when `𝑒` has ended and every part of `𝑒`'s value is
  available. Its value is `𝑒`'s value. The statement that holds it ends after it ends. So in a
  sequential context, the next statement waits for it.
- **A computation that waits for an `await` is not marked again.** It waits for the `await` by using
  its value, or as a later statement in a sequential context. The `await` marks that wait. So the
  rules in this section do not count the value of `await 𝑒` as a value that may never be available.
- **A computation that causes an effect waits for something that may not end only through an
  `await`.** [Waits](#waits) lists the two kinds of wait. Each kind has its own place for the
  `await`.
- **A wait by juxtaposition is marked on the statement that is waited for.** In `𝑠₁ ; 𝑠₂`, where
  `𝑠₁` may not end, the `await` goes on the loop, call, lookup or membership test in `𝑠₁` that may
  not end. A loop is written `await for`. A call is written `await f(x)`. `𝑠₂` is the next
  statement, so the mark is next to the wait.
- **A wait by data dependence is marked at the use or before it.** Where a computation that causes
  an effect uses a value that may never be available, the use is written with `await`, as in
  `reply(r, await total)`. A statement before the use can await the value instead, as in
  `t = await total` followed by `reply(r, t)`. The value can be any expression, such as
  `await sum(deposits)`, `await 𝑐[𝑘]` or `await 𝑘 in 𝑐`. The computation is a call that causes an
  effect, a write, or an `if`, `match`, `and` or `or` whose path holds one of them. `NonTermination`
  does not count as an effect for this rule.
- **A pure computation that uses a value that may never be available need not be marked.** Its own
  value may never be available either. So `t = total + 1` needs no mark, and a later
  `reply(r, await t)` marks the wait.
- **A wait on a block is a wait on each computation in the block.** The `await` goes on the loop,
  call, lookup or membership test in the block that may not end. The block is not marked. A loop
  over a bounded collection is not marked either. A deadline block is no exception: the deadline
  ends the block, and the wait inside it is still marked. See [Deadlines](#deadlines).
- **A function whose body may not end causes `NonTermination`.** `NonTermination` is an effect. The
  compiler infers it like every effect. The body need not hold an `await`. Nothing in the body
  waits for its last statement, so a last statement that may not end is not marked.
- **A call to a function that causes `NonTermination` may not end, and each of its results may
  never be available.** So a later statement in a sequential context marks the call, as
  `await f(x)`. A computation that causes an effect and uses a result marks the use.
- **Whether a call or a use of its result needs `await` depends only on whether the call causes
  `NonTermination`.** The callee's signature states `NonTermination`, so the rule is the same at a
  module's boundary.
- **A service's loop over its requests needs no `await`.** A module's top level is concurrent, so no
  statement waits for the loop. A loop nested in it needs no `await` either. A computation that
  causes an effect and uses a value that the nested loop makes marks that use.
- **In a `with 𝑐:` block, a wait under either value of `𝑐` is marked.** The block must be valid
  under both values. See [Where `Concurrency` comes from](#where-concurrency-comes-from). So a
  statement that may not end and is followed by another statement is written with `await`, though
  nothing waits for it where `𝑐` is `concurrent`.
- **A written signature can promise that every call ends.** `causes only` and `causes nothing` bound
  the effects that the body may add. See
  [Writing requirements and effects](chl-spec.md#writing-requirements-and-effects). A signature
  whose bound leaves out `NonTermination` promises that every call ends. A request handler can
  promise a reply this way.

```python
def deploy(build):
    cluster::start(build)
    await check_ready(build)     # waits for a ready report, which may never arrive
    traffic::shift(build)
```

`deploy`'s body may not end, so `deploy` causes `NonTermination`. A wait on a call to it is written
`await deploy(build)`.

A function can wait for the end of standard input and then print a total:

```python
def print_total():
    total := 0
    await for line in stdin::lines:    # standard input may not end
        total += parse_int(line)
    io::print(total)                   # runs after standard input ends
```

The names `stdin::lines` and `io::print` are placeholders.

A body whose last statement may not end holds no `await`:

```python
def serve(requests):
    for req in requests:    # nothing in the body waits for this loop
        handle(req)
```

`serve` causes `NonTermination`. A call to it at a module's top level needs no `await`.

A wait between iterations puts the `await` inside the loop body:

```python
def drain(primary, backup):
    for conn in [primary, backup]:
        await for msg in conn.messages:    # the iteration for backup waits for this loop
            handle(msg)
```

The function body is sequential. So the iteration for `backup` waits for the iteration for
`primary`. That iteration holds a loop over an unbounded collection, so the `await` goes on the
inner loop. The outer loop iterates a bounded list, so it is not marked.

#### Deadlines

**[Tentative]**

- **A deadline discharges `NonTermination`.** `try with deadline(𝑡):` runs its block until the block
  ends or until the time `𝑡`. If the block has not ended at `𝑡`, the block stops and raises
  `Timeout`. The block ends either way, so it does not cause `NonTermination`. The names `deadline`
  and `Timeout` are placeholders.
- **`try` marks the block as a place where control can leave.** `Timeout` can leave from any point
  in the block, and the block is not a call. So `try` goes on the block, as it goes on a call that
  can raise. See [Marking a call that can raise](#marking-a-call-that-can-raise).
- **A deadline stops its block at any point.** It stops every computation in the block that has not
  ended, including the computations in the functions that the block calls. So a function called in
  the block can stop between two of its statements, though nothing in the function marks that
  point. A handler of the `Timeout` sees the writes that the block made before it stopped.
- **A deadline does not stop an external transaction.** Where the block has started an external
  transaction, the deadline waits for that transaction to end and then stops the block. The body of
  an external transaction cannot fail to end, so the wait ends. See
  [Which waits are errors](#which-waits-are-errors). Calls to the world that must all run once one
  of them runs go in an external transaction.
- **A transaction that has not committed at the deadline does not commit.** The deadline stops it
  like any other computation in the block.
- **`await` is still written inside a deadline.** The mark shows where the block can wait until the
  deadline. In the same way, a call that can raise is still written with `try` inside a `try:`
  block.
- **Without a deadline, `NonTermination` reaches every caller.** A call that may not end makes the
  body that holds it one that may not end. So `NonTermination` passes from each function to its
  callers until a deadline discharges it. Nothing waits for a module's top level, so
  `NonTermination` needs no deadline there.
- **A function whose signature leaves out `NonTermination` puts each computation that may not end
  under a deadline.** A request handler that promises a reply does this for each call to a low-level
  API.

```python
def deploy(build):
    cluster::start(build)
    try with deadline(minutes(10)):  # raises Timeout after 10 minutes
        await check_ready(build)     # still marked inside the deadline
    traffic::shift(build)
```

This `deploy` gives up after 10 minutes. It does not cause `NonTermination`. It causes
`Raise(Timeout)`, so a call to it is written `try deploy(build)`. The name `minutes` is a
placeholder.

#### Which waits are errors

**[Tentative]**

- **A missing `await` is an error.** Report the use or the statement that waits, what it waits for,
  and why that may not end. At `total` in `reply(r, total)`, report "The reply uses `total`, which
  may never be available. `total` sums `deposits`, and the deposit endpoint can stay open. Write
  `await total` to wait for it."
- **An `await` that marks no wait is an error.** `await 𝑒` marks no wait where `𝑒` always ends and
  every part of its value always becomes available. It marks no wait either where `𝑒` waits only
  for other `await`s, as in `await t` after `t = await total`. Report that the `await` waits for
  nothing that may not end.
- **A wait that can never end is an error.** A computation that waits for itself can never end. This
  holds even over a finite source. For example, suppose `a` is a cell and `b` is seeded with
  `await_final(a)`. If a writer of `a` needs `b`, the write waits for itself. Report the dependency
  from the write, through the seed, and back to the writer. Apply the check only where the value is
  demanded. A skipped operand of `and` or `or` adds no wait.
- **A function whose signature promises that every call ends is an error if its body may not end.**
  Report the loop, call, lookup or membership test that may not end, and the clause.
- **A transaction body that may not end is an error.** This holds for `with txn::begin():` and for
  `with external::begin():`. A transaction commits at the end of its body, so a body that may not
  end would never commit. An external transaction holds its locks until its body ends, so a body
  that may not end would hold them forever. Report the loop, call, lookup or membership test that
  may not end, and the `with` block. Each loop, call, lookup or membership test in the body that may
  not end goes under a deadline inside the body. See [Deadlines](#deadlines).
- **A value from outside a transaction's body that may never be available is awaited before the
  transaction.** The body uses the value of the `await`, as in `t = await total` followed by a
  transaction whose body uses `t`. An `await` in the body on a value from outside the body is an
  error. This holds for both kinds of transaction. Report the `await`, and the place before the
  transaction where it goes.
- **A transaction starts after every value that it uses from outside its body is available.** So
  the body does not wait for such a value. An external transaction does not hold its locks while it
  waits for one.

**[Open]** — how a generic function states that its call may not end only for some arguments.
`sum(xs)` waits for every part of `xs`, so it may not end only where `xs` is unbounded. One form is
the requirement `Bounded(𝐷)` on the domain parameter, as in
`def sum(D, xs: D |=> Int) -> Int requires Bounded(D)`. A call whose argument's domain is bounded
satisfies it. A use of the call's result written with `await` discharges it, and so does a call
whose result no computation that causes an effect uses. The requirement could first be inferred. It
would gain a spelling if callers need to state it in a public contract.

**[Open]** — whether a signature states which results of a call may never be available.
`NonTermination` on a call makes every result of the call one that may never be available. A result
can be available before the body ends, where it does not use the computation that may not end. A
signature could state this for each result, as a module's boundary states the other anchored parts
through lists of parameters. See
[The `Temporal` trait and capability](#the-temporal-trait-and-capability).

**[Open]** — whether `await_final(x)` becomes `await final(x)`. `await_final(x)` may not end, so
under the rules above a wait on it would be written with `await`. `final(x)` would be a call that
may not end where a writer of `x` may not end.

### Consequences of the termination model

#### A result that needs the end of its own input

**[Tentative]** These follow from [Waits](#waits) and
[Marking what may not end](#marking-what-may-not-end).

- **A per-request reply that reads `total` after the credit loop waits for the end of the credit
  loop.** This holds even when the replying loop iterates the same requests. The reply uses the
  `total` that the credit loop makes, and the credit loop iterates an unbounded source. So the
  reply's use is written `await total`. No reply is sent before the requests end. Where a sequential
  context puts the replying loop after the credit loop, the credit loop is written `await for`
  instead, and the use is not marked again.
- **A reply from inside the credit loop can use the running total.** It waits for nothing that may
  not end.
- **A transaction can read a cell's snapshot while writers of the cell are live.** The snapshot
  waits for nothing that may not end.
- **A consumer of a whole live collection waits for its end.** A sum in a balance reply waits for
  every deposit. So the reply's use of the sum is written `await sum(deposits)`. Whether a filtered
  sum can end earlier is open. See
  [When a group in an unbounded collection ends](#when-a-group-in-an-unbounded-collection-ends).
- **A transaction that stores a whole collection consumes the collection's final value.** It waits
  for the end of the collection, like any other consumer of the final value. The aggregate cannot be
  in the transaction body, because the body must end. Where the collection may not end, the program
  awaits the aggregate before the transaction, and the body uses the value of the `await`. See
  [Which waits are errors](#which-waits-are-errors).

#### Two loops writing the same variable

**[Tentative]** Suppose a first loop writes a `Mut` and iterates an unbounded source. In a
sequential context, a second loop that continues the history of the `Mut` waits for the first loop
to end. Every write in the first loop precedes the first write in the second loop. This holds even
when both loops receive the same requests. So the first loop is written `await for`:

```python
with concurrency::sequential():
    total := 0
    await for req in requests:    # requests may not end
        total += req.credit
    for req in requests:          # starts after the first loop ends, and may not end
        total -= req.debit
```

The second loop may not end either, because it iterates an unbounded collection. The compiler does
not use the end of the first loop to show that the second one ends. The second loop is the last
statement of the block. Where the block is at a module's top level, nothing waits for the block, so
the second loop is not marked.

Without the first `await`, report at the first loop: "This loop iterates `requests`, which can stay
open. The loop after it waits for this loop to end. Write `await for` to wait." Add a secondary
label at the second loop. A helper that writes `&total` creates the same wait.

Three other programs avoid the wait:

- **A bounded first batch can seed a live second loop.** The first loop ends, so the second loop
  starts.
- **Two live loops with independent accumulators can both advance.**
- **Two loops in a concurrent context can both write a cell (`Cell(Int, 𝑅)`).** Each update must be
  inside `with txn::begin():`. Each transaction reads the value at its commit position. Either loop
  can commit while the other loop still receives requests.

To require each credit to be followed by its own debit in request order, put both updates in one
loop.

#### When a group in an unbounded collection ends

**[Open]** — part of the open question on early termination under
[What a computation waits for](#what-a-computation-waits-for). The inference below ends a sum before
its input ends, so a type would have to make it explicit. It needs a property of a source's domain
beyond `Bounded(𝐷)`: a **progress dimension**, a component of the keys along which the source
reports how far it has finished, such as the receipt day below. A refinement that bounds that
component ends once the source reports progress past the bound. Whether a source can declare a
progress dimension is open.

**[Tentative]** With such a type, the compiler infers from filters which inputs can contribute to a
requested group. This includes filters inside a helper. The inference applies the membership rule
under [Bounded and unbounded collections](#bounded-and-unbounded-collections) to a group.

Take a ledger importer. It assigns each finite batch a receipt day at intake, and it keeps that day
on retry. The ledger accepts a posting until two days after its posting day, inclusive.

```python
def admitted(batches):
    [p for b in batches for p in b.postings if b.received_day <= p.day + 2]

def daily_total(batches, account, day):
    sum([p.amount for p in admitted(batches) if p.account == account and p.day == day])
```

For day 4, the filter gives `b.received_day <= 6`. Batches can run in any order. So a day-6 batch
can contribute after a day-7 batch has been processed. The sum ends once two conditions hold:

1. Every importer that can supply the account has finished supplying batches through day 6.
2. The sum includes every qualifying posting from those batches.

At that point, an empty group sums to zero. Grouping by `(account, day)` gives each present group
the same condition for its end, while new groups can still appear.

An importer can leave receipt day 6 open indefinitely. So the day-4 total may not end, and
`daily_total` causes `NonTermination`. A caller that uses the total marks the use, as in
`await daily_total(batches, account, 4)`. The inference does not remove the effect. It lets the
total end before the whole collection ends. Suppose a caller's signature promises a reply, and the
checker cannot show that the adjustments importer progresses. The checker then reports "This day-4
total waits for adjustments to finish supplying batches through receipt day 6."

## External transactions

**[Decided]** The direction below is decided. Its detailed design and its implementation are
deferred until reloads need them.

### The external transaction model

- **An external transaction is a block of external calls that runs to its end.** It is not retried,
  and it is not rolled back. After a crash, the run continues the block. During a reload, the old
  version finishes the blocks that it has started. Computations that new events anchor run on the
  new version.
- **An external transaction sets `sequential` for its body and supplies a new `InOrder`.**
- **Locks are capabilities.** `WriteLock(𝑙)` gives exclusive use of the lock `𝑙`. The dedicated
  capability `ReadLock(𝑙)` gives shared use. A function that needs exclusion requires the
  capability. In the same way, a function that reads a cell requires `ReadCell(𝑝)`. Both lock names
  are placeholders.
- **A lock is named by a path, like a transactional variable.** The tops apply as they do for cells.
  `WriteLock(*)` covers every lock. `WriteLock(inv::*)` covers every lock of the run `inv`. See
  [6.9 Capabilities](chl-spec.md#69-capabilities).
- **A lock is not a parameter of `AffectWorld` or `ObserveWorld`.**
- **`with external::begin():` acquires its locks automatically.** It infers the locks that its body
  requires, as a transaction infers its footprint. It acquires all of them, in a fixed order, before
  the block starts. It holds them until the block ends.
- **An external transaction does not nest.** `with external::begin():` removes
  `RunExternalTransaction` from its body, as `with txn::begin():` removes `RunTransaction`. So a
  body that opens another external transaction, directly or through a call, is an error. The name
  `RunExternalTransaction` is a placeholder.
- **Readers share, and writers exclude.** Blocks that hold `ReadLock(𝑙)` run at the same time. A
  block that holds `WriteLock(𝑙)` excludes every other block that holds either capability for `𝑙`.
  For this reason, `with concurrency::unlimited():` keeps `ReadLock(𝑙)` in its body and removes
  `WriteLock(𝑙)`. See [Where `Concurrency` comes from](#where-concurrency-comes-from).

The working name is external transaction. The working spelling is `with external::begin():`. This
document avoids the name "critical section", because it means a mutex to some readers and
uninterruptible code to others.

**[Open]** — nesting external transactions. A nested block acquires its locks after the enclosing
block has acquired its own, so the fixed order no longer holds, and the blocks can deadlock. Two
designs allow nesting without deadlock:

- **Nested locking.** The outer block acquires, before it starts, every lock that the blocks nested
  in it require. A nested block takes its locks from the outer block, and it excludes only the other
  blocks nested in the same block.
- **Ordered acquisition.** A nested block acquires only locks that come after every lock that the
  blocks around it hold, in the fixed order. The check needs the order where the program is
  checked. It does not cover a lock whose path holds a key known only at run time.

**[Open]** — how a program declares a lock. Also, whether a resource outside the program can back a
lock. A lock file that another tool checks is such a resource.

**[Open]** — how the body of an external transaction handles an exception. The direction is that the
body causes no `Raise`, so it catches every exception that it can raise. The body already cannot
fail to end. See [Which waits are errors](#which-waits-are-errors).

### Consequences of the external transaction model

These follow from the rules under [The external transaction model](#the-external-transaction-model).

- **An external transaction is not a `with txn::begin():` transaction.** It is neither retried nor
  rolled back.
- **An external transaction is the unit that neither a reload nor a deadline splits.** See
  [Deadlines](#deadlines).
- **Acquiring its locks cannot deadlock.** The block acquires every lock first, in a fixed order,
  and no block nests in another. This is conservative two-phase locking.
- **A block whose body requires no lock excludes no other block.** So concurrency is unchanged. Each
  iteration of a loop runs its own block.

```python
def update_config(req) requires WriteLock(config_lock):
    cfg = fs::read(config_path)
    fs::write(config_path, apply(cfg, req))

for req in server::requests:
    with external::begin():      # acquires WriteLock(config_lock) before it starts
        update_config(req)
    audit::record(req)           # outside the block, so it holds no lock
```

Two requests run their `fs::read` and `fs::write` of the configuration one at a time. So no update
is lost.

## Changes to other documents

- [Collections are unordered](chl-spec.md#collections-are-unordered) and
  [Ordered loops](chl-spec.md#ordered-loops): an ordered loop occurs only in a sequential context. A
  loop whose body lets an exception escape is an error in a concurrent context. No loop has a header
  that sets its order.
- [Evaluation order is unspecified](chl-spec.md#evaluation-order-is-unspecified) and
  [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency): program start is not an
  event. In a sequential context, juxtaposed statements run in written order. In a concurrent
  context, they run concurrently. A module's top level is concurrent. A sequential context also
  orders effects that share no data. Within a statement, a construct must order any two
  sub-expressions that interact.
- [Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program): a reading requires
  `Temporal`. So the top-level `t = time::now()` example is an error.
- [Output outside the program](chl-spec.md#output-outside-the-program) and
  [7.3 Sources](chl-spec.md#73-sources): opening a source and binding a sink are declarations. They
  require no `Temporal`.
- [Exceptions](chl-spec.md#exceptions): a call that can raise is written with `try`. An exception
  causes no order. A `try:` block sets `sequential` for its body and its handlers, and supplies a
  new `InOrder` to them. No exception escapes a statement in a concurrent context, so `Raise` is
  used only in a sequential context, which orders it. `try` before a deadline block marks the block,
  from which `Timeout` can leave.
- [6.9 Capabilities](chl-spec.md#69-capabilities): the table of effects gains `NonTermination`,
  which a computation that may not end causes, and `RunExternalTransaction`, which an external
  transaction causes. The grammar for `effect` gains `"NonTermination"` and
  `"RunExternalTransaction"`. The tables of capabilities gain `Concurrency`, `InOrder`, `Temporal`,
  `WriteLock(𝑙)` and `ReadLock(𝑙)`, and the requirement grammar gains `Temporal(𝑦₁, …, 𝑦ₙ)`. A
  requirement can name `Concurrency`, as in `requires 𝑐: Concurrency`, and `with 𝑐:` sets the named
  value for a block.
  [Discharging requirements and effects](chl-spec.md#discharging-requirements-and-effects) gains
  `try with deadline(𝑡):`, which discharges `NonTermination`. See [Termination](#termination).
- [8.2 Transactions](chl-spec.md#82-transactions-with-begin): `with begin():` is spelled
  `with txn::begin():`. It sets `sequential` for its body, supplies a new `InOrder` to its body, and
  requires `Temporal`. Its body may hold `with concurrency::sequential():`,
  `with concurrency::unlimited():`, `with concurrency::limit(𝑛):` and `try with deadline(𝑡):`
  blocks. The rule against a nested `with` does not cover them. Every `with begin():` in the spec,
  the design docs and the programs becomes `with txn::begin():`.
- [Surface language](../src/ccl/design/mutability.md#surface-language) in the mutability design: its
  design commitment says that transactional mutability is unordered. Under this document, two
  transactions juxtaposed in a sequential context commit in written order.
- [1.6 Keywords](chl-spec.md#16-keywords): `await` becomes a keyword.
- [3.9 Subscript and attribute access](chl-spec.md#39-subscript-and-attribute-access): "absence
  requires the final domain" describes a limitation of the current implementation. Under
  [Parts of a value](#parts-of-a-value), an absent lookup is available once the binding at its key
  is known to be `None`.
- [4.6 `for` — iteration](chl-spec.md#46-for--iteration) and
  [8.1 Mutation is explicit: the `:=` operator](chl-spec.md#81-mutation-is-explicit-the--operator):
  a module's top level is concurrent, so it cannot declare a `Mut`. The top-level accumulator
  examples move into a function.
- [Writing requirements and effects](chl-spec.md#writing-requirements-and-effects): a trait
  requirement on a type parameter is always written, except `Temporal(𝐷)`, which the compiler
  infers.
- [Collections are unordered](design.md#collections-are-unordered) in the design overview: data
  dependencies no longer order iterations.
- [Mutability, time, and transactions](design.md#mutability-time-and-transactions) calls the model
  of state "temporal functional mutation". A `Mut`'s domain is sequential. It is not temporal in
  this document's sense. So the phrase needs rewording.

## Open questions

1. **Spelling.** The blocks keep `with`. `concurrency`, `txn` and `external` are modules. The name
   `begin` is open.
2. **The std audit.** Which std APIs require `InOrder`. The table under
   [Which functions require `InOrder`](#which-functions-require-inorder) is the starting point.
3. **How signatures show temporality and waits.** The spelling of the list of parameters that anchor
   a function's result. Whether the lists that state temporality also state where a call may not
   end, as `sum(xs)` may not end only where `xs` is unbounded, or whether `Bounded(𝐷)` on a domain
   parameter states it. See [How the compiler checks `Temporal`](#how-the-compiler-checks-temporal)
   and [Which waits are errors](#which-waits-are-errors).
4. **The name `Temporal`.** Temporal is also the name of a durable-execution product. A reader may
   take `requires Temporal` for an integration with it. "Time-anchored" was also proposed.
5. **Boxed collections.** `List`, `Collection` and boxed values put their domain in a sum witness.
   Temporality propagates through boxing a source's collection only if a witness kind can carry a
   trait instance.
6. **Source domains.** How a program names a source's domain. See
   [Parts of a value](#parts-of-a-value). It has not been checked whether inference keeps a source's
   domain through derived collections. It has also not been checked whether inference tells an
   aggregate from a result over the same domain.
7. **Deadlines.** The names `deadline` and `Timeout`. Which std APIs set a timeout themselves, and
   how a caller changes it. What happens to an external call whose deadline passes before its reply
   arrives. How the run saves a timeout, so that a replay after a crash times out at the same point.
   See [Deadlines](#deadlines).
8. **Limits on concurrent contexts.** Whether a nested concurrent context draws from the enclosing
   limit. Whether a program can take a reading of the available parallelism. See
   [Limits on a concurrent context](#limits-on-a-concurrent-context).
9. **Waits that may not end.** The limits of early termination, and how the types make them
   explicit. See [What a computation waits for](#what-a-computation-waits-for). Whether a source
   can declare a progress dimension, so that a refinement of an unbounded domain is bounded. See
   [When a group in an unbounded collection ends](#when-a-group-in-an-unbounded-collection-ends).
   Whether `await_final(x)` becomes `await final(x)`. See
   [Marking what may not end](#marking-what-may-not-end).

## Prior art

- **C's as-if rule.** An implementation may reorder anything except volatile accesses and I/O. A
  sequential context applies the same rule within its block.
- **Haskell's `IO`.** `IO` decides that an effect happens, and it also orders the effect. Here,
  `Temporal` decides that an effect happens, and a sequential context orders it.
- **Programmable semicolons.** Haskell's `do` notation gives juxtaposition the meaning of the monad
  in scope. `Concurrency` gives juxtaposition the meaning that the context holds. Haxl (Marlow et
  al., ICFP 2014) runs the independent statements of a `do` block concurrently through
  `Applicative`.
- **Process calculi.** CSP and CCS call `𝑃 | 𝑄` parallel composition, although it means
  interleaving. This document keeps the notation `|` for concurrent composition.
- **Concurrent separation logic.** Its rule for parallel composition splits the resources between
  the two threads. `with concurrency::unlimited():` keeps only what the statements in its block can
  share.
- **Rust's `Sync`.** A scoped thread cannot borrow state whose type is not `Sync`. In the same way,
  a concurrent context holds no `InOrder`.
- **Kotlin's `CoroutineContext`.** `withContext` merges elements into the context of its block. Its
  `limitedParallelism(n)` limits a dispatcher's threads. That is a parallelism limit.
- **Go's `errgroup`.** `Group.SetLimit(n)` limits the goroutines active in a group. That is a
  concurrency limit, like `concurrency::limit(𝑛)`.
- **Haskell's `par` and `Control.Concurrent`.** `par` is deterministic parallelism. It never changes
  a result, and neither does the run's parallelism in a sequential context. `Control.Concurrent`
  gives concurrency, which a concurrent context sets. Marlow's *Parallel and Concurrent Programming
  in Haskell* draws the same line.
- **Swift's `try` and `await`.** Swift requires `try` before each call that can throw. It requires
  `await` before each call that can suspend. So the program text marks every point where control can
  leave a function and every point where it can wait. This document uses `await` only where a
  computation that causes an effect waits for something that may not end.
- **Trio's cancel scopes.** `with trio.fail_after(𝑡):` cancels its block at the deadline and raises
  `TooSlowError`. Calls inside the block are still written with `await`. Trio cancels only at a
  checkpoint, an `await` that can yield. `try with deadline(𝑡):` stops its block at any point
  outside an external transaction.
- **Haskell's asynchronous exceptions.** `System.Timeout.timeout` throws an exception to a thread at
  any point. `uninterruptibleMask` defers it over a region. An external transaction is such a region
  for a deadline.
- **Koka's `div` effect.** Koka gives a function that may not terminate the effect `div` in its
  type, and infers it. `NonTermination` is the same kind of effect.
- **FRP.** reactive-banana's `reactimate` attaches effects only to an `Event`. A temporal collection
  plays the role of an event.
- **Clock calculus.** Lustre and Lucid Synchrone type each stream with a clock. The clock propagates
  through data and through activation. `Temporal` is a yes or no in place of a clock, and it
  propagates through waits alone. An activation is a wait on the part that puts a key in a domain.
- **Timely dataflow.** An operator that receives a message at time 𝑡 holds a capability for 𝑡. It
  may emit output at 𝑡 only while it holds that capability.
- **LVars.** Kuper and Newton (FHPC 2013) give lattice variables whose reads are threshold reads. A
  feed is one. A threshold on an aggregate would need another.
- **Lock inference.** Autolocker (McCloskey et al., POPL 2006) infers the locks that an atomic
  section needs from the locations it touches. `with external::begin():` infers its locks in the
  same way.
