# Proposed CHL rules for sequencing, time and termination

This document proposes rules for three questions. When does an effect happen? In what order do
effects happen? Which computations may not terminate? Nothing in this document is implemented.

The status markers have the meanings in
[How to read this document](chl-spec.md#how-to-read-this-document-status-markers).
[Changes to other documents](#changes-to-other-documents) lists the sections that these rules
replace.

Each topic states its model first and its consequences after it. The model is the set of rules that
define the constructs. A consequence is behavior that follows from those rules, and it names the
rules that it follows from.

The [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN) presents this proposal section
by section, with interactive examples. Most sections below link to their part of the walkthrough,
and its [status table](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-status) lists the status
of each rule.

## The problem

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-problem).

```python
for order in shop::orders:
    financial_client::authorize(order)
    fulfill(order)
    financial_client::charge(order)
```

Under [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency), these three calls are
unordered, because no data passes between them. `charge` depends on `authorize` only at the bank,
and no data dependency in the program carries that dependency.

Three other rules make order hard to see in the program text:

- **Constructs that the program text does not mark can order a loop.** A write to a `Mut` declared
  outside a loop orders the loop. So does an exception that leaves the body, even one raised three
  calls down. The loop's text shows neither. See [Ordered loops](chl-spec.md#ordered-loops).
- **A top-level external call runs an unknown number of times.** Program start is an event, so a
  call at a module's top level runs. Nothing says whether it runs once per process, once per
  deployed version or once per restart.
- **A loop can wait forever without saying so.** Suppose a first loop writes a `Mut` and iterates a
  source that never terminates. A second loop that continues the same `Mut` never starts.

## Overview

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-overview).

The proposal adds six mechanisms:

- **A computation waits only for the parts of values that it uses.** A value becomes available in
  parts, such as the elements of a collection, so a computation can use one element of a feed before
  the others arrive. In a sequential context, a statement also waits for the effects of the
  statement before it. Temporality and termination are both defined on these waits. See
  [Waits](#waits).
- **Temporality anchors computations in time.** A computation is anchored when it waits for an event
  from outside the program, such as the arrival of an element at a source. An external call, a
  reading and a transaction require the capability `Temporal`, so they run only where an event
  anchors them. Temporality is a property of values, and it propagates from anchored data to every
  computation that uses it. See [Temporal positions](#temporal-positions).
- **The context decides how statements compose.** Every context holds a `Concurrency` capability,
  whose value is `sequential` or `concurrent`. Statements written one after another run in written
  order where it is `sequential`, and concurrently where it is `concurrent`. See
  [Sequential and concurrent contexts](#sequential-and-concurrent-contexts).
- **`InOrder` marks a function whose calls its callers must order.**
  `with concurrency::sequential():` creates an `InOrder`, and `with concurrency::unlimited():`
  removes it. A concurrent context holds no `InOrder`. See
  [Which functions require `InOrder`](#which-functions-require-inorder).
- **`await` marks a call that may not terminate, as `try` marks a call that can raise.** A call may
  not terminate where it waits for the world to respond, as an external call waits for a reply. A
  wait for a computation that never terminates, such as a sum over a server's requests, is an
  error. A deadline stops a block at a yield point after a given time. See
  [Termination](#termination).
- **An external transaction runs a block of external calls across crashes and reloads.** It acquires
  the locks that its calls require. The design is deferred to the next reload redesign. See
  [External transactions](#external-transactions).

`with txn::begin():` is the new spelling of `with begin():`. See [Transactions](#transactions).

Ordering and `Temporal` are independent:

| Operation | Context it needs | Requires `InOrder` | Requires `Temporal` |
| --- | --- | --- | --- |
| Writing a `Mut` | Sequential | No | No |
| A reading | Either | No | Yes |
| An external call | Either | Depends on the API | Yes |

## Sequential and concurrent contexts

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-juxta).

### The context model

#### Juxtaposition

**[Decided]** The `Concurrency` capability decides how juxtaposed statements compose. Statements
written one after another in a block are **juxtaposed**.

1. **Every context holds `Concurrency`, whose value is `sequential` or `concurrent`.** A context is
   **sequential** where the value is `sequential`, and **concurrent** where it is `concurrent`.
2. **In a sequential context, juxtaposed statements run in written order.** The program behaves as
   if `𝑠₁` terminated before `𝑠₂` started. This document writes that composition `𝑠₁ ; 𝑠₂`.
3. **In a concurrent context, juxtaposed statements are unordered.** `𝑠₁` and `𝑠₂` run in either
   order, interleaved or in parallel. This document writes that composition `𝑠₁ | 𝑠₂`.
4. **An iteration of a loop runs after its position exists in the collection that the loop
   iterates.** So every effect in the body runs after the position exists. This holds in both
   contexts.
5. **The run chooses parallelism in either context.** A parallel run must give a result that the
   context allows. In a sequential context, the run executes statements in parallel only where it
   proves that the result is the same as in written order.

The iterations of a loop are juxtaposed in the same way, one for each position of the source, and so
are the elements of a comprehension. In a sequential context, they run in the position order of the
source, which [Ordered loops](chl-spec.md#ordered-loops) defines for each kind of source. A list
uses ascending index. A set or a map uses the order of its key type. A source uses arrival order.

`sequential` and `concurrent` define semantics. The compiler need not keep them at run time.

This table says when each kind of statement terminates:

| Statement | Terminates when |
| --- | --- |
| An external call that returns a reply | its reply has been saved ([durability.md](durability.md#a-call-made-outside-the-program)); without a timeout, the reply may never arrive ([Termination](#termination)) |
| A call to a sink that sends no reply | the sink has released all of its input |
| A `with txn::begin():` block | it has committed; its body must terminate ([Which waits are errors](#which-waits-are-errors)) |
| A call to a function | every effect that it causes has terminated; its result need not be available |
| A loop | every iteration has terminated |

**[Tentative]** **Only a source whose positions are orderable has a position order.** A
concatenation `a ++ b` has none, and neither does a map whose key type is not `Orderable`. In a
sequential context, a loop over such a source is an error if its body writes a `Mut` declared
outside the loop or calls the world, because nothing fixes the order of those effects. If the body
does neither, every order gives the same result, and the loop needs no order. To run one iteration
at a time in any order, write the loop inside `with concurrency::limited(1):`.
[Ordered loops](chl-spec.md#ordered-loops) already requires `Orderable` where the body writes a
`Mut` declared outside the loop. This rule adds calls to the world.

**[Open]** — which data dependencies order effects in a concurrent context. Under
[What a computation uses](#what-a-computation-uses), a use counts before optimization. So a response
that uses a clock reading only as `t - t` still runs after the reading, and no optimization may
change that. That order is stronger than intended. The direction:

- Everything at a position runs after the position exists, by rule 4.
- Within one position, only a sequential context orders effects. The run can order more, and a
  program cannot rely on it.
- Positions already give this order, so the language needs no channel construct for it.

The precise rules are open. So is how they combine with
[Temporality propagates](#temporality-propagates), which follows the same waits.

#### Where `Concurrency` comes from

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-where).

**[Decided]**

1. **A module's top level is concurrent.**
2. **A function body starts with `sequential`.**
3. **A `with` block sets `Concurrency` for its body.** It also supplies and removes capabilities, as
   the table below lists. It changes nothing else in the context. No `with` block supplies
   `Temporal`. Using an anchored element supplies it, as each iteration of a `for` loop over a
   source's stream does. See [Anchors](#anchors).
4. **Every other block takes the `Concurrency` of the block around it, except a `try:` block.** Loop
   bodies take it, and so do the branches of an `if` or a `match`.

| Block | `Concurrency` in its body | Supplies to its body | Removes from its body |
| --- | --- | --- | --- |
| `with concurrency::sequential():` | `sequential` | a new `InOrder` | nothing |
| `with concurrency::unlimited():` | `concurrent` | nothing | `InOrder`, `WriteLock(*)`, and writes to `Mut`s declared outside it |
| `with txn::begin():` | `sequential` | `Transaction` and a new `InOrder` | `RunTransaction` |
| `with txn::begin_external():` | `sequential` | a new `InOrder`, and the locks its body requires | `RunExternalTransaction` |
| `with 𝑐:`, where the function `requires 𝑐: Concurrency` | the caller's value | nothing | nothing |

**[Decided]** **A function that requires `Concurrency` takes its caller's value only inside a
`with 𝑐:` block.** It writes `requires 𝑐: Concurrency`. The requirement is always written and never
inferred, and a trait requirement on a type parameter follows the same rule. See
[Writing requirements and effects](chl-spec.md#writing-requirements-and-effects). The rest of the
body is sequential, as in any function body. So a reader sees in the body, not only in the
signature, where the body takes its caller's `Concurrency`:

```python
def each(xs, f) requires c: Concurrency:
    with c:
        for x in xs:          # concurrent where the caller is concurrent
            f(x)
```

**[Tentative]** **The body of a `with 𝑐:` block must be valid under both values of `𝑐`.** The
compiler checks it once with `sequential` and once with `concurrent`. So the block refuses what a
concurrent context refuses, even where every caller is sequential:

- an exception that escapes a statement;
- a requirement for `InOrder`;
- a write to a `Mut` declared outside the block.

The rules cover a call through a parameter too. So `each`'s parameter `f` takes only a function that
does not raise, does not write a `Mut` declared outside the block, and does not require `InOrder`.
The bound is part of `each`'s type, as an `except` on the clause variables of `f`'s type. See
[Kinds and bounds](chl-spec.md#kinds-and-bounds). A call to `each` that passes a step
([Steps and jobs](#steps-and-jobs)) or a function that can raise is an error at the call.

**[Open]** — checking some of these rules at each call instead. A call fixes `𝑐`. So at each call
where `𝑐` is `sequential`, a `with 𝑐:` block could call a step through a parameter, or let a
parameter's exception escape. The rule above stays until programs show that it is too restrictive.

**[Decided]** **A `try:` block sets `sequential` for its body and its `except` handlers, and
supplies a new `InOrder` that they share.** So the statements and loop iterations in its body run in
written order in every context, and an exception stops the ones after it. A step can be called in
the block in a concurrent context:

```python
for e in events:              # concurrent
    try:
        try step1(e)          # step1 and step2 require InOrder
        try step2(e)
    except Failed:
        handle(e)
```

So a function that calls its steps only inside `try:` blocks is a job, like one that calls them
inside `with concurrency::sequential():`. Two `try:` blocks in a concurrent context each supply
their own `InOrder`, so the steps in one are not ordered with the steps in the other.

#### Which functions require `InOrder`

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-steps).

**[Decided]** `InOrder` is a capability. `requires InOrder` marks a function as meant to be called
from a sequential context.

1. **`requires InOrder` is part of the function's contract, and the function's author chooses it.**
   Neither `AffectWorld` nor `ObserveWorld` implies it.
2. **`InOrder` is inferred like every requirement.** A function that calls a function that requires
   `InOrder` also requires `InOrder`, unless the call is inside a block that supplies an `InOrder`.
3. **Four blocks supply a new `InOrder`.** `with concurrency::sequential():`, `with txn::begin():`
   and `with txn::begin_external():` supply it to their bodies. A `try:` block supplies it to its
   body and its handlers.
4. **`with concurrency::unlimited():` removes `InOrder` from its body.** A module's top level holds
   no `InOrder`.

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

1. **A concurrent context cannot declare or write a `Mut`.** A sequential block nested in a
   concurrent block is still inside the concurrent block, so it cannot write a `Mut` declared
   outside the concurrent block.
2. **A block passes a `Mut`'s final value out as an immutable value.** A `Mut` declared in a block
   is not in scope after the block. A `with concurrency::sequential():` block whose last statement
   reads the `Mut` takes the `Mut`'s final value as its own value. See
   [A block is also the value it computes](chl-spec.md#a-block-is-also-the-value-it-computes). A
   feed contribution also carries the value out.
3. **A `Mut` parameter requires nothing.** Passing `&x` writes `x` at the call, so rule 1 applies at
   the call. See
   [Discharging requirements and effects](chl-spec.md#discharging-requirements-and-effects).
4. **`Read(x)` and `Write(x)` stay in signatures.** They say which `Mut`s a function reads and
   writes. Order does not depend on them.

A cell, `Cell(𝑉, 𝑅)`, is not a `Mut` ([Cells](../src/ccl/design/mutability-model.md#cells)), so rule
1 does not cover it.

#### Transactions

**[Decided]** A transaction keeps its meaning under a new spelling, and its body is sequential.

1. **`with txn::begin():` is the new spelling of `with begin():`.** `txn` names the module that
   supplies `Transaction`, as `concurrency` names the module that sets `Concurrency`. So every
   `with` names the module that sets up its context.
2. **A transaction's body starts with `sequential`.** In the body, the cells that the transaction
   reads and writes behave as `Mut`s.
3. **A transaction requires `Temporal`.** A cell never supplies `Temporal`.
4. **A transaction supplies a new `InOrder` to its body.** The body runs its steps in written order.
   A transaction is atomic and has no side effects, and its commit position places it among the
   other transactions. So the steps in its body need no order from the context around it.

#### Limits on a concurrent context

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-loops).

**[Decided]** `with concurrency::limited(𝑛):` works like `with concurrency::unlimited():`, except
that it allows at most `𝑛` statements, loop iterations and comprehension elements in progress at
once. The `Concurrency` capability holds the limit, so a function that requires `Concurrency` can
use it. The limit is a concurrency limit, which an external API can observe. A limit on worker
threads would be a parallelism limit, and the run chooses parallelism.

```python
for req in server::requests:
    with concurrency::sequential():
        urls = parse_urls(http::get(req.index_url))
        with concurrency::limited(8):
            pages = [http::get(u) for u in urls]   # at most 8 gets at once
        archive::store(pages)                      # after every get has terminated
```

`with concurrency::limited(1):` is not `with concurrency::sequential():`. It runs one statement at a
time, in any order. It holds no `InOrder`, and it refuses writes to `Mut`s declared outside it. A
JavaScript event loop and a single-threaded Rust async executor run tasks in the same way.

**[Open]** — what `with concurrency::limited(𝑛):` counts. A statement in progress can be a call
whose body runs its own statements, and a source can run I/O of its own. So whether two external
calls in the block can be in progress at once depends on the unit that the limit counts. The
guarantee is clearest for external transactions: at most `𝑛` of the block's external transactions
run at once.

**[Open]** — whether a concurrent context nested in another one draws from the enclosing limit. A
limit on calls to an external API needs it to. The slots can then run out: every slot can be held by
a statement that waits for a statement in a nested concurrent context. To prevent that, a waiting
statement would lend its slot. A limit on the calls to one API counts those calls, not the
statements that wait for them. So that limit may belong on the API, as a counted lock beside
`ReadLock(𝑙)` and `WriteLock(𝑙)`.

**[Open]** — a reading of the available parallelism. It is parallelism, not concurrency, and a
program needs it only to choose a concurrency limit. It changes when a deployment scales or reloads,
so a value computed from it differs between runs. Like a clock reading, it would require
`ObserveWorld` and `Temporal`.

#### Interacting sub-expressions in one statement

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-interact).

**[Decided]** In a sequential context, two sub-expressions of one statement that interact must be
ordered.

1. **Two sub-expressions interact where each of them has a footprint.** A footprint is a
   computation's read requirements and effects
   ([Footprints](../src/ccl/design/mutability-model.md#footprints-are-requirements-and-effects)),
   such as `Read(x)`, `ReadCell(𝑝)`, `ObserveWorld`, `Write(x)`, `WriteCell(𝑝)`, `AffectWorld` and
   `Raise`. Only a pure sub-expression interacts with nothing.
2. **The rule does not compare footprints.** Two reads interact, and so do two writes to different
   places.
3. **Two calls that hold the same `InOrder` interact.** The author of each function declared that
   its calls need an order.
4. **Within a statement, four constructs order sub-expressions that have effects.** They are
   short-circuit `and`, short-circuit `or`, conditional expressions, and a call, which waits for
   each argument that causes an effect ([What a computation uses](#what-a-computation-uses)). No
   other construct orders them.

`f(g(x))` is allowed: `f` waits for its argument, so `g` runs first. `h(f(x), g(x))` is an error
where `f` and `g` each have a footprint, because nothing orders the two sibling calls. Write sibling
calls as separate statements. In `k in m.keys() and m[k]! > 0`, the guard makes the lookup valid.

### Consequences of the context model

#### A sequential context

**[Decided]** These follow from `;` and from the places that give `sequential`. See
[The context model](#the-context-model).

- **Every effect runs as if in written order.** This covers writes to `Mut`s, transactions and
  exceptions, not only calls to the world. The data dependencies that `Mut` elimination creates
  order the writes to a `Mut`.
- **The compiler may reorder computations only where no program can observe the reordering.** For
  pure statements, dataflow analysis can prove that a reordering does not change the result.
- **Transactions commit in written order, also where they are in different realms.** A cell's
  history is observable, so reordering two transactions can change what a program observes.
- **Calls to the world run in written order, whether or not the function requires `InOrder`.** In a
  sequential context, a call that causes `AffectWorld` or requires `ObserveWorld` starts after the
  statement before it terminates. The compiler cannot prove that another order leaves the world in
  the same state.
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
written order, and it makes each order a sequence of its own. See [Steps and jobs](#steps-and-jobs).
Without the block, the loop body takes `concurrent` from the top level. Then, if `authorize` and
`charge` require `InOrder`, the loop is an error, because a concurrent context holds no `InOrder`.
If they do not, the three calls run concurrently. A loop body that calls one function, such as
`handle(order)`, needs no block, because a function body starts with `sequential`.

#### A concurrent context

**[Decided]** These follow from `|`, from the places that give `concurrent`, and from what
`with concurrency::unlimited():` removes. See [The context model](#the-context-model).

- **A concurrent context holds no `InOrder`.** A module's top level holds none, and
  `with concurrency::unlimited():` removes it from its body.
- **`with concurrency::unlimited():` keeps every capability that it does not remove.**
  `Transaction`, `Temporal` and `ReadLock(𝑙)` are examples.
- **A call to a function is one statement, whatever its body holds.** The body has a context of its
  own.
- **In a concurrent context, nested loops all run their iterations concurrently.** A loop body takes
  the `Concurrency` of the block around it.
- **A concurrent block can read a `Mut` in scope.** The whole block runs at one point in the
  enclosing sequence, so the `Mut` has one value throughout the block.
- **A `with concurrency::sequential():` inside a concurrent block starts a new sequence.** Its steps
  are ordered with each other, and with no step outside the block. The block does not restore what
  `with concurrency::unlimited():` removed.

#### What `InOrder` guarantees

**[Decided]** These follow from the places that supply and remove `InOrder`. See
[Which functions require `InOrder`](#which-functions-require-inorder).

- **A call to a function that requires `InOrder` is ordered with every other call that holds the
  same `InOrder`.** A concurrent context holds no `InOrder`. So every context between the block that
  creates the `InOrder` and the call is sequential, and each juxtaposition between them runs as `;`.
  Nesting inside some `with concurrency::sequential():` is not enough, because a
  `with concurrency::unlimited():` in between removes the `InOrder`.
- **A requirement for `InOrder` that reaches a concurrent context is an error.**
- **Where an `InOrder` holds, `Concurrency` is `sequential`.** Three places give `concurrent`: a
  module's top level, `with concurrency::unlimited():` and `with concurrency::limited(𝑛):`. None of
  them leaves an `InOrder` in its body. So `requires Concurrency, InOrder` means the same as
  `requires InOrder`, and an author has no reason to write both. The pair appears in an inferred
  signature, where a function that requires `Concurrency` calls a step outside its `with 𝑐:` block.
  Inside the block, no call requires `InOrder`. See
  [Where `Concurrency` comes from](#where-concurrency-comes-from).
- **`InOrder` does not set the order of statements.** A function body is sequential whether or not
  the function requires `InOrder`. An inferred `InOrder` can cause an error at a concurrent context,
  and it changes nothing else.

#### Steps and jobs

**[Decided]** A function's signature records whether its callers must order its calls. This follows
from [Which functions require `InOrder`](#which-functions-require-inorder).

- **A step requires `InOrder`.** Its caller calls it where an `InOrder` holds. The call is ordered
  with the other calls that hold the same `InOrder`.
- **A job does not require `InOrder`.** A job calls its steps inside
  `with concurrency::sequential():`, inside a `try:` block or inside a transaction, each of which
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

Both bodies run in written order. The `with concurrency::sequential():` block decides the contract,
not the order.

In a sequential context, every call to the world is ordered, including a call to a job. In a
concurrent context, calls to jobs run concurrently. So two jobs that interact only through the
world, such as `purchase` and a `send_receipt` written the same way, are ordered only where a
sequential context juxtaposes them.

#### Loops

**[Decided]** These follow from the juxtaposition of a loop's iterations. See
[Juxtaposition](#juxtaposition).

- **In a concurrent context, a loop body writes no `Mut` declared outside the loop, does not require
  `InOrder`, and lets no exception escape.** The body takes `concurrent`. See
  [Exceptions and loop order](#exceptions-and-loop-order).
- **A sequential context does not change a loop's result.** The compiler can run the iterations of
  `total += x` in parallel where it proves that the result is the same.
- **No loop needs a header that sets its order.** `with concurrency::unlimited():` around a loop
  asserts that its iterations need no order. The compiler checks the assertion, because a concurrent
  context refuses writes to `Mut`s declared outside it.
- **A std function can order its calls like a loop.** A std function that requires `Concurrency` and
  applies a function to each element of a collection orders its calls where its caller is
  sequential.

**[Tentative]** A group-by gives order within each group of equal keys, and no order across groups:

```python
for sku -> reqs in groupby(requests, \r -> r.sku):   # SKUs run concurrently
    with concurrency::sequential():
        for r in reqs:                                 # in order within one SKU
            reserve(r)
```

#### Transactions in sequential and concurrent contexts

**[Decided]** These follow from the rules under [Transactions](#transactions).

- **In a sequential context, two juxtaposed transactions commit in written order.** In a concurrent
  context, they stay unordered.
- **A step called inside a transaction holds the transaction's `InOrder`.** So a transaction in a
  concurrent context can call a step, and the step is ordered with the other steps in the body. A
  transaction refuses `AffectWorld`
  ([durability.md](durability.md#transactions-are-keyed-by-their-site-and-position)), so the steps
  that it calls write cells or send outputs. An output inside it is sent only if the transaction
  commits. See [Output outside the program](chl-spec.md#output-outside-the-program). An external
  transaction can also call a step that affects the world.
- **A concurrent context inside a transaction writes no cell.** The transaction's cells behave as
  `Mut`s. Concurrent writers of shared state each run their own transaction inside a concurrent
  context.
- **A configuration lookup reads a cell inside a transaction that an event triggered.** A cell never
  supplies `Temporal`.

#### Moving code into and out of functions

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-moving).

**[Decided]** These follow from the places that give `sequential` and `concurrent`. See
[Where `Concurrency` comes from](#where-concurrency-comes-from).

- **Moving statements from a concurrent context into a function body orders them.** The body starts
  with `sequential`, so `𝑠₁ | 𝑠₂` becomes `𝑠₁ ; 𝑠₂`. Every run of `𝑠₁ ; 𝑠₂` in which `𝑠₁` terminates
  is also a run that `𝑠₁ | 𝑠₂` allows. So the move removes concurrency, and the program cannot
  produce a result that it could not produce before.
- **Where `𝑠₁` never terminates, the compiler reports the move.** In `𝑠₁ ; 𝑠₂`, `𝑠₂` waits for
  `𝑠₁`, and in `𝑠₁ | 𝑠₂` it does not. So moving a loop over a server's requests from a module's
  top level into a function body, before another statement, is an error. A call that may not
  terminate is written with `await` in both contexts, so the move changes no mark. See
  [Termination](#termination).
- **A function that requires `Concurrency` keeps the meaning of the statements moved into it.** The
  statements go inside its `with 𝑐:` block, which takes its caller's `Concurrency`. So statements
  moved out of a concurrent context stay concurrent.
- **A concurrent context shows the change.** Statements moved from a block in a concurrent context
  into one function become one call, which is one statement of the block. See
  [A concurrent context](#a-concurrent-context).
- **Moving statements from a function body into a concurrent context removes their order.** A call
  to a step is then an error, because a concurrent context holds no `InOrder`. Calls to jobs run
  concurrently, which the jobs' contracts allow. See [Steps and jobs](#steps-and-jobs).

**[Decided]** The language server has an action that extracts selected statements into a function.
When the statements are in a concurrent context, the action writes `requires c: Concurrency` on the
new function and puts its body in a `with c:` block.

## Exceptions

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-exceptions).

### The exception model

#### Marking a call that can raise

**[Decided]** A call to a function that can raise is written with `try`, as in Swift. The marker
shows the reader where control can leave.

```python
if enabled and try validate(req):
    accept(req)
```

- **A call that can raise and is written without `try` is an error.** The rule covers a call through
  a callback whose type says that it can raise.
- **`try` is required even where the compiler could infer it.** `&` is required at a borrow in the
  same way.

**[Tentative]** **A call that can raise only through a parameter is not marked.** In
`def apply(f, x): f(x)`, `f(x)` has no `try`. `apply` causes whatever `f` causes, and the caller
writes `try apply(validate, req)` where the function that it passes can raise. The marks are checked
against the inferred effects and do not change them. `await` treats a call through a parameter the
same way. See [Marking a call that may not terminate](#marking-a-call-that-may-not-terminate).

**[Tentative]** The `try` marker coexists with the `try:` handler block. See
[Exceptions](chl-spec.md#exceptions). The token after `try` tells them apart: a `:` opens the block,
and no expression starts with `:`. Inside the block, a call that can raise is still written with
`try`, as a call in Swift's `do` block is. `try` before a `with` marks a deadline block, from which
`Timeout` can leave. See [Deadlines](#deadlines).

**[Decided]** **A `try` marker can carry its own handlers.** `try 𝑒 except 𝑇: ℎ` catches the
exceptions of `𝑒` in the same statement, as a `try:` block around that one statement would. So a
concurrent context catches one call's exception without a `try:` block:

```python
for o in shop::orders:                          # concurrent
    try charge(o) except Declined: refund(o)    # each order catches its own exception
```

The exact syntax is open.

#### Exceptions and loop order

**[Decided]** **No exception escapes a statement in a concurrent context.** In `𝑠₁ | 𝑠₂`, each
statement catches every exception that it can raise. So `Raise` is used only in a sequential
context, and the context orders it, not the effect. A concurrent context needs no rule for which of
two exceptions escapes, or for whether the effects of `𝑠₂` happen when `𝑠₁` raises. To catch the
exceptions of several statements in a concurrent context, a program puts them in a `try:` block,
whose body is sequential.

**[Decided]** **The iterations of a loop are such statements.** So a loop whose body lets an
exception escape is an error in a concurrent context, as a loop that writes a `Mut` declared outside
it is. A comprehension whose element lets an exception escape follows the same rule. An exception
that the body catches does not count.

### Consequences of the exception model

**[Decided]** These follow from the rules under [The exception model](#the-exception-model).

- **In `enabled and try validate(req)`, `validate` can raise only where `enabled` is true.** The
  exception propagates to the nearest enclosing `except` that matches it.
- **A handler around a loop sees every iteration before the one that raised, and none after it.**
  This holds even where the `try:` block is in a concurrent context, because the block's body is
  sequential. See [Where `Concurrency` comes from](#where-concurrency-comes-from).

Some programs need every iteration to run and every failure to be kept. Such a program calls a std
function, `try_each`, instead. `try_each` applies a function that can raise to each element. It
returns a collection over the same positions, and each position holds its element's result or
exception. The name `try_each` is a placeholder.

```python
outcomes = try_each(orders, charge)    # one result or exception per order
```

Over an unbounded source, the collection is live.

## Waits

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-waits).

### The wait model

#### Parts of a value

**[Decided]** A value becomes available in **parts**. A part becomes available all at once, and
different parts of one value can become available at different times. So a computation can use one
part of a value before the others are available. Waits hold between parts, and the language tracks
no finer granularity.

| Value | Parts |
| --- | --- |
| A scalar, such as an `Int` or a `String` | The whole value |
| A record or a tuple | The parts of each field |
| A variant, including an `Option` | The tag, then the parts of the payload |
| A collection `𝐷 \|=> 𝑉` | Its domain parts, and for each key of `𝐷`, the parts of its element |
| A function value `𝐴 => 𝐵` | Its result at each argument |

- **A domain is a type, not a value, so it has no parts of its own.** A collection over `𝐷` has a
  **domain part** for each key that `𝐷` can hold, which says whether the key is in `𝐷`. Where the
  type fixes `𝐷`, the collection has no domain parts.
- **A collection terminates when every one of its parts is available.** Its termination is not a
  part of its own.
- **A collection that may lack an element at a key has optional mappings.** Its type is
  `𝐷 |=> Option(𝑉)`, and an absent element is a mapping whose tag is `None`. This is the
  collection's denotation.
  [6.3 Direction: collection types](chl-spec.md#63-direction-collection-types-decided) describes its
  runtime representation, a sum over the keys that are present.
- **A source's domain is known only at run time.** Standard input's domain is a `UIntRange` whose
  upper bound the compiler does not know. Each domain part of `stdin::lines` says whether one
  position is in the domain. [Temporality propagates](#temporality-propagates) gives the events that
  make those parts available.

A feed's name denotes its final collection
([8.4 Deferred collections](chl-spec.md#84-deferred-collections)). Each of its elements reaches a
consumer when that element's parts are available.

**[Open]** — which keys a domain can hold. A collection has a domain part for each of them, so the
rules need a type above each domain. That type decides two things: the keys that a lookup with an
`Option` result accepts, and whether such a lookup waits or is known at compile time. The compiler
would have to choose that type, and choosing it is not straightforward. One candidate is the key
type, where its equality is defined.

**[Open]** — how a program names a source's domain. Each source has its own domain, which could be a
type in the module that holds the source. It resembles the witness of a sum such as
`Σ (𝐷 : UIntRanges). 𝐷 ⤇ 𝑇`, except that the program has only one domain of that type.

**[Open]** — whether a function value has a part for each argument, as its tiling does in
[Instances](operational-semantics/semantics.md#instances), or is one part.

#### What a computation waits for

**[Decided]** A computation **waits** for a part when it cannot run before the part is available. It
waits for another computation when it cannot run before the other one terminates. A computation
waits in only two ways:

1. **In `𝑠₁ ; 𝑠₂`, `𝑠₂` waits for `𝑠₁` to terminate.** A statement terminates when its effects have
   terminated, as the table under [Juxtaposition](#juxtaposition) says. So `𝑠₂` does not wait for
   the values that `𝑠₁` computes, and it can use their parts as they become available. In a
   sequential context, each iteration of a loop waits for the iteration before it in the same way.
2. **A computation that uses a part of a value waits for that part.** This is data dependence, and
   it holds in both contexts. A computation that uses one part of a value does not wait for the
   other parts.

`𝑠₁ | 𝑠₂` adds no wait, so in a concurrent context only data dependence makes a computation wait.
[Temporal positions](#temporal-positions) and [Termination](#termination) are both defined on this
relation.

An operation makes a part of its result available once the available parts of its inputs determine
that part. The operation's definition says when they do. The part waits for the parts that determine
it. Where different sets of parts can determine it, the part waits, in each run, for the set that
made it available. For example:

- **`len(𝑐)` is available once its domain parts determine `|𝐷|`.** That can be before any element of
  `𝑐` is available.
- **A lookup of an absent element is available once the element's tag is known to be `None`.** It
  does not wait for the other mappings.

**[Tentative]** A result is available before the whole of its input only through operations that are
homomorphisms
([Streaming via Homomorphisms](operational-semantics/semantics.md#streaming-via-homomorphisms)).
Each of them makes a part of its result from particular parts of its input. Per-element computation
is one: a comprehension's element at `𝑘` waits only for the parts of its input at `𝑘`. `len` over a
collection whose domain is known only at run time is another, because it reads only the domain. An
aggregate returns a scalar, which is one part. So an expression that uses an aggregate's result
cannot terminate before the aggregate does: `len(stdin::lines) > 10` waits for standard input to
terminate.

**[Open]** — the limits of early termination, and how the types make them explicit. A feed is an
LVar (Kuper and Newton, FHPC 2013), and a read of one of its elements is a threshold read
([Other merge laws](../src/ccl/design/mutability-model.md#other-merge-laws)). A threshold on a count
or a sum would need an LVar of its own, in another lattice, and its type would show it.
[Membership expressions](chl-spec.md#membership-expressions-decided) is a case to settle: it answers
`true` once an equal item is present, before the collection is final.

#### What a computation uses

**[Tentative]** A computation waits for what it uses. These rules define use:

1. **Use is defined on the program after inlining, and before optimization.** So a call does not
   wait for a pure argument that the function's body does not use. Whether an optimization that
   removes a use, such as rewriting `x - x` to `0`, also removes the wait is open. See
   [Juxtaposition](#juxtaposition).
2. **A computation waits only for what it uses on the path that it takes.** A branch that is not
   taken adds no wait.
3. **An effect causes no order.** Effects are ordered only by a sequential context, by positions,
   by data dependence, and by the four constructs under
   [Interacting sub-expressions in one statement](#interacting-sub-expressions-in-one-statement).
4. **The computation that stores an element of a collection makes the element's parts available.**

These computations wait as follows:

| Computation | Waits for |
| --- | --- |
| An iteration of a `for` loop or a comprehension at key `𝑘`, including everything in its body | The part that says `𝑘` is in the domain, whether or not the body uses the element at `𝑘` |
| An `if`, `match`, `and` or `or` | The condition, matched value or operands that select the path |
| A call | Each argument that causes an effect, whether or not the body uses it |
| A call through a function value that inlining does not resolve | The function value, as a `match` waits for the value that it matches |
| The body of a closure | Each captured value that the body uses. The body runs at the position of the call |
| A read of a `Mut` or a cell | The writes that it reads |
| `final(x)` ([8.6 `await_final`](chl-spec.md#86-await_final)) | The termination of every writer of `x` |

## Temporal positions

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-anchors).

### The temporal model

#### Anchors

**[Decided]** An external call, a reading and a transaction run only after an event from outside the
program. The capability `Temporal` says that a computation runs after such an event.

1. **An event anchors the computations that it triggers.** A request that reaches a server is an
   event. An event happens before every part and every computation that it anchors.
2. **An external call, a reading and a transaction require `Temporal`.** `Temporal` holds where at
   least one event anchors the computation.
3. **Iterating a collection discharges `Temporal` at each key whose domain part is anchored.** A
   `for` loop over a source's stream discharges `Temporal` for the loop body. A comprehension over
   it discharges `Temporal` for the element. [Temporality propagates](#temporality-propagates)
   extends this rule to every use of an element.
4. **No event anchors the top level.** Program start is not an event, but a source can give an event
   at each start. std provides two such sources: `sys::start` gives an event at each start of the
   run, and `sys::version_start` gives an event for each deployed version. Both names are
   placeholders.

Events include the arrival of an element at a source and the termination of a source's stream. A
computation is anchored by zero or more events. Every domain part of a source's stream is anchored.

`Temporal` is separate from `AffectWorld` and from `InOrder`. No construct discharges `AffectWorld`.
See [Output outside the program](chl-spec.md#output-outside-the-program).

Four properties are separate. A call may have to wait for an event. Parts of an argument may have to
be anchored. A call may terminate only after an event. A call's result may be anchored.
[Temporal requirements and effects](#temporal-requirements-and-effects) gives a form for each.

#### Temporality propagates

**[Decided]** An event anchors everything that waits for it.

1. **An event makes parts available.** The arrival of an element at a source makes available the
   domain part for the element's position, and the parts of the element. The termination of a
   source's stream makes available the domain parts that say no later position is in the domain.
2. **An event anchors every part and every computation that waits for it, directly or through other
   computations.** A computation waits for an event when it waits for a part that the event makes
   available. [Waits](#waits) defines what a computation waits for. So a computation runs after
   every event that anchors it.
3. **Temporality propagates through parts.** It propagates from a computation to the parts that it
   makes available, and from those parts to every computation that uses them. So the termination of
   standard input anchors `len(stdin::lines)`, even where no line arrives.

Each part is anchored or not on its own. A feed fed in a loop over a source and also at the top
level has anchored domain parts only at the positions from the loop.

A membership test is anchored where the collection that it tests is anchored. `k in active` waits
for domain parts of `active`, so it is anchored even where `k` comes from a literal list.

A function body waits for a parameter only where it uses the parameter:

```python
def notify_user(user, msg):
    http::post(user.url, msg)    # anchored by the call's position, by user.url or by msg

def ping(user):
    http::post("/ping", "")      # anchored only by the call's position
```

#### Positions are domains

**[Tentative]** This document treats a position as a domain.
[Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program) defines the position
of an evaluation: at the top level, it is the run's start, and each loop around the evaluation
extends it by one iteration. [3.7 Feed operator `<<`](chl-spec.md#37-feed-operator-) holds each
contribution of a feed at its position, so a feed's keys are positions. As a domain, the top level's
position is `()`, and each loop extends the enclosing position with the domain of the collection
that it iterates.

Two operations convert between control and data:

- **Iteration turns data into control.** `for x in c` extends the position with a key of the domain
  of `c`.
- **`<<` and comprehension results turn control into data.** They store a value at the current
  position, which becomes a key of the collection's domain.

#### Temporal requirements and effects

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-check).

**[Decided]** A signature states each of the four properties under [Anchors](#anchors) in its own
form:

| Form | Meaning |
| --- | --- |
| `requires Temporal` | Each call waits for an event |
| `requires IsTemporal(𝑝₁, …, 𝑝ₙ)` | The parts at every listed place are anchored, or the call waits for an event |
| `causes Temporal` | Each call terminates only after an event |
| A temporal result | Every part of the result is anchored |

- **`IsTemporal` lets a function be called where no event anchors the call.** The function creates
  its temporal context by iterating the arguments that it requires to be anchored. A std function
  that appends each element of a collection to a log requires `IsTemporal` of the collection, so a
  module's top level can call it with a source's stream.
- **`causes Temporal` makes what follows a call temporal.** In a sequential context, the statements
  after the call wait for it to terminate, so they wait for an event. The compiler infers
  `causes Temporal` where every path through the body waits for an event. An `if` causes `Temporal`
  where every branch does. A function that waits for an event on some paths only does not cause
  `Temporal`.
- **A function's result is temporal or not.** A signature does not state that one part of the result
  is anchored, or that the result is anchored only where some arguments are. A requirement does not
  state that arguments must be anchored together in some combination.

Each argument of `IsTemporal` is a **place**. It starts at a parameter, and `.f` and `[k]` select a
field or an entry, as in a footprint
([Footprints](../src/ccl/design/mutability-model.md#footprints-are-requirements-and-effects)).
`IsTemporal(xs)` covers every part of `xs`, including its domain parts. `IsTemporal(r.body)` covers
one field of `r`, and `IsTemporal(xs[3])` covers one entry of `xs`. A collection is anchored where
every one of its parts is anchored. The name `IsTemporal` is a placeholder.

An anchored collection's emptiness is anchored. So a loop over an anchored collection terminates
only after an event, even where the collection is empty. The emptiness of a collection that is not
anchored is not anchored.

`requires Temporal` and `causes Temporal` share a name, because requirements and effects share one
namespace today.

Requirements and capabilities share one `requires` clause. Writing a requirement states a contract:

```python
@Builtin
def post(url: String, body: String) -> String requires InOrder, Temporal, ObserveWorld
    causes AffectWorld

def append_all(xs) requires IsTemporal(xs):    # causes Temporal, inferred
    for x in xs:               # each iteration waits for an anchored domain part of xs
        log::append(x)         # appends a line to a log outside the program

append_all(server::requests)   # allowed at the top level: the argument is anchored

for r in server::requests:
    append_all(["a", "b"])     # allowed: the call waits for the event that produced r
```

The names `append_all` and `log::append` are placeholders.

**[Open]** — splitting the namespaces of requirements and effects, or giving `causes Temporal`
another name.

**[Open]** — the spelling of a temporal result. It is a guarantee about the result, not a
requirement on the caller, so it may not belong in `requires`.

#### How the compiler checks `Temporal`

**[Decided]** The compiler proves `Temporal` for each effect on every path on which the effect runs.
The check is exact within a function body, and it uses only signatures across calls.

1. **Within a function body, the check follows every wait.** It follows waits through the closures
   that the body defines. Where branches merge, a value is anchored where the condition is anchored,
   or where the value of every branch is anchored.
2. **At each call, the check uses only what the callee's signature states.** This covers a call to a
   function of the same module, of another module, and through a module parameter. A call through a
   function value that inlining does not resolve uses the requirements in the value's function type
   in the same way. So `cambra check` on one module and a run accept the same programs.
3. **The compiler infers a signature for every function.** It infers `requires Temporal`,
   `causes Temporal` and a temporal result, in the forms under
   [Temporal requirements and effects](#temporal-requirements-and-effects), as it infers a `causes`
   clause. In the example under [Temporality propagates](#temporality-propagates), `notify_user` and
   `ping` both infer `requires Temporal`. A call to either one in a loop over a source's stream
   satisfies it.
4. **An author writes `IsTemporal`.** The compiler checks the body with the listed places anchored.
   An effect that those places do not anchor still needs `requires Temporal`.
5. **`requires Temporal` and every `IsTemporal` requirement hold at a call that waits for an
   event.** Everything in such a call runs after that event, so the call's effects are anchored even
   where its arguments are pure data.

A call at a temporal position waits for the events that anchor the position's keys. In a sequential
context, a call after a statement whose effects wait for an event waits for that event too, and so
does a statement after a call that causes `Temporal`.

A function's result is temporal where every part of it is anchored at every call that satisfies the
function's requirements. Nothing else about temporality crosses a function's boundary.

**[Decided]** The first implementation states `Temporal` with requirements and capabilities, and it
checks them with the machinery that checks the other requirements. The compiler infers them, and it
need not show an inferred requirement to the author. If the check within a module needs more than
requirements can state, it can become an analysis of its own there. The requirements would then
appear only on public functions.

**[Open]** — how anchoring through a call's position combines with anchoring through its arguments.
A function that iterates a collection and calls the world can be called with an anchored
collection, or at a position that an event already anchors. `IsTemporal` accepts both, by rule 5
above. Whether the data flow of anchoring through branches, closures and aggregates fits in
requirements has not been checked. Prototypes will compare the check above with a separate analysis
within a module.

#### Declaring a source or a sink

**[Tentative]** Opening a source and binding a sink are allowed at the top level, because neither
happens at a point in time:

- **Opening a source declares a stream.** The event that produced each element of the stream anchors
  that element.
- **Binding a sink sends each element of a feed at that element's position.** Each send waits for
  the part that puts its element's key in the feed's domain. So every domain part of the feed must
  be anchored, and a sink bound to a feed that is fed at the top level is an error.

The spec gives opening a source `ObserveWorld` and binding a sink `AffectWorld`, the same effects as
a reading and a call. See [7.3 Sources](chl-spec.md#73-sources). **[Open]** — whether `AffectWorld`
and `ObserveWorld` split into a declaration and an occurrence, or whether the declarations get a
requirement of their own.

### Consequences of the temporal model

#### When an anchored effect runs

**[Decided]** These follow from the rules under [Anchors](#anchors).

- **An effect runs once at each position at which it is evaluated, after every event that anchors
  it.** See [Positions are domains](#positions-are-domains).
- **Pure code need not be anchored.** It gives the same result whenever it runs, so the compiler may
  run it early, late or more than once. Time matters only where a value reaches an effect.
- **The top level is not temporal.** A program that acts at startup iterates a source of startup
  events:

```python
for _ in sys::start:
    log::info("started")
```

#### How temporality propagates

**[Decided]** These follow from [Temporality propagates](#temporality-propagates) and from the waits
under [What a computation uses](#what-a-computation-uses). Temporality propagates only through
waits.

- **The event that produced `r` anchors everything in the body of `for r in server::requests:`.**
  This includes calls whose arguments do not mention `r`. An iteration at key `𝑘` waits for the part
  that says `𝑘` is in the domain, and the arrival of `r` makes that part available.
- **A loop over a feed is anchored by the events that anchor the feed's positions, although the loop
  is written elsewhere.** `<<` makes each key of the feed available at its position, and the loop
  waits for the feed's domain parts.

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

#### What the `Temporal` requirements give

**[Decided]** These follow from the forms under
[Temporal requirements and effects](#temporal-requirements-and-effects) and from the check under
[How the compiler checks `Temporal`](#how-the-compiler-checks-temporal). The rules reject these
calls:

```python
purchase(fixed_order)          # error: purchase requires Temporal; position () is not temporal
for u in ["a", "b"]:           # position 0..2: not temporal
    with concurrency::sequential():
        http::post(u, "")      # error
```

Suppose `out` in the example under [How temporality propagates](#how-temporality-propagates) were
also fed at the top level. Then one of its sites would have the position `()`. The domain part at
that position would not be anchored, and the error would appear at `notify`.

Temporality passes through a call's result only where the function's result is temporal:

```python
def tagged(D, xs: D |=> T) -> D |=> (T, Tag): ...
```

The result of `tagged` is anchored only where its argument is. A signature does not state that
condition, so the result is not temporal. A loop at the top level over `tagged(server::requests)`
that calls the world is an error. Written with `requires IsTemporal(xs)`, `tagged` has a temporal
result, and the loop is allowed. Inside a loop over a source's stream, the
position anchors the calls either way.

`either`, below, infers `requires Temporal`. So a call `either(flag, a, b)` must wait for an event,
even where `flag` is anchored. Written with `requires IsTemporal(c)`, `either` can be called at the
top level with an anchored `flag`. So moving statements into a function can change which programs
the check accepts.

```python
def either(c, x, y):          # infers requires Temporal
    if c:
        http::post(x, "")
    else:
        http::post(y, "")
```

An aggregate waits for the parts of its input that determine it. So the events that made those parts
available anchor the aggregate, and a call that uses the aggregate runs after them. See
[Temporality propagates](#temporality-propagates).

## Termination

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-await).

### The termination model

#### What terminates

**[Decided]** Termination is a property of a computation, such as a call, a loop or a block. It is
not a property of a value. Each computation is in one of three cases:

1. **It terminates.**
2. **It never terminates.** Where another computation waits for it, the program is an error. A sum
   over a server's requests never terminates, because the requests never end.
3. **It may not terminate.** It waits for the world to respond to the program, and nothing bounds
   how long the response takes. An external call that waits for a reply is one. Such a computation
   causes `NonTermination`.

`NonTermination` records that no deadline bounds a wait for the world yet. The code around the call
chooses where to put the deadline. See [Deadlines](#deadlines).

**[Tentative]** Whether a collection ends decides which computations never terminate. A collection
is **bounded** where every one of its domain parts becomes available in finite time, and
**unbounded** otherwise. The compiler derives it from how the program computes the collection, by
the table below. No program declares it. std declares it for each source.

| Collection | Bounded where |
| --- | --- |
| A source's stream | std declares that the stream ends. A server's requests never end |
| A collection whose type fixes its domain, such as a literal list | Always |
| A comprehension, with or without a filter | Its input is bounded |
| A concatenation | Both sides are bounded |
| A feed | Every loop around each site that feeds it iterates a bounded collection |
| A group-by, and each of its groups | Its input is bounded |

**[Tentative]** These rules decide which computations never terminate and which may not terminate:

1. **A computation that waits for every domain part of an unbounded collection never terminates.**
   A loop, an aggregate and `len` are such computations. So is `final(x)` where a loop over the
   collection writes `x`.
2. **A computation that waits for one part of an unbounded collection may not terminate.** A lookup
   at a key and a membership test are such computations. The part can arrive, but nothing bounds
   when. A program that sends a request on a sink and looks up the reply in a source waits in this
   way.
3. **An external call that waits for a reply may not terminate, unless the API sets a timeout
   itself.** std declares `NonTermination` on each such API.
4. **A function whose body may not terminate causes `NonTermination`.** The compiler infers it like
   every effect. A function that calls a parameter causes what the argument causes, as for `Raise`.
5. **A signature lists the parameters that must be bounded for a call to terminate.** The compiler
   infers the list. A call with an unbounded argument for a listed parameter never terminates. `sum`
   lists its collection. A call's result is bounded where its arguments for the listed parameters
   are bounded.

**[Open]** — how a signature spells the list under rule 5.

**[Open]** — which `while` loops and which recursive calls cause `NonTermination`. The language has
neither yet.

#### Marking a call that may not terminate

**[Decided]** A call that causes `NonTermination` is written `await 𝑓(…)`, as a call that can raise
is written `try 𝑓(…)`. See [Marking a call that can raise](#marking-a-call-that-can-raise). The
marker shows the reader where the program can wait for the world.

```python
def deploy(build):
    cluster::start(build)
    await check_ready(build)     # waits for a ready report, which may never arrive
    traffic::shift(build)
```

- **A call that causes `NonTermination` and is written without `await` is an error.** The rule
  covers a call through a callback whose type says that it causes `NonTermination`.
- **`await` is a marker.** `await 𝑓(𝑥)` has the value of `𝑓(𝑥)`, and it adds no wait.
- **One `await` marks one call.** A use of the call's result needs no mark of its own, and neither
  does a statement that waits for the call. In `t = await quote(order)` followed by
  `reply(r, t)`, the reply is not marked.
- **A loop or a block that holds a marked call carries no mark of its own.** A loop around
  `try 𝑓(𝑥)` carries none either.

**[Tentative]** **A call that may not terminate only through a parameter is not marked.** In
`def each(xs, f): for x in xs: f(x)`, `f(x)` has no `await`. `each` causes whatever `f` causes, and
the caller writes `await each(hosts, ping)` where `ping` causes `NonTermination`. The rule for `try`
is the same. See [Marking a call that can raise](#marking-a-call-that-can-raise).

**[Tentative]** A body may still mark a call that the rule above leaves to the caller, as in
`await f(x)` inside `each`. See [Which waits are errors](#which-waits-are-errors).

**[Tentative]** A lookup or a membership test that may not terminate is written with `await`, as a
call is.

`await_final(x)` becomes `final(x)`, a call that causes `NonTermination` where a writer of `x` may
not terminate. Such a call is written `await final(x)`.

#### Deadlines

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-deadlines).

**[Decided]** A deadline stops a block that has not terminated by a given time.

1. **`try with deadline(𝑡):` runs its block until the block terminates or until the time `𝑡`.** If
   the block has not terminated at `𝑡`, the block stops at its next yield point and raises
   `Timeout`. The block terminates either way, so it does not cause `NonTermination`: a deadline
   discharges `NonTermination`.
2. **`try` marks the block as a place where control can leave.** `Timeout` can leave from any yield
   point in the block, and the block is not a call. So `try` goes on the block, as it goes on a call
   that can raise. See [Marking a call that can raise](#marking-a-call-that-can-raise).
3. **A deadline stops its block only at a yield point.** The run places the yield points, so the
   program text does not show them. A function that the block calls can stop at one of them. A
   handler of `Timeout` sees the writes that the block made before it stopped.
4. **A transaction has no yield point inside it.** So a deadline never stops a `with txn::begin():`
   transaction or an external transaction partway. If the deadline passes during a transaction, the
   transaction runs to its end, and the block stops at the next yield point after it. Every
   transaction body must terminate, so the block does stop. See
   [Which waits are errors](#which-waits-are-errors). Calls to the world that must all run once one
   of them runs go in an external transaction.
5. **At each yield point, the run checks every deadline around it.** If one has passed, it stops its
   block. If several have passed, the outermost one stops its block, and only its handler runs. So
   the soonest deadline stops its block, unless a deadline around it has also passed by the next
   yield point.
6. **`await` is still written inside a deadline.** The mark shows where the block can wait until the
   deadline, as a call that can raise is still written with `try` inside a `try:` block.

```python
def deploy(build):
    cluster::start(build)
    try with deadline(minutes(10)):  # raises Timeout after 10 minutes
        await check_ready(build)     # still marked inside the deadline
    traffic::shift(build)
```

This `deploy` gives up after 10 minutes. It does not cause `NonTermination`. It causes
`Raise(Timeout)`, so a call to it is written `try deploy(build)`. The names `deadline`,
`Timeout` and `minutes` are placeholders.

**[Tentative]** **A deadline around a concurrent block stops each statement of the block at that
statement's next yield point.** The block then raises one `Timeout`, which merges the `Timeout`s of
its statements.

**[Tentative]** **A lint reports a deadline inside an external transaction that is later than a
deadline around the transaction.** The transaction runs to its end, so the outer block can wait
until the inner deadline. The lint is not part of the first implementation.

**[Open]** — where the run places yield points. One candidate is a yield point between two
statements that cause effects in a sequential context. Each yield point adds a branch to the
operator graph, so a yield point inside a fused computation costs CPU time.

#### Which waits are errors

**[Tentative]**

1. **A missing `await` is an error.** Report the call and why it may not terminate. At
   `check_ready(build)`, report "`check_ready` waits for a ready report from the cluster, which may
   never arrive. Write `await check_ready(build)` to mark the wait."
2. **An `await` on a call that cannot cause `NonTermination` is an error.** Report that the `await`
   marks no wait, and why. A call through a parameter can cause `NonTermination`, because its
   argument can, so `await f(x)` inside `each` is allowed.
3. **A wait for a computation that never terminates is an error.** Report what waits, the
   computation that never terminates, and the unbounded collection that it waits for. At a reply
   that uses `len(server::requests)`, report "The reply uses the length of `server::requests`, which
   never ends." Apply the check only where the value is demanded: a skipped operand of `and` or `or`
   adds no wait.
4. **A computation that waits for itself is an error.** It never terminates, even over a bounded
   source. For example, suppose `a` is a cell and `b` is seeded with `await final(a)`. If a writer
   of `a` needs `b`, the write waits for itself. Report the dependency from the write, through the
   seed, and back to the writer.
5. **A body that may not terminate is an error where the signature promises that every call
   terminates.** A signature whose effect bound leaves out `NonTermination` makes that promise. A
   request handler can promise a reply this way. See
   [Writing requirements and effects](chl-spec.md#writing-requirements-and-effects). Report the call
   that may not terminate, and the clause.
6. **A transaction body that may not terminate is an error.** This holds for `with txn::begin():`
   and for `with txn::begin_external():`. A transaction commits when its body terminates, so a body
   that may not terminate would never commit. An external transaction holds its locks until its body
   terminates, so a body that may not terminate would hold them forever. Report the call that may
   not terminate, and the `with` block. A call in the body that may not terminate goes under a
   deadline inside the body. See [Deadlines](#deadlines).

A transaction starts after every value that it uses from outside its body is available. So the body
does not wait for such a value, and an external transaction does not hold its locks while it waits
for one.

### Consequences of the termination model

#### What may not terminate

**[Tentative]** These follow from the rules under [What terminates](#what-terminates),
[Deadlines](#deadlines) and [Which waits are errors](#which-waits-are-errors), and from the waits
under [Waits](#waits).

- **A loop over an unbounded collection never terminates.** At a module's top level, nothing waits
  for the loop, so a service's loop over its requests is allowed. In a sequential context, the
  statement after the loop waits for it, so that statement is an error. See
  [Two loops writing the same variable](#two-loops-writing-the-same-variable).
- **A use of a value that waits for a whole unbounded collection is an error.** A balance reply
  that uses `sum(deposits)` waits for every deposit. A reply that reads a `Mut` after the loop over
  the requests that write it waits for every request, even where the replying loop iterates the same
  requests. A transaction that stores a whole unbounded collection waits in the same way. A filter
  does not make a collection bounded. See
  [When a group terminates before its collection](#when-a-group-terminates-before-its-collection).
- **A value that waits for part of an unbounded collection can be used.** A reply inside the loop
  that writes a `Mut` can use its running value, which waits only for the requests before it. A
  transaction can read a cell's snapshot while writers of the cell are live.
- **A limit on the number of elements does not make a collection bounded.** No row of the table
  under [What terminates](#what-terminates) counts elements. An input limited to one element can
  stay silent forever.
- **A call to an API that sets a timeout itself terminates, and needs no `await`.** An API that
  causes `NonTermination` is a low-level building block that leaves the timeout to its caller.
- **Without a deadline, `NonTermination` reaches every caller.** A body terminates only where every
  call in it terminates. Nothing waits for a module's top level, so `NonTermination` needs no
  deadline there.
- **A function whose signature leaves out `NonTermination` puts each call that may not terminate
  under a deadline.** A request handler that promises a reply does this for each call to a
  low-level API.

```python
def serve(requests):
    for req in requests:      # terminates only where requests is bounded
        handle(req)
```

`serve` lists `requests` as a parameter that must be bounded. At a module's top level,
`serve(server::requests)` never terminates, and nothing waits for it. In a sequential context, a
statement after that call is an error. `serve([r1, r2])` terminates.

#### Where `await` goes

**[Tentative]** These follow from
[Marking a call that may not terminate](#marking-a-call-that-may-not-terminate).

- **Whether a call needs `await` depends only on the callee's signature and on the functions passed
  to it.** `each(hosts, log_host)` needs no mark where `log_host` does not cause `NonTermination`,
  and `await each(hosts, ping)` does. Whether an argument is bounded decides whether the call never
  terminates, not whether it needs a mark.
- **Moving a call keeps its `await`.** A call that may not terminate is marked in a sequential
  context and in a concurrent one. Moving it into a new function makes the new function cause
  `NonTermination`, so the call to the new function is marked too.

#### Two loops writing the same variable

**[Tentative]** In a sequential context, a second loop that continues the history of a `Mut` waits
for the first loop that writes it to terminate. Every write in the first loop precedes the first
write in the second loop, even when both loops receive the same requests. Where the first loop
iterates an unbounded source, the second loop never starts, and the program is an error:

```python
with concurrency::sequential():
    total := 0
    for req in requests:          # requests never end
        total += req.credit
    for req in requests:          # error: waits for a loop that never terminates
        total -= req.debit
```

Report at the second loop: "This loop waits for the loop before it, which iterates `requests`.
`requests` never ends." Add a secondary label at the first loop. A helper that writes `&total`
creates the same wait.

Three other programs avoid the wait:

- **A first batch that is bounded can seed a live second loop.** The first loop terminates, so the
  second loop starts.
- **Two live loops with independent accumulators can both advance.**
- **Two loops in a concurrent context can both write a cell (`Cell(Int, 𝑅)`).** Each update must be
  inside `with txn::begin():`. Each transaction reads the value at its commit position. Either loop
  can commit while the other loop still receives requests.

To require each credit to be followed by its own debit in request order, put both updates in one
loop.

#### When a group terminates before its collection

**[Open]** — part of the open question on early termination under
[What a computation waits for](#what-a-computation-waits-for). Progress dimensions and watermarks
are deferred. Until the language has them, a filter of an unbounded collection is unbounded, and an
aggregate over it is an error.

A **progress dimension** is a component of the keys along which a source reports how far it has
finished. A collection whose refinement bounds that component terminates once the source reports
progress past the bound. Only a source's declaration or a filter can establish progress, such as a
filter that compares a key with a clock reading. A group-by can use the progress of its input, and
it cannot establish progress.

For example, a ledger importer assigns each batch a receipt day, and the ledger accepts a posting
until two days after its posting day:

```python
def admitted(batches):
    [p for b in batches for p in b.postings if b.received_day <= p.day + 2]

def daily_total(batches, account, day):
    sum([p.amount for p in admitted(batches) if p.account == account and p.day == day])
```

With a progress dimension on the receipt day, the total for day 4 would terminate once every
importer has finished supplying batches through day 6. Without one, `daily_total` over batches that
never end never terminates.

**[Open]** — two questions for progress dimensions. Whether a total that progress lets terminate
causes `NonTermination`, since an importer can leave a receipt day open indefinitely. Whether the
run can choose a watermark from the deadlines around a computation, given that watermarks follow
data dependencies and deadlines follow the nesting of blocks.

## External transactions

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-external).

**[Decided]** The direction below is decided. Its detailed design and its implementation are
deferred until reloads need them.

### The external transaction model

An external transaction is a block of external calls that the run never abandons partway.

1. **An external transaction is not retried, and it is not rolled back.** After a crash, the run
   continues the block. During a reload, the old version finishes the blocks that it has started.
   Computations that new events anchor run on the new version.
2. **An external transaction sets `sequential` for its body and supplies a new `InOrder`.**
3. **Locks are capabilities.** `WriteLock(𝑙)` gives exclusive use of the lock `𝑙`. `ReadLock(𝑙)`, a
   separate capability, gives shared use. A function that needs exclusion requires the capability,
   as a function that reads a cell requires `ReadCell(𝑝)`.
4. **Readers share, and writers exclude.** Blocks that hold `ReadLock(𝑙)` run at the same time. A
   block that holds `WriteLock(𝑙)` excludes every other block that holds either capability for `𝑙`.
   For this reason, `with concurrency::unlimited():` keeps `ReadLock(𝑙)` in its body and removes
   `WriteLock(𝑙)`. See [Where `Concurrency` comes from](#where-concurrency-comes-from).
5. **`with txn::begin_external():` acquires its locks automatically.** It infers the locks that its
   body requires, as a transaction infers its footprint. It acquires all of them, in a fixed order,
   before the block starts, and it holds them until the block terminates.
6. **An external transaction does not nest.** `with txn::begin_external():` removes
   `RunExternalTransaction` from its body, as `with txn::begin():` removes `RunTransaction`. So a
   body that opens another external transaction, directly or through a call, is an error.
7. **An external transaction writes no cell, and it holds no `with txn::begin():` transaction.** Its
   body can feed a feed and return values. A later `with txn::begin():` can store them in cells. A
   deadline or a reload can fall between the two blocks.

A lock is named by a path, like a transactional variable. The tops apply as they do for cells:
`WriteLock(*)` covers every lock, and `WriteLock(inv::*)` covers every lock of the run `inv`. See
[6.9 Capabilities](chl-spec.md#69-capabilities). A lock is not a parameter of `AffectWorld` or
`ObserveWorld`.

The names `WriteLock`, `ReadLock` and `RunExternalTransaction` are placeholders. The working name is
external transaction. Its spelling, `with txn::begin_external():`, is provisional.

**[Decided]** `with txn::begin():` and `with txn::begin_external():` stay separate constructs. A run
stops neither of them partway. They differ in four ways:

| | `with txn::begin():` | `with txn::begin_external():` |
| --- | --- | --- |
| What it changes | Cells | The world |
| When it happens | At one commit position among the run's transactions | Between a read time and a later write time |
| On a conflict or a failure | Aborts and retries, and a body can abort | Neither retries nor rolls back |
| Concurrency control | Optimistic | Locks that it acquires before it starts |

**[Open]** — writes to cells from an external transaction. A write that must not fail needs a lock
on the cell, which is pessimistic concurrency control. Every transaction that writes the cell would
then take the lock rather than commit optimistically. So one external call added to one transaction
could slow every transaction on the cells that it writes. Reloads are the main use: a block that
calls the world and records the result in a cell would be one unit that a reload cannot split.

**[Open]** — nesting external transactions. A nested block acquires its locks after the enclosing
block has acquired its own, so the fixed order no longer holds, and the blocks can deadlock. Two
designs allow nesting without deadlock:

- **Nested locking.** The outer block acquires, before it starts, every lock that the blocks nested
  in it require. A nested block takes its locks from the outer block, and it excludes only the other
  blocks nested in the same block.
- **Ordered acquisition.** A nested block acquires only locks that come after every lock that the
  blocks around it hold, in the fixed order. The check needs the order where the program is checked.
  It does not cover a lock whose path holds a key known only at run time.

**[Open]** — how a program declares a lock, and whether a resource outside the program can back a
lock. A lock file that another tool checks is such a resource. One candidate has two kinds of lock:
one that only the program's own blocks take, and one that coordinates with writers outside the
program.

**[Open]** — how the body of an external transaction handles an exception. The direction is that the
body causes no `Raise`, so it catches every exception that it can raise. A rule already requires the
body to terminate. See [Which waits are errors](#which-waits-are-errors).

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
    with txn::begin_external():  # acquires WriteLock(config_lock) before it starts
        update_config(req)
    audit::record(req)           # outside the block, so it holds no lock
```

Two requests run their `fs::read` and `fs::write` of the configuration one at a time, so no update
is lost.

## Changes to other documents

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-changes).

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
- [Exceptions](chl-spec.md#exceptions): a call that can raise is written with `try`, except a call
  that can raise only through a parameter. An exception causes no order. A `try:` block sets
  `sequential` for its body and its handlers, and supplies a new `InOrder` to them. No exception
  escapes a statement in a concurrent context, so `Raise` is used only in a sequential context,
  which orders it. `try` before a deadline block marks the block, from which `Timeout` can leave.
- [6.9 Capabilities](chl-spec.md#69-capabilities): the table of effects gains three effects. A
  computation that may not terminate causes `NonTermination`. An external transaction causes
  `RunExternalTransaction`. A call that terminates only after an event causes `Temporal`. The
  grammar for `effect` gains `"NonTermination"`,
  `"RunExternalTransaction"` and `"Temporal"`. The tables of capabilities gain `Concurrency`,
  `InOrder`, `Temporal`, `WriteLock(𝑙)` and `ReadLock(𝑙)`. The requirement grammar gains
  `IsTemporal(𝑝₁, …, 𝑝ₙ)`, whose arguments are places. A requirement can name `Concurrency`, as in
  `requires 𝑐: Concurrency`, and `with 𝑐:` sets the named value for a block.
  [Discharging requirements and effects](chl-spec.md#discharging-requirements-and-effects) gains
  `try with deadline(𝑡):`, which discharges `NonTermination`. See [Termination](#termination).
- [8.2 Transactions](chl-spec.md#82-transactions-with-begin): `with begin():` is spelled
  `with txn::begin():`. It sets `sequential` for its body, supplies a new `InOrder` to its body, and
  requires `Temporal`. Its body may hold `with concurrency::sequential():`,
  `with concurrency::unlimited():`, `with concurrency::limited(𝑛):` and `try with deadline(𝑡):`
  blocks. The rule against a nested `with` does not cover them. Every `with begin():` in the spec,
  the design docs and the programs becomes `with txn::begin():`.
- [Surface language](../src/ccl/design/mutability.md#surface-language) in the mutability design: its
  design commitment says that transactional mutability is unordered. Under this document, two
  transactions juxtaposed in a sequential context commit in written order.
- [1.6 Keywords](chl-spec.md#16-keywords): `await` becomes a keyword.
- [8.6 `await_final`](chl-spec.md#86-await_final): `await_final(x)` becomes `final(x)`, a call that
  terminates where every writer of `x` terminates. A call to it that may not terminate is written
  `await final(x)`.
- [3.9 Subscript and attribute access](chl-spec.md#39-subscript-and-attribute-access): "absence
  requires the final domain" describes a limitation of the current implementation. Under
  [Parts of a value](#parts-of-a-value), an absent lookup is available once the binding at its key
  is known to be `None`.
- [4.6 `for` — iteration](chl-spec.md#46-for--iteration) and
  [8.1 Mutation is explicit: the `:=` operator](chl-spec.md#81-mutation-is-explicit-the--operator):
  a module's top level is concurrent, so it cannot declare a `Mut`. The top-level accumulator
  examples move into a function.
- [Collections are unordered](design.md#collections-are-unordered) in the design overview: data
  dependencies no longer order iterations.
- [Mutability, time, and transactions](design.md#mutability-time-and-transactions) calls the model
  of state "temporal functional mutation". A `Mut`'s domain is sequential. It is not temporal in
  this document's sense, so the phrase needs rewording.

## Open questions

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-questions).

1. **Spelling.** The blocks keep `with`. `concurrency` and `txn` are modules. The names `begin` and
   `begin_external` are open.
2. **The std audit.** Which std APIs require `InOrder`. The table under
   [Which functions require `InOrder`](#which-functions-require-inorder) is the starting point.
3. **How signatures show temporality.** The spelling of a temporal result. See
   [Temporal requirements and effects](#temporal-requirements-and-effects).
4. **The names `Temporal` and `IsTemporal`.** Temporal is also the name of a durable-execution
   product, so a reader may take `requires Temporal` for an integration with it. "Time-anchored" was
   also proposed. "Anchored" may be too obscure for a name that authors write. `requires Temporal`
   and `causes Temporal` share a name. See
   [Temporal requirements and effects](#temporal-requirements-and-effects).
5. **Source domains.** How a program names a source's domain. See
   [Parts of a value](#parts-of-a-value). It has not been checked whether inference keeps a source's
   domain through derived collections, or whether inference tells an aggregate from a result over
   the same domain.
6. **Deadlines.** The names `deadline` and `Timeout`. Where the run places yield points. Which std
   APIs set a timeout themselves, and how a caller changes it. What happens to an external call
   whose deadline passes before its reply arrives. How the run saves a timeout, so that a replay
   after a crash times out at the same point. What a `Timeout` carries, such as the yield point at
   which its block stopped, and how the `Timeout`s of concurrent statements merge. See
   [Deadlines](#deadlines).
7. **Limits on concurrent contexts.** What `with concurrency::limited(𝑛):` counts. Whether a nested
   concurrent context draws from the enclosing limit. Whether a program can take a reading of the
   available parallelism. See [Limits on a concurrent context](#limits-on-a-concurrent-context).
8. **Early termination and progress.** The limits of early termination, and how the types make
   them explicit. See [What a computation waits for](#what-a-computation-waits-for). Progress
   dimensions and watermarks, which would let a filter of an unbounded collection terminate, are
   deferred. See
   [When a group terminates before its collection](#when-a-group-terminates-before-its-collection).
9. **What a step is ordered against.** A file write needs an order only with other writes to the
   same file. Whether `InOrder` takes a parameter that names what its calls are ordered with, as a
   realm names the cells whose transactions are ordered.
10. **User-defined `with` blocks.** A `with` block supplies capabilities to its body, removes them,
    and limits the effects in it. Whether a program can define its own `with` blocks, once it can
    define its own effects.
11. **Which keys a domain can hold.** See [Parts of a value](#parts-of-a-value).
12. **Order within a position.** Which data dependencies order effects in a concurrent context. See
    [Juxtaposition](#juxtaposition).
13. **Anchoring through data.** Whether the requirements that state `Temporal` can follow anchoring
    through data, or a separate analysis within a module must. See
    [How the compiler checks `Temporal`](#how-the-compiler-checks-temporal).
14. **Termination across a call.** The spelling of the parameters whose arguments must be bounded.
    Which `while` loops and recursive calls cause `NonTermination`. See
    [What terminates](#what-terminates).

## Prior art

See the [walkthrough](https://claude.ai/artifact/WBN1bJn8VaZWDK88ydyHmN#s-prior).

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
  concurrency limit, like `concurrency::limited(𝑛)`.
- **Haskell's `par` and `Control.Concurrent`.** `par` is deterministic parallelism. It never changes
  a result, and neither does the run's parallelism in a sequential context. `Control.Concurrent`
  gives concurrency, which a concurrent context sets. Marlow's *Parallel and Concurrent Programming
  in Haskell* draws the same line.
- **Swift's `try` and `await`.** Swift requires `try` before each call that can throw. It requires
  `await` before each call that can suspend. So the program text marks every point where control can
  leave a function and every point where it can wait. This document requires `await` only before a
  call that may not terminate, so a call that waits for a bounded collection needs none.
- **Trio's cancel scopes.** `with trio.fail_after(𝑡):` cancels its block at the deadline and raises
  `TooSlowError`. Calls inside the block are still written with `await`. Trio cancels only at a
  checkpoint, an `await` that can yield. `try with deadline(𝑡):` also stops its block only at a
  yield point. The run places the yield points, and the program text does not show them.
- **Haskell's asynchronous exceptions.** `System.Timeout.timeout` throws an exception to a thread at
  any point. `uninterruptibleMask` defers it over a region. A transaction of either kind is such a
  region for a deadline.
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
  section needs from the locations it touches. `with txn::begin_external():` infers its locks in the
  same way.
