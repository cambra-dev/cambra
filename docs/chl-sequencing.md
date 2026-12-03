# Proposed CHL rules for sequencing, time and completion

This document proposes how CHL decides when an effect happens, in what order effects happen, and
when a result that depends on a collection is available. Nothing in it is implemented. Its status
markers have the meanings in
[How to read this document](chl-spec.md#how-to-read-this-document-status-markers), and
[Changes to other documents](#changes-to-other-documents) lists the sections that the rules
replace.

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

The proposal adds three mechanisms:

- **`Temporal`** is a capability. An effect that requires it runs only in a computation that an
  event anchors, such as a request reaching a source. Every event that anchors a computation
  happens before it, and a computation can be anchored by zero or more events. Consuming a temporal
  value, such as iterating a source's stream, discharges `Temporal`
  ([Temporal positions](#temporal-positions)).
- **`Seq`** is a capability. Effects in a sequential context take effect in written order.
  `with seq::begin():` and `with begin():` supply it, and `with par::begin():` replaces it with
  `Par` ([Sequential and parallel contexts](#sequential-and-parallel-contexts)).
- **External transactions** run a block of external calls to its end across crashes and reloads,
  and acquire the locks that their calls require. They are deferred
  ([External transactions](#external-transactions)).

`with begin():` transactions keep their meaning. They also supply `Seq` and require `Temporal`
([Transactions](#transactions)).

The `with` blocks are of two kinds: parallelism control (`with seq::begin():`,
`with par::begin():`) and transactions (`with begin():`, external transactions). `Temporal` is
discharged by a different block: a `for` loop over a temporal value.

`Temporal` and `Seq` are independent:

| Operation | Requires `Seq` | Requires `Temporal` |
| --- | --- | --- |
| Writing a `Mut` | Yes | No |
| Observing the world | No | Yes |
| Affecting the world | Depends on the API | Yes |

## Sequential and parallel contexts

### Contexts

**[Decided]**

- **Every statement runs in a sequential context or a parallel context.** `seq` and `par` are
  modules. `seq::begin()` returns the capability `Seq`, and `par::begin()` returns the capability
  `Par`. A context holds one of the two.
- **`with seq::begin():` runs its body in a sequential context, and `with par::begin():` in a
  parallel one.** Either block nests in the other. A block of the same kind as its context changes
  nothing. A block of the other kind switches the context.
- **A module's top level is a parallel context unless the module requires `Seq`.** Whatever runs a
  module that requires `Seq` supplies it.
- **A context reaches the loop bodies and comprehensions in its block, and not the bodies of the
  functions it calls.** A function body runs in a sequential context when the function requires
  `Seq`, and in a parallel context otherwise. A function's meaning therefore does not depend on its
  caller's context.
- **`with` puts a capability into the context of its body.** Statements written one after another
  take their meaning from that context. `with begin():` already works this way: its statements
  commit together because `Transaction` is in the context.

**[Open]** — which commands supply `Seq` to a module that requires it.

### A sequential context

**[Decided]**

- **Statements behave as if they ran one after another in written order.** The compiler may run
  two statements in another order, or concurrently, where it proves the result the same. A loop
  runs its iterations in its source's position order ([Ordered loops](chl-spec.md#ordered-loops)),
  and a comprehension evaluates its elements in that order, under the same proof.
- **Calls to the world run in written order.** A call that causes `AffectWorld` or requires
  `ObserveWorld` starts after each such call written before it is done. This holds for a call to a
  function that does not require `Seq`, because the compiler cannot see the order at an external
  system.
- **Data dependencies order effects in every context, and are not enough in a sequential one.** An
  effect that uses a value that another effect produces runs after it. In a sequential context,
  written order also orders effects that share no data. The compiler uses data dependencies to
  prove which reorderings keep the result.

| Statement | Done when |
| --- | --- |
| An external call that returns a reply | its reply has been saved ([durability.md](durability.md#a-call-made-outside-the-program)) |
| A call to a sink that sends no reply | the sink has released the output |
| A `with begin():` block | it has committed |
| A call to a function | every effect it causes is done |
| A loop | every iteration is done; a loop over an unbounded source is never done |

The opening example orders its calls with a block in the loop body:

```python
for order in shop::orders:
    with seq::begin():
        financial_client::authorize(order)
        fulfill(order)
        financial_client::charge(order)
```

For each order, the three calls run in written order. Orders run concurrently, because the loop is
in the top level's parallel context and each iteration opens its own block.

### A parallel context

**[Decided]**

- **Statements and loop iterations run in any order, or concurrently,** except where one uses a
  value that another computes.
- **A parallel block does not write a `Mut` declared outside it.** It may read one. The block runs
  at one point in the enclosing sequence, so the `Mut` has one value throughout the block.

```python
for req in server::requests:
    with seq::begin():
        urls = parse_urls(http::get(req.index_url))
        with par::begin():
            pages = [http::get(u) for u in urls]   # concurrent
        archive::store(pages)                      # after every get is done
```

### Which functions require `Seq`

**[Decided]**

- **`requires Seq` is part of a function's contract, chosen by its author.** Neither `AffectWorld`
  nor `ObserveWorld` implies it.
- **Declaring and writing a `Mut` require `Seq`,** because a read's value depends on the writes
  before it. A function with a parameter that borrows a `Mut` requires `Seq`. A `requires` clause
  on such a function that leaves `Seq` out is an error.
- **`Read(x)` and `Write(x)` stay in signatures.** They say which `Mut`s a function reads and
  writes. Order does not depend on them.

**[Open]** — which std APIs require `Seq`. A proposed policy:

| API | `Seq` | `Temporal` | Reason |
| --- | --- | --- | --- |
| A write to a file at a path | Yes | Yes | The file's content depends on the order of writes. |
| A sink that writes a feed to a file | No | Through the feed | The feed's positions order its elements. |
| An unordered log | No | Yes | Its lines need no order. |
| A clock reading | No | Yes | It observes the world and affects nothing. |
| A random value from the world | No | Yes | Its entropy comes from outside the program. |
| A pseudo-random value from a seed | No | No | It is a function of its seed and does not require `ObserveWorld`. |
| A cell read or write | No; it requires `Transaction` | Through the transaction | `with begin():` supplies `Seq`. |
| A feed contribution | No | No | Contributions commute. |

### Steps and operations

**[Decided]** A function's signature records whether its callers have to order it:

- **A step requires `Seq`.** Its caller calls it in a sequential context, and its body runs in
  one.
- **An operation opens its own `with seq::begin():` and does not require `Seq`.** Its author
  orders the effects inside it, and declares that callers need not order it against their other
  effects.

```python
def purchase(o: Order):       # an operation
    with seq::begin():
        bank::authorize(o)     # a step
        bank::debit(o)         # a step
```

In a sequential context, every call to the world is ordered, including a call to an operation. In
a parallel context, calls to operations run concurrently. Two operations that interact only through
the world, such as `purchase` and a `send_receipt` written the same way, are unordered unless their
caller writes `with seq::begin():`. Nothing requires the caller to write it.

### Loops

**[Decided]**

- **A loop in a parallel context is unordered.** A body that writes a `Mut` declared outside the
  loop requires `Seq`, so that loop is an error unless a sequential context encloses it. Apart from
  a loop whose body lets an exception escape
  ([Exceptions and loop order](#exceptions-and-loop-order)), a loop is ordered only in a sequential
  context: a `with seq::begin():` block, a transaction, or the body of a function that requires
  `Seq`.
- **A sequential context does not change a loop's result.** The compiler may run the iterations of
  `total += x` concurrently where it proves the result the same.

**[Decided]** A loop has no header that sets its order. The contexts take that role:

- **`with par::begin():` around a loop asserts that its iterations need no order.** The compiler
  checks the assertion, since the block refuses writes to `Mut`s declared outside it.
- **A sequential context runs a loop's iterations in order.**

**[Tentative]** A group-by gives order within each group of equal keys and none across groups:

```python
for sku -> reqs in groupby(requests, \r -> r.sku):   # SKUs run concurrently
    with seq::begin():
        for r in reqs:                                 # in order within one SKU
            reserve(r)
```

### Transactions

**[Decided]**

- **`with begin():` supplies `Seq`.** Its body runs in a sequential context, and the cells it reads
  and writes behave as `Mut`s.
- **A transaction requires `Temporal`.** A cell never supplies it. A configuration lookup reads a
  cell inside a transaction that some event triggered.
- **A parallel block inside a transaction writes no cell declared outside it.** Concurrent writers
  of shared state each run their own transaction inside a parallel context.

### Two effects in one statement

**[Tentative]** In a sequential context, a statement contains at most one sub-expression that writes
a `Mut` or calls a function that causes `AffectWorld` or requires `ObserveWorld`. If `f` and `g`
both write `&total`, or both call out, `h(f(x), g(x))` is an error, and the two calls are written
as separate statements.

Within a statement, only short-circuit `and` and `or` and conditional expressions order
sub-expressions that have effects. In `k in m.keys() and m[k]! > 0`, the guard establishes that the
lookup is valid.

**[Open]** — whether a statement may hold two calls that can raise and cause nothing else.
[Exceptions](chl-spec.md#exceptions) lets the first one written escape.

## Exceptions

### Marking a call that can raise

**[Decided]** A call to a function that can raise is written with `try`, as in Swift:

```python
if enabled and try validate(req):
    accept(req)
```

- **A call that can raise and is written without `try` is an error.** The rule covers a call made
  through a callback.
- **`try` is required where the compiler could infer it,** as `&` is required at a borrow.
- **In `enabled and try validate(req)`, `validate` can raise only where `enabled` is true.** The
  exception propagates to the nearest enclosing `except` that matches it.

**[Open]** — `try:` already opens a handler block ([Exceptions](chl-spec.md#exceptions)). One of
the two needs another spelling.

### Exceptions and loop order

**[Decided]** An exception that leaves a loop body orders the loop. A handler around the loop sees
every iteration before the one that raised, and none after it.

A program that wants every iteration to run and every failure kept calls a std function instead,
here named `try_each` as a placeholder. It applies a function that can raise to each element. It
returns a collection over the same positions that holds each element's result or exception:

```python
outcomes = try_each(orders, charge)    # one result or exception per order
```

Each failure is held at its element's position. Over an unbounded source, the collection is live.

**[Open]** — whether the order an escaping exception imposes needs a sequential context. If it
does, a loop in a parallel context whose body lets an exception escape is an error, as a loop that
writes a `Mut` declared outside it is. If it does not, the visible `try` is the only mark.

## Temporal positions

### Anchors

**[Decided]**

- **An event anchors the computations that it triggers.** A request reaching a source is an
  event, and so is a startup event. An event happens before every computation that it anchors. A
  computation is anchored by zero or more events.
- **An external call, a reading and a transaction require `Temporal`.** `Temporal` holds where at
  least one event anchors the computation. An effect that requires it runs after every event that
  anchors it, and once at each position at which it is evaluated
  ([Positions are domains](#positions-are-domains)).
- **Consuming a temporal value discharges `Temporal`.** A temporal value is a collection whose
  keys carry events, such as a source's stream. A `for` loop over one discharges `Temporal` for its
  body, and a comprehension over one does the same for its element.
- **`Temporal` is separate from `AffectWorld` and from `Seq`.** No construct discharges
  `AffectWorld` ([Output outside the program](chl-spec.md#output-outside-the-program)).
- **Pure code needs no anchor.** It gives the same result whenever it runs, so the compiler may run
  it early, late or more than once. Time matters only where a value reaches an effect.
- **A collection carries events, and a function requires `Temporal`.** These are two properties.
  [The `Temporal` trait and capability](#the-temporal-trait-and-capability) gives the mechanism for
  each.
- **The top level is not temporal.** No event anchors it. A program that acts at startup iterates a
  source of startup events, such as `sys::started()` for each start of the run or
  `sys::version_started()` for each deployed version. Both names are placeholders.

```python
for _ in sys::started():
    log::info("started")
```

**[Tentative]** A module may require `Temporal` at its top level, and running it then has to supply
the capability. A command that runs a script once, such as `cambra exec` (a placeholder), supplies
it. `cambra run`, which starts a program that keeps running, does not.

### How an anchor travels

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

### Positions are domains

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

### The `Temporal` trait and capability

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
def post(url: String, body: String) -> String requires Seq, Temporal, ObserveWorld
    causes AffectWorld

def notify_all(D, events: D |=> Event) requires Temporal(D):
    for e in events:           # the position is extended by D, so the body is temporal
        with seq::begin():
            notify(e)
```

The compiler derives the instances from the structure of a domain:

| Domain | `Temporal` |
| --- | --- |
| A source's domain | Yes: std declares the instance for each source |
| A position extension or product `(𝑃, 𝐷)` | If either side is temporal; a key carries the events of both sides |
| A feed's domain, a sum over its sites' positions | If every site's position is temporal |
| A refinement `{𝐷 \| 𝑝}` | If `𝐷` is temporal |
| A group-by's domain, the group keys present in its input | No: it refines the key type, not the input's domain |
| `()`, a literal range, a base type such as `String` | No |

The errors these rules give:

```python
purchase(fixed_order)          # error: purchase requires Temporal; position () is not temporal
for u in ["a", "b"]:           # position 0..2: not temporal
    with seq::begin():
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
is anchored. A function that aggregates returns a new domain, so its result is not temporal.

**[Open]** — whether the property is a trait. Instances on literal ranges and nominal types may be
hard to keep out, and the compiler can track the property itself instead. The capability, which
signatures show, is the same either way.

### Declaring a source or a sink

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

### Stable values

**[Open]** A temporal domain does not give a stable value at each key. In
`[(r, len(reqs)) for r in reqs]` the domain is temporal, but `len(reqs)` changes as requests
arrive. An external call's arguments have to be fixed by the events that anchor it. Either a
transaction pins them, or a rule limits an external call's arguments to values those events fix.

## Completion

**[Tentative]** Track whether a collection is bounded and what input a result needs to become
available. A collection is **bounded** when the compiler knows that it ends, and **unbounded** when
it may stay open for as long as the program runs. An input limited to one element can stay silent
forever. Membership can establish presence on the first match in an unbounded collection. Absence
is known once every position that could contain a match is final.

### Two loops writing the same variable

**[Tentative]** Reject a second loop that continues the history of a `Mut` written by a first loop
over an unbounded source. All writes in the first loop precede the first write in the second, even
when both loops receive the same requests.

```python
with seq::begin():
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

A cell (`Mut(Int, Txn)`) admits both writers when each update is inside `with begin():`. Each
transaction reads the value at its commit position. Either loop can commit while the other is still
receiving requests. To require each credit followed by its own debit in request order, put both
updates in one loop.

### Completing a group in an unbounded collection

**[Tentative]** Infer from filters which inputs can contribute to a requested group, including
filters inside a helper. A ledger importer assigns each finite batch a receipt day at intake and
preserves that day on retry. The ledger accepts a posting until two days after its posting day,
inclusive.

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

### Which waits are errors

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
arrives. **[Open]** — for waits whose completion the compiler cannot establish, whether to accept
them, require proof everywhere, or require proof only at interfaces that promise a result.

**[Open]** A generic batch function could declare `requires Completes(xs)`. A caller would have to
establish that `xs` reaches completion under its input assumptions. A limit on the number of
elements alone would not discharge it. The requirement could first be inferred, and gain a spelling
if callers need to state it in a public contract.

## External transactions

**[Decided]** The direction below. Its design in detail and its implementation are deferred until
reloads need it.

- **An external transaction is a block of external calls that runs to its end.** It is neither
  retried nor rolled back, so it is not a `with begin():` transaction. After a crash, the run
  continues it. During a reload, the old version finishes the blocks it has started, and
  computations that new events anchor run on the new version. It is the unit a reload does not
  split.
- **It supplies `Seq`.**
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
  before the block starts, and holds them until the block ends. Acquiring every lock first is
  conservative two-phase locking, which cannot deadlock.
- **Readers share and writers exclude.** Blocks that hold `ReadLock(𝑙)` run at the same time. A
  block that holds `WriteLock(𝑙)` excludes every other block that holds either capability for `𝑙`.
- **A block whose body requires no lock excludes no other block,** so parallelism is unchanged.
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

The working name is external transaction, and the working spelling is `with external::begin():`.
"Critical section" means a mutex to some readers and uninterruptible code to others.

**[Open]** — how a program declares a lock, and whether a resource outside the program, such as a
lock file that another tool reads, can back one.

## Changes to other documents

- [Collections are unordered](chl-spec.md#collections-are-unordered) and
  [Ordered loops](chl-spec.md#ordered-loops): an ordered loop occurs only in a sequential context,
  or where an exception leaves its body. No loop has a header that sets its order.
- [Evaluation order is unspecified](chl-spec.md#evaluation-order-is-unspecified) and
  [8.5 Ordering and concurrency](chl-spec.md#85-ordering-and-concurrency): program start is not an
  event. A sequential context also orders effects that share no data. Within a statement, one
  sub-expression at most has an effect that a sequential context orders.
- [Inputs from outside the program](chl-spec.md#inputs-from-outside-the-program): a reading
  requires `Temporal`, so the top-level `t = time::now()` example is an error.
- [Output outside the program](chl-spec.md#output-outside-the-program) and
  [7.3 Sources](chl-spec.md#73-sources): opening a source and binding a sink are declarations, and
  require no `Temporal`.
- [Exceptions](chl-spec.md#exceptions): a call that can raise is written with `try`.
- [8.2 Transactions](chl-spec.md#82-transactions-with-begin): `with begin():` supplies `Seq` and
  requires `Temporal`. Its body may hold `with seq::begin():` and `with par::begin():` blocks.
- [Surface language](../src/ccl/design/mutability.md#surface-language) in the mutability design,
  whose design commitment says that transactional mutability is unordered: two transactions in one
  sequential context commit in written order.
- [Collections are unordered](design.md#collections-are-unordered) in the design overview: data
  dependencies no longer order iterations.
- [Mutability, time, and transactions](design.md#mutability-time-and-transactions) calls the model
  of state "temporal functional mutation". A `Mut`'s domain is sequential and not temporal in this
  document's sense, so the phrase needs rewording.

## Open questions

1. **Spelling.** The blocks keep `with`, and `seq` and `par` are modules. The names of the
   functions that return `Seq` and `Par`, here `begin`, and whether they take parameters, are open.
2. **Running a module.** Which commands supply `Seq` and `Temporal` to a module that requires them,
   and whether `cambra exec` is one.
3. **The std audit.** Which std APIs require `Seq`, starting from the table under
   [Which functions require `Seq`](#which-functions-require-seq).
4. **`try` and `try:`.** One of the two needs another spelling.
5. **An escaping exception in a parallel context.** Under
   [Exceptions and loop order](#exceptions-and-loop-order).
6. **The mechanism for `Temporal`.** A trait on domains or a property that the compiler tracks.
7. **The name `Temporal`.** Temporal is also the name of a durable-execution product, so a reader
   may take `requires Temporal` for an integration with it. "Time-anchored" was also proposed.
8. **Boxed collections.** `List`, `Collection` and boxed values put their domain in a sum witness.
   Boxing a source's collection keeps its anchor only if a witness kind can carry a trait instance.
9. **Inference of source domains.** Whether inference keeps a source's domain through derived
   collections, and tells an aggregate from a result over the same domain, has not been checked.
10. **Deadlines.** A reply that never arrives holds a sequential block, and the reply to the request
    that started it, open without limit. Whether every external call takes a deadline is open.

## Prior art

- **C's as-if rule.** An implementation may reorder anything except volatile accesses and I/O. A
  sequential context applies the same rule within its block.
- **Haskell's `IO` and `ST`.** `IO` both decides that an effect happens and orders it. `Temporal`
  does the first and `Seq` the second. `runST` discharges local state, as `with seq::begin():`
  discharges `Seq` for local `Mut`s.
- **Swift's `try`.** Swift requires `try` before each call that can throw, so every point where
  control can leave a function is marked in its source.
- **FRP.** reactive-banana's `reactimate` attaches effects only to an `Event`. A temporal collection
  plays the role of an event.
- **Clock calculus.** Lustre and Lucid Synchrone type each stream with a clock, which propagates
  through data and through activation. `Temporal` propagates the same two ways, with a yes or no in
  place of a clock.
- **Timely dataflow.** An operator that receives a message at time 𝑡 holds a capability for 𝑡, and
  may emit output at 𝑡 only while it holds it.
- **Lock inference.** Autolocker (McCloskey et al., POPL 2006) infers the locks an atomic section
  needs from the locations it touches, as the second lock design above does.
