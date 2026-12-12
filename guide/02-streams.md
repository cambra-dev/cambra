# 2. Streams

**Replaces:** the message queue, the consumer workers that read it, and the stream processor
beside them.

A conventional backend keeps data at rest in a database and data in motion in a queue, and writes
each kind of code twice: a query for the table, a consumer loop for the topic. The consumer has
its own deployment, its own offset bookkeeping, and its own failure modes.

In Cambra a live source is a collection. The comprehension from [chapter 1](01-queries.md) runs
over it unchanged, and it answers as elements arrive.

## A filter that streams

`stdin::lines()` is a collection with one element per line of standard input. This program is
the filter stage of a log pipeline: it writes the message of each error line to standard output.

```python serve
import std::io::stdin
import std::io::stdout
import std::string

errors = [l for l in stdin::lines() if string::starts_with(l, "ERROR ")]
for e in errors:
    stdout::writeln(string::strip_prefix(e, "ERROR "))
```

The session below feeds the running program one line at a time. Each `> stdin` line is one
line of input, and each `=` line is what the program wrote in response.

```text session
> stdin INFO started
> stdin ERROR disk full
= disk full
> stdin INFO retrying
> stdin ERROR timeout on db
= timeout on db
> stdin-close
```

The program is the one a batch job would use, and its source has no streaming construct. The
comprehension computes each element from one input element, and the loop writes each element as
soon as it exists, so each line of output follows its line of input.

## When an answer exists

An aggregate is different. `sum` over a collection is one value, and that value depends on every
element, so it exists when the collection is complete. Over a live source, the collection is
complete when the source ends.

```python serve
import std::io::stdin
import std::io::stdout
import std::string

alerts = [
    string::strip_prefix(l, "ERROR ")
    for l in stdin::lines()
    if string::starts_with(l, "ERROR ")
]

for a in alerts:
    stdout::writeln("PAGE: " + string::to_upper(a))

count = sum([1 for a in alerts])
stdout::writeln("alerts: " + string::from_int(count))
```

```text session
> stdin ERROR disk full
= PAGE: DISK FULL
> stdin INFO retrying
> stdin ERROR timeout on db
= PAGE: TIMEOUT ON DB
> stdin-close
= alerts: 2
```

The rule behind both programs separates two things that most languages merge: whether a value
can change, and when it is known. `alerts` is an immutable value. Nothing ever replaces an
element of it. Its elements are discovered over time, and a program can use the value before
all of it is known.

- **An unbounded collection is an ordinary value.** A program passes it to a function, filters
  it and loops over it like any list.
- **Work on one element runs when that element is known.** The loop writes a page for each
  alert as it arrives.
- **An aggregate waits for the whole collection it depends on.** `count` is one number, so it
  is known when the input ends. It is never 1 now and 2 later.

Cambra also has mutable state, which is a different tool: a cell holds a value that
transactions replace, and it is the subject of [chapter 3](03-state.md).

The same shape over an HTTP request stream never answers, because a server's request stream
does not end. [Chapter 4](04-serving.md) shows the form that does.

## Order, where the program asks for it

Collections are unordered, and a `for` loop's iterations run in any order, in parallel included.
A ledger needs the opposite: each withdrawal is checked against the balance every earlier line
left.

A loop that writes a variable declared outside it runs one iteration at a time, in the source's
order. `:=` declares a mutable variable and writes it.

```python run
import std::io::stdin
import std::io::stdout
import std::string

balance := 0
rejected := 0
for line in stdin::lines():
    amount = string::parse_int(line).unwrap_or(0)
    if amount >= 0 or balance + amount >= 0:
        balance += amount
    else:
        rejected += 1

stdout::writeln(
    "balance " + string::from_int(balance) + ", rejected " + string::from_int(rejected)
)
```

```text stdin
100
-30
-80
10
```

```text output
balance 80, rejected 1
```

The compiler orders this loop because the program states a dependency: each iteration reads the
`balance` the one before it wrote. A loop that states no such dependency stays unordered, and the
runtime is free to run it in parallel. Only a loop whose iterations depend on each other gives
up parallelism.

## Feeds: a topic inside the program

A `Feed` is an append-only collection. `<<` appends to it, and any number of readers consume it.
It plays the role of a topic, with the type of its messages checked and no broker to run.

```python run
import std::io::stdin
import std::io::stdout
import std::string

alerts: Feed(String)
for line in stdin::lines():
    if string::starts_with(line, "ERROR "):
        alerts << string::strip_prefix(line, "ERROR ")

for a in alerts:
    stdout::writeln("PAGE: " + string::to_upper(a))

count = sum([1 for a in alerts])
stdout::writeln("alerts: " + string::from_int(count))
```

```text stdin
INFO started
ERROR disk full
ERROR timeout on db
```

```text output
PAGE: DISK FULL
PAGE: TIMEOUT ON DB
alerts: 2
```

Appends commute, so two loops can feed one topic without coordinating. A feed is also how a
program replies to requests and how a background job receives work, both in
[chapter 4](04-serving.md).

## Grouping a stream

`groupby` works over a live source as it does over a list. Its per-group aggregates answer when
the source ends.

```python run
import std::io::stdin
import std::io::stdout
import std::string

orders = [s for s in stdin::lines() if s != ""]
counts = [
    (sku=max([o for o in g]), sold=sum([1 for o in g]))
    for g in groupby(orders, \o -> o)
]
for c in counts:
    stdout::writeln(c.sku + ": " + string::from_int(c.sold))
```

```text stdin
latte
espresso
latte
latte
```

```text output
espresso: 1
latte: 3
```

## Where this is heading

Three parts of stream processing are not built yet.

- **Timers.** A scheduled job needs a source that produces an element at a time. The spec's
  [7.5 Time](../docs/chl-spec.md#75-time-decided) sketches alarms as a source and sink pair, and
  marks the design open. Today work starts when input arrives: a line, a request, an element of
  a feed.
- **Streaming aggregates.** An aggregate over a live source answers when the source ends. A
  watermark states that no element before a given point is still to come, which lets an
  aggregate over a window of an unbounded stream answer while the stream runs. Watermarks are
  future work.
- **Sequential contexts.** Order is stated today by a dependency between iterations, as in
  [the loop above that keeps a balance](#order-where-the-program-asks-for-it). In the decided
  design a block of code is either sequential or concurrent. Statements in a sequential context run in the order they are
  written, as in Python, and a function body is sequential by default. A module's top level is
  concurrent, and `with concurrency::sequential():` makes a block sequential. A program's order
  is then read from where its code sits, with no dependency analysis to follow
  ([8.5 Ordering and concurrency](../docs/chl-spec.md#85-ordering-and-concurrency)).

Next: [State and transactions](03-state.md).
