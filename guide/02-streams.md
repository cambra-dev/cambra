# 2. Streams

**Replaces:** the message queue, the consumer workers that read it, and the stream processor
beside them.

A conventional backend keeps data at rest in a database and data in motion in a queue, and writes
each kind of code twice: a query for the table, a consumer loop for the topic. The consumer has
its own deployment, its own offset bookkeeping, and its own failure modes.

In Cambra a live source is a collection. The comprehension from [chapter 1](01-queries.md) runs
over it unchanged, and it answers as elements arrive.

## A filter that streams

`stdin()` is a collection with one element per line of standard input. This program is the
filter stage of a log pipeline.

```python serve
import std::string

[string::strip_prefix(line, "ERROR ") for line in stdin() if string::starts_with(line, "ERROR ")]
```

The session below feeds the running program one line at a time. Each `> stdin` line is one
line of input, and each `=` line is what the program printed in response.

```text session
> stdin INFO started
> stdin ERROR disk full
= "disk full"
> stdin INFO retrying
> stdin ERROR timeout on db
= "timeout on db"
> stdin-close
```

The program is the one a batch job would use. Nothing in the source says "streaming". A
comprehension computes each element from one input element, so each output exists as soon as its
input does.

## When an answer exists

An aggregate is different. `sum` over a collection is one value, and that value depends on every
element, so it exists when the collection is complete. Over a live source, the collection is
complete when the source ends.

```python serve
import std::string

alerts = [string::strip_prefix(l, "ERROR ") for l in stdin() if string::starts_with(l, "ERROR ")]

(
    pages=["PAGE: " + string::to_upper(a) for a in alerts],
    count=sum([1 for a in alerts]),
)
```

```text session
> stdin ERROR disk full
> stdin INFO retrying
> stdin ERROR timeout on db
> stdin-close
= (count: 2, pages: ["PAGE: DISK FULL", "PAGE: TIMEOUT ON DB"])
```

This is the rule to keep in mind for the rest of the guide. A value in Cambra never changes. A
program does not read a count that is 1 now and 2 later. It reads the count, and the read waits
until the count is known. Code that needs an answer while the stream is still running keeps
state in a cell and reads it in a transaction, which is [chapter 3](03-state.md).

The same shape over an HTTP request stream never answers, because a server's request stream
does not end. [Chapter 4](04-serving.md) shows the form that does.

## Order, where the program asks for it

Collections are unordered, and a `for` loop's iterations run in any order, in parallel included.
A ledger needs the opposite: each withdrawal is checked against the balance every earlier line
left.

A loop that writes a variable declared outside it runs one iteration at a time, in the source's
order. `:=` declares a mutable variable and writes it.

```python run
import std::string

balance := 0
rejected := 0
for line in stdin():
    amount = string::parse_int(line).unwrap_or(0)
    if amount >= 0 or balance + amount >= 0:
        balance += amount
    else:
        rejected += 1

(balance=balance, rejected=rejected)
```

```text stdin
100
-30
-80
10
```

```text output
(balance: 80, rejected: 1)
```

The compiler orders this loop because the program states a dependency: each iteration reads the
`balance` the one before it wrote. A loop that states no such dependency stays unordered, and the
runtime is free to run it in parallel. Ordering is something a program asks for, by what it
reads and writes, and pays for only there.

## Feeds: a topic inside the program

A `Feed` is an append-only collection. `<<` appends to it, and any number of readers consume it.
It plays the role of a topic, with the type of its messages checked and no broker to run.

```python run
import std::string

alerts: Feed(String)
for line in stdin():
    if string::starts_with(line, "ERROR "):
        alerts << string::strip_prefix(line, "ERROR ")

(
    pages=["PAGE: " + string::to_upper(a) for a in alerts],
    count=sum([1 for a in alerts]),
)
```

```text stdin
INFO started
ERROR disk full
ERROR timeout on db
```

```text output
(count: 2, pages: ["PAGE: DISK FULL", "PAGE: TIMEOUT ON DB"])
```

Appends commute, so two loops can feed one topic without coordinating. A feed is also how a
program replies to requests and how a background job receives work, both in
[chapter 4](04-serving.md).

## Grouping a stream

`groupby` works over a live source as it does over a list. Its per-group aggregates answer when
the source ends.

```python run
orders = [s for s in stdin() if s != ""]
[sum([1 for o in g]) for g in groupby(orders, \o -> o)]
```

```text stdin
latte
espresso
latte
latte
```

```text output
{"espresso": 1, "latte": 3}
```

## Where this is heading

Two pieces of the stream story are specified and not built yet.

- **Timers.** A scheduled job needs a source that produces an element at a time. The spec's
  [7.5 Time](../docs/chl-spec.md#75-time-decided) sketches alarms as a source and sink pair, and
  marks the design open. Today work starts when input arrives: a line, a request, an element of
  a feed.
- **More aggregates.** `count`, `avg` and `len` are planned
  ([7.1 Aggregates](../docs/chl-spec.md#71-aggregates)). A count is `sum([1 for x in xs])` today.

Next: [State and transactions](03-state.md).
