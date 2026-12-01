# Proposed CHL ordering and completion rules

## Loop order

| Loop header (unkeyed spellings provisional) | Rule |
| --- | --- |
| `for x in xs:` | Infer whether the body requires source-position order, as today. |
| `unordered for x in xs:` | Reject a body that requires source-position order, including through a call. |
| `ordered for x in xs:` | Run iterations in source-position order. Require orderable positions. |
| `for req in requests ordered per req.sku:` | Preserve source-position order within each group of equal SKUs. Reject a body that requires source-position order across groups. |

If requests arrive as A₁, B₁, A₂, keyed by SKU, `ordered per` puts A₁ before A₂. B₁ may reserve
stock before, between, or after them. Incrementing a shared induction variable would require order
across SKUs. Updating a shared Cell in a transaction allows either commit order across SKUs.

## Calls that can raise

Require `try` at a call that can raise, including through a callback. In
`enabled and try validate(req)`, validation can raise only when `enabled` is true.
The exception propagates to the enclosing matching `except`.

## Order between arguments and operands

Flag sibling arguments or operands whose effects require written order. Inside one transaction,
if `reserve(sku)` writes the stock that `remaining(sku)` reads, write the calls as separate
statements before passing their results to `make_receipt`.

Allow the selection dependencies expressed by `and`, `or`, and conditionals. In
`k in m.keys() and m[k]! > 0`, the guard establishes that the lookup is valid. Check ordinary
arguments and operands within each branch. Whether a violation is a lint or an error is open.

## Collection boundedness and completion

Track whether a collection is bounded and what input a result needs to become available.
An input limited to one element can stay silent forever. Membership can establish presence on the
first match in an unbounded collection. Absence is known once every position that could contain
a match is final.

### Two loops writing the same variable

Reject a second loop that continues the history of a `Mut` written by a first loop over an
unbounded source. All writes in the first loop precede the first write in the second, even
when both loops receive the same arrivals.

```python
total := 0
for req in requests:
    total += req.credit
for req in requests:
    total -= req.debit
```

At `total -= req.debit`, report “This update needs the final value of `total` from the first
loop over `requests`, which can stay open.” Point to that loop. A helper that writes `&total`
has the same dependency. A completed first batch can seed a live second loop. Two live loops
with independent accumulators can both advance.

A Cell (`Mut(Int, Txn)`) admits both writers when each update is inside `with begin():`. Each
transaction reads the value at its commit position. Either loop can commit while the other is
still receiving requests. To require each credit followed by its own debit in arrival order,
put both induction updates in one loop.

### Completing a group in an unbounded collection

Infer from filters which inputs can contribute to a requested group, including filters inside a
helper. A ledger importer assigns each finite batch a receipt day at intake and preserves that day
on retry. The ledger accepts a posting until two days after its posting day, inclusive.

```python
def admitted(batches):
    [p for b in batches for p in b.postings if b.received_day <= p.day + 2]

def daily_total(batches, account, day):
    sum([p.amount for p in admitted(batches) if p.account == account and p.day == day])
```

For day 4, the filter gives `b.received_day <= 6`. Batches can run in any order. A day-6 batch
can contribute even after a day-7 batch has been processed. The sum settles once every importer
that can supply the account has finished supplying batches through day 6 and the sum includes all
qualifying postings from those batches. At that point an empty group sums to zero. Grouping by
`(account, day)` gives each present group the same completion condition while new groups can
still appear.

An importer can leave receipt day 6 open indefinitely. If a caller requires a guaranteed reply
and the checker cannot establish progress from the adjustments importer, report “This day-4 total
waits for adjustments to finish supplying batches through receipt day 6.”

### Which waits are errors?

- **A live result needs the end of its own input.** Reject a per-request reply that reads
  `total` after the credit loop, even if the replying loop iterates the same requests. A reply
  from inside the credit loop can use the running total. A transaction can read a Cell's
  snapshot while writers are live. Reject `await_final(cell)` in the reply's dependencies if
  a writer of that Cell stays live for the service's lifetime. Report the read and the writer.
- **A consumer needs an entire live collection.** At the sum in a balance reply, report
  “This reply needs all deposits. The deposit endpoint remains open while serving requests.”
  A filtered sum can settle earlier under the
  [group completion rule](#completing-a-group-in-an-unbounded-collection).
  A transaction that stores a whole collection has the same completion requirement as any other
  consumer of its final value.
- **Completion depends on itself.** Reject a write whose input requires its own writer to
  finish, even over a finite source. For example, if `b` is seeded with `await_final(a)` and
  a writer of `a` needs `b`, report the dependency from the write through the seed and back
  to the writer. Apply the check only where the value is demanded. A skipped operand of `and`
  or `or` introduces no wait.

A batch command can intentionally wait for EOF on standard input to print a total. Its result
is available if EOF arrives. For waits whose completion the compiler cannot establish, the open
choice is whether to accept them, require proof everywhere, or require proof only at interfaces
that promise a result.

### Where a language construct would help

The two-loop check can use the existing distinction between an induction variable and a Cell.
An `ordered` header sequences positions within a loop. The later loop still needs the first
loop to finish.

An explicit final read and an input requirement are candidates for making waits visible in
accepted programs.

- A final read such as `closing_total = final(total)` could mark the use of an induction
  variable's value after its loop. This would make an intentional batch wait visible at the
  read. Writing it would still require checking the source for completion.
- A generic batch function could declare `requires Completes(xs)`. A caller would have to
  establish that `xs` reaches completion under its input assumptions. A bound on the number
  of elements alone would not discharge it. Such a requirement could first be inferred and
  gain a spelling if callers need to state it as part of a public contract.
