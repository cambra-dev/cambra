# 6. Capabilities

**Replaces:** conventions and code review. "Pricing code never touches the database." "Only the
billing service writes invoices." "Don't call that inside a transaction."

A refinement ([chapter 5](05-refinements.md)) says what a value is. A capability says what a
function does besides return a value: which state it reads and writes, which feeds it appends to,
whether it needs a transaction, what it can raise.

In most languages that information is in the function's body and nowhere else. A reviewer learns
it by reading the body and everything the body calls. In Cambra the compiler infers it for every
function, makes it part of the function's type, and checks it against whatever bound the author
wrote.

This matters more when the author is an agent. A capability bound is a statement about a
function that stays true however the body is rewritten.

## A function that touches nothing

`requires` lists what a call needs from where it is made. `causes` lists what it does.
`requires nothing causes nothing` is a checked promise that the function is pure.

```python run id=pure
import std::io::stdout
import std::string

tax_pct: Cell(Int) := 20
receipts: Feed(Int)

def line_price(qty: Int, unit_cents: Int, member: Bool) => Int requires nothing causes nothing:
    base = qty * unit_cents
    base - base // 10 if member else base

def with_tax(cents: Int) => Int:
    cents + cents * tax_pct // 100

for member in [False, True]:
    with begin():
        receipts << with_tax(line_price(3, 450, member))

stdout::writeln(string::from_int(sum(receipts)))
```

```text output
3078
```

`with_tax`'s signature states no `requires` or `causes` clause, so the compiler infers both: it
reads `tax_pct`, so it requires a transaction. `line_price` is bounded. An edit that makes it
read state is refused, and the report points at both the read and the promise it breaks.

<!-- try: Read the tax rate in the pure function | base = qty * unit_cents => base = qty * unit_cents * (100 + tax_pct) // 100 -->

```text error try
this has `Transaction`, which the definition's clause, bounded by `only` or `nothing`, does not list
```

## An allow-list of effects

`causes only` names every effect a function may have. `place_order` may write the order count.

```python run id=narrow
import std::io::stdout
import std::string

orders: Cell(Int) := 0
revenue_cents: Cell(Int) := 0

def place_order(qty: Int) causes only WriteCell(orders):
    orders += qty

def settle(cents: Int) causes only WriteCell(revenue_cents):
    revenue_cents += cents

for qty in [2, 3]:
    with begin():
        place_order(qty)
        settle(qty * 450)

stdout::writeln(
    "orders " + string::from_int(await_final(orders)) + ", revenue "
    + string::from_int(await_final(revenue_cents))
)
```

```text output
orders 5, revenue 2250
```

A later edit that makes `place_order` move money is a compile error. It does not depend on a
reviewer noticing.

<!-- try: Let place_order move money | orders += qty\n\ndef settle => orders += qty\n    revenue_cents += qty * 450\n\ndef settle -->

```text error try
this has `WriteCell(revenue_cents)`, which the definition's clause, bounded by `only` or `nothing`, does not list
```

## Sandboxing a callback

A function-typed parameter written without clauses, `rule: Int => Int`, admits only a function
that requires and causes nothing. A plug-in pricing rule cannot touch state, whoever wrote it.

```python run id=plugin
import std::io::stdout
import std::string

rule_calls: Cell(Int) := 0

def half_off(cents: Int) => Int:
    cents // 2

def counted(cents: Int) => Int:
    rule_calls += 1
    cents

def reprice(prices, rule: Int => Int):
    [rule(p) for p in prices]

for p in reprice([400, 350], half_off):
    stdout::writeln(string::from_int(p))
```

```text output
200
175
```

`counted` has the right argument and result types, and it writes a cell. Passing it is refused.

<!-- try: Pass the rule that writes state | reprice([400, 350], half_off) => reprice([400, 350], counted) -->

```text error try
which the function type it must have does not state
```

## Contracts you did not write

Inference derives a contract for every function. `cambra check` prints the contracts of a
module's public members. This module states none of them:

```python check name=wallet.cambra group=bank
pub type Overdrawn = {short_by: Int}

balance: Cell(Int) := 0
history: Feed(Int)

pub def deposit(cents: Int):
    balance += cents
    history << cents

pub def withdraw(cents: Int):
    if balance < cents:
        raise Overdrawn::new(short_by=cents - balance)
    balance -= cents
    history << -cents

pub def fee(cents: Int) => Int:
    cents // 100 + 25

pub def closing():
    await_final(balance)
```

```text output
module wallet
pub type Overdrawn = {wallet::short_by: Int}
pub deposit: Int => {} requires Transaction, ReadCell(Module::*) causes Append(history), WriteCell(Module::*)
pub withdraw: Int => {} requires Transaction, ReadCell(Module::*) causes Append(history), Raise(wallet::Overdrawn), WriteCell(Module::*)
pub fee: Int => Int
pub closing: () => Int
run, since its top level causes `WriteCell(balance)`
```

Read `withdraw`'s line. It needs a transaction, it reads and writes the module's cells, it
appends to `history`, and it can raise `Overdrawn`. `fee`'s line lists no `requires` or `causes`
clause. An interface line shows what inference found, so `fee` requires nothing and causes
nothing: it is pure. None of that was typed by the author, and all of it is checked at every
call.

The interface is what a caller, a reviewer or an agent needs to know about the module, and it is
generated from the code, so it cannot be out of date.

A program that uses the module has to respect the contracts. `withdraw` can raise, so its
caller handles `Overdrawn`:

```python run name=main.cambra group=bank root
import std::io::stdout
import std::string

run wallet as acct

for op in [(deposit=500, withdraw=300), (deposit=100, withdraw=900)]:
    try:
        with begin():
            acct::deposit(op.deposit)
            acct::withdraw(op.withdraw)
    except acct::Overdrawn:
        pass

stdout::writeln(string::from_int(acct::closing()))
```

```text output
200
```

The second transaction deposits 100, fails to withdraw 900, and is rolled back whole, deposit
included.

## The outside world

The same mechanism covers effects outside the program. Reading a clock or an input requires
`ObserveWorld`, and writing to an output causes `AffectWorld`. `receipt_line` below promises to
do neither, and `print_receipt`, which has no clauses, is inferred to cause `AffectWorld`
because it writes to standard output.

```python run id=world
import std::io::stdout
import std::string

def receipt_line(item: String, cents: Int) => String requires nothing causes nothing:
    item + ": " + string::from_int(cents)

def print_receipt(item: String, cents: Int):
    stdout::writeln(receipt_line(item, cents))

print_receipt("pen", 250)
```

```text output
pen: 250
```

A function that is bounded cannot gain an output by accident:

<!-- try: Log from the pure function | \n    item + ": " + string::from_int(cents) => \n    stdout::writeln(item)\n    item + ": " + string::from_int(cents) -->

```text error try
this has `AffectWorld`, which the definition's clause, bounded by `only` or `nothing`, does not list
```

## Where this is heading

Standard output and HTTP replies are the outputs a program has today. Outbound calls to other
services are not built yet. They are specified to cause `AffectWorld` like any other output
([6.9 Capabilities](../docs/chl-spec.md#69-capabilities)), so "this function cannot call the
payment provider" is a bound that a signature written today already states.

Next: [Reload and branching](07-reload.md).
