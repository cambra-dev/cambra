# 3. State and transactions

**Replaces:** the transactional database, and the locks, retries and isolation-level settings
around it.

A conventional application server keeps its state in a database. A handler reads rows, decides
something, and writes rows back. Whether that is correct is decided outside the handler's code:
by the isolation level, by which statements share a transaction, and by which rows are locked.
Two requests that each read "one seat left" and each sell it is the usual result of getting one
of those wrong.

In Cambra shared state is a variable in the program, and a transaction is a block.

## A cell and a transaction

A `Cell` is state that several loops or routes share. It is read and written only inside
`with begin():`. Each block is one transaction: it reads one consistent snapshot, and its writes
commit together or not at all.

```python run
import std::io::stdout
import std::string

seats: Cell(Int) := 10

for party in [2, 3, 4]:
    with begin():
        seats -= party

stdout::writeln(string::from_int(await_final(seats)))
```

```text output
1
```

The loop is unordered, so its three transactions commit in an order the runtime picks.
`await_final(seats)` is the cell's value once every transaction that can write it has committed.

Reading a cell outside a transaction is refused. A bare read would have to say which commits it
comes after, and only a transaction says that.

<!-- try: Drop the transaction | with begin():\n        seats -= party => seats -= party -->

```text error try
this requires `Transaction` outside a `with begin():` block
```

## Read, check, write

Three parties of four want ten seats. The check and the write are in one transaction, so no two
bookings both see four seats left and both take them.

```python run id=overbooking
import std::io::stdout
import std::string

seats: Cell(Int) := 10
booked: Feed(Int)

for party in [4, 4, 4]:
    with begin():
        if seats >= party:
            seats -= party
            booked << party

stdout::writeln(
    "booked " + string::from_int(sum(booked)) + ", left "
    + string::from_int(await_final(seats))
)
```

```text output
booked 8, left 2
```

Two parties are seated and the third is turned away, whichever order the transactions commit in.
There is no isolation level to choose. Transactions are serializable, and the program cannot ask
for less.

The `booked << party` line is inside the block, so the append happens only if the transaction
commits. This is the transactional outbox pattern with no outbox table: the message is sent
only if the state change it reports commits.

## Aborting

An exception that leaves a block aborts its transaction. None of the block's writes commit,
including the ones made before the `raise`.

The transfer below credits `savings` first and checks `checking` second. In most systems that
order is a bug. Here the abort undoes the credit.

```python run
import std::io::stdout
import std::string

type Insufficient = {need: Int}

checking: Cell(Int) := 100
savings: Cell(Int) := 0

def transfer(amount: Int):
    savings += amount
    if checking < amount:
        raise Insufficient::new(need=amount)
    checking -= amount
    amount

for amount in [30, 500]:
    try:
        with begin():
            transfer(amount)
    except Insufficient:
        pass

stdout::writeln(
    "checking " + string::from_int(await_final(checking)) + ", savings "
    + string::from_int(await_final(savings))
)
```

```text output
checking 70, savings 30
```

The transfer of 500 credited `savings` and then raised, and the credit is gone.

`transfer` reads and writes cells and contains no `with begin():`. It runs in its caller's
transaction. The compiler infers that `transfer` requires a transaction and refuses a call from
outside one, so a function that touches shared state cannot be called unprotected.
[Chapter 6](06-capabilities.md) shows that contract written out.

An exception that nothing catches is a compile error, so a forgotten case cannot crash a
running program.

<!-- try: Forget to catch it | try:\n        with begin():\n            transfer(amount)\n    except Insufficient:\n        pass => with begin():\n        transfer(amount) -->

```text error try
Insufficient
```

## Two writers

Two loops write one cell. In a conventional system this is two services and a shared table, and
a missing lock loses an update. Here both loops are in one program, and the compiler knows every
writer of `stock`.

```python run
import std::io::stdout
import std::string

stock: Cell(Int) := 10

for qty in [3, 4]:
    with begin():
        stock += qty

for qty in [2, 5]:
    with begin():
        if stock >= qty:
            stock -= qty

stdout::writeln(string::from_int(await_final(stock)))
```

```text output
10
```

Seven units arrive and seven leave, so every commit order ends at 10. The second loop's guard
reads a `stock` that is consistent with every commit before it, whichever loop made them.

## What a transaction costs

A transaction is not a network round trip. The state lives in the process that runs the
handler, so a read is a memory read. The compiler sees every transaction in the program, so it
knows which ones can conflict and which never touch the same state.

A database has to serve any client that connects, so it learns what a transaction does one
statement at a time. That is why databases offer weaker isolation levels: full serializability
is expensive when the engine cannot see what comes next. A Cambra program is the only reader and
writer of its state. Because the runtime can see the whole program, it can make transactions run
fast without giving up serializability, and there is no weaker level to choose.

Next: [Serving](04-serving.md).
