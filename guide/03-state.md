# 3. State and transactions

**Replaces:** the transactional database, and the locks, retries and isolation-level settings
around it.

In a conventional backend the application server holds no state. Each request reads rows, decides
something, and writes rows back. Correctness depends on the isolation level, on which statements
share a transaction, and on whether anyone remembered `SELECT ... FOR UPDATE`. The race where two
requests both see one seat left is a bug in code that looks correct.

In Cambra shared state is a variable in the program, and a transaction is a block.

## A cell and a transaction

A `Cell` is state that several loops or routes share. It is read and written only inside
`with begin():`. Each block is one transaction: it reads one consistent snapshot, and its writes
commit together or not at all.

```python run
seats: Cell(Int) := 10

for party in [2, 3, 4]:
    with begin():
        seats -= party

await_final(seats)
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
seats: Cell(Int) := 10
booked: Feed(Int)

for party in [4, 4, 4]:
    with begin():
        if seats >= party:
            seats -= party
            booked << party

(seats_left=await_final(seats), seats_booked=sum(booked))
```

```text output
(seats_booked: 8, seats_left: 2)
```

Two parties are seated and the third is turned away, whichever order the transactions commit in.
There is no isolation level to choose. Transactions are serializable, and the program cannot ask
for less.

The `booked << party` line is inside the block, so the append happens only if the transaction
commits. This is the transactional outbox pattern with no outbox table: a message and the state
change that justifies it cannot come apart.

## Aborting

An exception that leaves a block aborts its transaction. None of the block's writes commit,
including the ones made before the `raise`.

The transfer below credits `savings` first and checks `checking` second. That order is a bug
in most systems. Here it is harmless.

```python run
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

(checking=await_final(checking), savings=await_final(savings))
```

```text output
(checking: 70, savings: 30)
```

The transfer of 500 credited `savings` and then raised, and the credit is gone.

`transfer` reads and writes cells and contains no `with begin():`. It runs in its caller's
transaction. The compiler infers that `transfer` requires a transaction and refuses a call from
outside one, so a function that touches shared state cannot be called unprotected.
[Chapter 6](06-capabilities.md) shows that contract written out.

An exception nothing catches is a compile error. A program cannot crash on a forgotten case.

<!-- try: Forget to catch it | try:\n        with begin():\n            transfer(amount)\n    except Insufficient:\n        pass => with begin():\n        transfer(amount) -->

```text error try
Insufficient
```

## Two writers

Two loops write one cell. In a conventional system this is two services and a shared table, and
the lost-update bug is one missing lock away. Here both loops are in one program, and the
compiler knows every writer of `stock`.

```python run
stock: Cell(Int) := 10

for qty in [3, 4]:
    with begin():
        stock += qty

for qty in [2, 5]:
    with begin():
        if stock >= qty:
            stock -= qty

await_final(stock)
```

```text output
10
```

Seven units arrive and seven leave, so every commit order ends at 10. The second loop's guard
reads a `stock` that is consistent with every commit before it, whichever loop made them.

## What a transaction costs

A transaction is not a round trip. The state lives in the process that runs the handler, so a
read is a memory read. The compiler sees every transaction in the program, so it knows which ones
can conflict and which never touch the same state.

That is the trade Cambra makes in this chapter. The program gives up the ability to reach around
the transaction system. In return, serializability is the default and the only option, and the
runtime has the whole program in view to make it fast.

## Where this is heading

- **Durability.** The runtime keeps state in memory today and persists nothing
  ([durability.md](../docs/durability.md)). A restart starts every cell from its initializer.
  State survives a code change through hot reload ([chapter 7](07-reload.md)). Durable state is
  the work that turns this chapter's claim from "replaces the transaction logic" into "replaces
  the database".
- **Reading at a time.** `with t = begin():` names the transaction's commit time, so a query can
  read a whole collection as of that time. It is decided and not implemented
  ([8.2 Transactions](../docs/chl-spec.md#82-transactions-with-begin)).

Next: [Serving](04-serving.md).
