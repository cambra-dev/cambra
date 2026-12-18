# 5. Refinement types

**Replaces:** runtime validation: `CHECK` constraints, validator libraries, defensive `if`
statements, and the tests written to check an invariant that is stated nowhere.

Every backend has rules like "stock is never negative" and "a discount is between 0 and 100".
They live in a `CHECK` constraint that fires in production, in a validator one endpoint calls and
another forgets, in an assertion, or in the head of whoever wrote the code. When the rule is
broken, the system finds out at run time.

A refinement type is a type with a condition attached: `{Int where _ >= 0}` is the integers that
are at least zero. The compiler proves the condition at every place a value enters the type. It
does this with an SMT solver (Z3) at compile time, so the check costs nothing when the program
runs and no call site can skip it.

This is not full formal verification, and you do not write proofs. You state the rule once, in a
type, and the compiler holds every caller and every write to it.

## A contract in a signature

`_` stands for the value. A price is never negative, and a discount is a whole percentage.

```python run
import std::io::stdout
import std::string

def percent_off(price: {Int where _ >= 0}, pct: {Int where 0 <= _ and _ <= 100}) => Int:
    price * (100 - pct) // 100

stdout::writeln(
    "espresso " + string::from_int(percent_off(300, 10)) + ", latte "
    + string::from_int(percent_off(500, 25))
)
```

```text output
espresso 270, latte 375
```

A call that breaks the contract does not compile. The report shows the type the argument needed
and the type it has.

<!-- try: Give 110% off | percent_off(300, 10) => percent_off(300, 110) -->

```text error try
expected {Int where 0 <= _ and _ <= 100}, found {Int where _ == 110}
```

The standard library uses the same mechanism. An HTTP status is refined to a valid range, so
`http::Response::new(700, ...)` is a compile error.

## A type that carries its contract

A rule that recurs gets a name. `Qty` is a nominal type over a refinement. Every `Qty::new(...)`
is checked where it is written, and code that receives a `Qty` never checks again.

```python run
import std::io::stdout
import std::string

type Qty = {Int where _ >= 0}

line_items = [
    (sku="tee", qty=Qty::new(2)),
    (sku="mug", qty=Qty::new(0)),
    (sku="cap", qty=Qty::new(5)),
]

stdout::writeln(string::from_int(sum([i.qty.extract() for i in line_items])))
```

```text output
7
```

<!-- try: Order -3 mugs | Qty::new(0) => Qty::new(-3) -->

```text error try
expected {Int where _ >= 0}, found {Int where _ == -3}
```

## A rule on state

A refinement on a cell is a `CHECK` constraint that fires at compile time. The cell's type states
the rule once, and every write in the program is checked against it.

```python run id=stock
import std::io::stdout
import std::string

stock: Cell({Int where _ >= 0}) := 5

def set_count(n: {Int where _ >= 0}):
    before = stock
    stock := n
    before

replaced = with begin():
    set_count(12)

stdout::writeln(
    "replaced " + string::from_int(replaced) + ", now "
    + string::from_int(await_final(stock))
)
```

```text output
replaced 5, now 12
```

The write `stock := n` is accepted because `n`'s type already says it is non-negative. That moves
the obligation to whoever calls `set_count`:

<!-- try: Count -2 in stock | set_count(12) => set_count(-2) -->

```text error try
expected {Int where _ >= 0}, found {Int where _ == -2}
```

A write the compiler cannot prove is refused too. `n - 1` is negative when `n` is zero:

<!-- try: Write n - 1 | stock := n => stock := n - 1 -->

```text error try
Type mismatch for write to mutable variable `stock`: expected {Int where _ >= 0}
```

This is how a rule propagates. A refined cell puts an obligation on each function that writes
it. A refined parameter passes that obligation to each caller. The chain ends where a value first
enters the program, at a request handler or a file, and that is the one place a runtime check
has to exist. No program can write that check today: the guard that performs it is not built
([Where this is heading](#where-this-is-heading)), so the examples in this chapter start from
literals.

## A contract between two arguments

A refinement can mention other parameters. A sale takes at most what is on hand, and the
compiler then proves that what is left is not negative.

```python run id=after-sale
import std::io::stdout
import std::string

def after_sale(on_hand: {Int where _ >= 0}, qty: {Int where _ >= 0 and _ <= on_hand}) => {Int where _ >= 0}:
    on_hand ^- qty

stdout::writeln(
    "tee " + string::from_int(after_sale(5, 2)) + ", mug "
    + string::from_int(after_sale(3, 3))
)
```

```text output
tee 3, mug 0
```

Overselling is a compile error, and the report substitutes the actual stock into the rule:

<!-- try: Sell 4 of 3 | after_sale(3, 3) => after_sale(3, 4) -->

```text error try
expected {Int where _ >= 0 and _ <= 3}, found {Int where _ == 4}
```

Weakening the contract breaks the proof in the other direction. Without `_ <= on_hand`, the
compiler cannot show the result is non-negative, and it says what it could show instead:

<!-- try: Drop the upper bound | qty: {Int where _ >= 0 and _ <= on_hand} => qty: {Int where _ >= 0} -->

```text error try
annotated as {Int where _ >= 0}, but inferred as {Int where _ == on_hand - qty}
```

A note on `^-`. Arithmetic that records its result in the type is spelled with a `^` prefix
(`^+`, `^-`), and plain `-` computes the same number with a plain `Int` type.

## Where this is heading

The examples above discharge every obligation from a literal or from a type that already carries
the fact. The piece that is decided and not built is the guard: an `if` or an `assert` that
establishes a refinement on the path it protects
([6. Types](../docs/chl-spec.md#6-types-informal-sketch), "function contracts").

That is what connects a refinement to untrusted input. A request body is an arbitrary `Int`. A
guard turns it into a `{Int where _ >= 0}` on one branch, and that branch is the only one allowed
to write the cell.

```python direction
inventory: Cell(Map(String, {Int where _ >= 0})) := box(map(["tee": 5]))

def reserve(sku: String, qty: Int) => Bool:
    assert qty > 0
    match inventory[sku]:
        case Option::some(stock):
            if stock >= qty:
                inventory[sku] := stock - qty
                True
            else:
                False
        case Option::none:
            False
```

In the decided language, deleting the `if stock >= qty:` guard makes the write a type error, and
restoring it makes the program compile. Today's compiler does not read a guard as a refinement,
so it refuses this write with or without the guard. If you edit the cell example above to guard
a subtraction, you will see that refusal.

An `assert` is discharged in one of two ways. One that the compiler can prove is checked at
compile time and erased. One that it cannot prove stays as a runtime check at that line. Either
way the condition is checked, and the author writes no proof.

**One spelling for arithmetic.** The split between `^-` and `-` is temporary
([type-inference.md](../src/ccl/design/type-inference.md)). Plain operators will carry the
refinement, and the `^` operators will go away.

Next: [Capabilities](06-capabilities.md).
