# Mutability, transactions, and deferred collections

Cambra's surface language (CHL) is Pythonic: programs reassign variables, accumulate in loops, run
transactions, and stream replies out to sinks. The runtime is a pure dataflow graph over *tilings*,
with no mutable cell anywhere. This document is the design of mutable state and how the compiler
reconciles it with that runtime:

- [Summary](#summary) through [Garbage collection](#garbage-collection) give the model a program
  sees: values and places, local mutable variables under Mutable Value Semantics, transactional
  cells in realms and the references to them, versions and views, and deferred collections.
- [The idea in one line](#the-idea-in-one-line) through
  [Conditionals in loops and transactions](#conditionals-in-loops-and-transactions) give the
  realization: the history model that makes mutation, transactions and feeds one idea, and how
  lowering, `mut_elim`, `channelize`, planning and the runtime engines eliminate them into pure
  dataflow.

The CHL spec states the rules a program follows ([8. Mutability, transactions, and
feeds](../../../docs/chl-spec.md#8-mutability-transactions-and-feeds), with [3.7 Feed
operator](../../../docs/chl-spec.md#37-feed-operator-), [6.9
Capabilities](../../../docs/chl-spec.md#69-capabilities) and [9.
Modules](../../../docs/chl-spec.md#9-modules)). This document gives the reasons for them and the
mechanisms behind them. A section that begins **Not implemented** describes accepted design that the
compiler does not build yet, and the spec marks its rules **[Decided]**. [Not yet
implemented](#not-yet-implemented) lists that design in the order it is to land.

## Summary

**Values, places and variables.** A value is immutable data. A place holds a value: `Mut` and
`Cell` are mutable places, and `Feed` and `OnceMap` are immutable places whose values are defined
piecewise. A variable of one of these four types is a place variable: it names a place, and it is
never stored in data, returned or aliased. Every other variable is a value variable. A reference
value, such as a `Ref` or a key, points at a place, and `Ref::new` allocates a place that no
variable names ([Values, Places, and Variables](#values-places-and-variables)).

**Mutable places.** A program chooses between two kinds by type.

- **A `Mut(𝑉)`** is exclusive and sequential. It holds a value under Mutable Value Semantics (MVS),
  is never shared, and never needs a transaction
  ([Mutable Value Semantics](#mutable-value-semantics)).
- **A cell, `Cell(𝑉, 𝑅)`,** is shared and transactional. A `Ref` can point at it, it belongs to a
  realm `𝑅`, and it is read and written only inside a `with begin():` block ([Cells](#cells)). Every
  transaction is strictly serializable. Static analysis never weakens isolation; it lets the engine
  skip work it can prove unnecessary.

**Immutable places: deferred collections.** A `Feed(𝑇)` or a `OnceMap(𝐾, 𝑉)` is a place that holds
an immutable value, defined piecewise. Its contributions combine without order, its value is read
only when final, and it has no history. A module exports values and never places, and it takes
input through functions ([Deferred collections](#deferred-collections),
[Modules and deferred collections](#modules-and-deferred-collections)).

**Borrowing.** A `Mut`, a `Feed` and a `OnceMap` can be borrowed for the duration of a call, marked
`&` at the use, and a root cell's content is lent as a `Mut`. Every contribution to a place variable
is marked at a site in its scope ([Values, Places, and Variables](#values-places-and-variables)).

**References.** A program refers to a place in four ways
([Four kinds of reference](#four-kinds-of-reference)):

- a **borrow**, `&x`, which is not a value and ends with its call;
- a **`Ref(𝑉, 𝑅)`**, an opaque value that points at a cell, which the collector manages;
- a **validated key**, whose referential integrity the compiler checks at each deletion;
- an **unvalidated key**, which the program checks with a guard.

**Versions and views.** These follow from cells:

- A type whose definition reads a cell is a version-indexed type, declared with `requires
  Transaction` ([Versions and version-indexed types](#versions-and-version-indexed-types)).
- A function that reads cells is a view. `@Materialize` makes the system maintain its value,
  inside each writing transaction or after commit ([Views](#views)).
- A refinement in a cell's content type is an invariant over every committed version
  ([Invariants over cell contents](#invariants-over-cell-contents)).

**Execution.**

- A transaction's footprint is its read requirements and write effects, named per place. The
  compiler uses footprints to skip conflict checks, never to weaken isolation
  ([Footprints and elision](#footprints-and-elision)).
- Unreachable cells are reclaimed by reference counting. A program whose type graph of cells has a
  cycle is rejected, so no cell is traced ([Garbage collection](#garbage-collection)).

**Realization.** A `Mut` or a cell denotes a history, a function from a sequencing domain to its
values, and the compiler eliminates every history into a causal recursive definition over pure
dataflow, with each feed an output of it. Loop planning hands each recurrence to an engine: an
induction store for a `Mut` that a loop writes, and an optimistic commit operator for cells
([The model: histories and causal recursion](#the-model-histories-and-causal-recursion),
[Loop planning](#loop-planning-plan_loops-letrec-patterns--transact)).

## Terms

| Term | Meaning |
|---|---|
| **value** | Pure data, which is immutable. Two equal values are interchangeable. |
| **place** | Where a value is held: the place a place variable names, a place allocated with `Ref::new`, or a projection of either (`.f`, `[k]`, `*`, `->`). |
| **reference value** | A value that points at a place: a `Ref`, a `Pin`, a map key or a list index. |
| **value variable** | A variable bound to a value, such as an `=` binding or a plain parameter. |
| **place variable** | A variable whose type is `Mut`, `Cell`, `Feed` or `OnceMap`: it names a place. It is never stored in data, returned, aliased or public, and is borrowed only for the duration of a call. |
| **merge law** | How the contributions to a place combine: overwrite, commutative union or disjoint definition. [The model: histories and causal recursion](#the-model-histories-and-causal-recursion) gives `Mut` and cells the overwrite law. |
| **deferred collection** | A `Feed(𝑇)` or a `OnceMap(𝐾, 𝑉)`: a place that holds an immutable value, defined by contributions that combine without order and read only when final. |
| **declaring scope** | The scope whose declaration introduces a deferred collection. Every contribution to the collection is in it ([Which contributions participate](#which-contributions-participate)). |
| **cell** | A place that holds a shared, mutable value, with concurrent mutation managed by transactions. A `Ref` can point at it. |
| **allocation site** | The `Ref::new` expression that allocated a cell, or the declaration of a root cell. |
| **realm** | The cells and views that can interact transactionally, and their commit order, named by a nominal type with a `std::txn::Realm` instance. A program that declares none uses one unnamed default realm. |
| **`Txn(𝑅)`** | The commit order of realm `𝑅`: the domain of the histories of `𝑅`'s cells. `Txn` alone means the default realm's. |
| **version** | A committed state of one realm's cells: their content after one commit in the realm's commit order. Written `𝜏`. A transaction reads at its **read version**. Inside the transaction, a cell's content is at a position of `to_mut(𝑥)`, the `Mut` seeded at the read version ([Converting a cell to a Mut](#converting-a-cell-to-a-mut)), and a type is checked at the read version and that position. |
| **version-indexed type** | A type declared with `requires Transaction`: one type per version, written `𝑇@𝜏` when the version matters. |
| **view** | A function `() ⇒ 𝑉 requires Transaction` whose definition reads cells. |
| **footprint** | The cells, and the parts of cells, that a transaction reads and writes. |
| **dataflow** | The computation outside every transaction, over immutable data, ordered only by data dependence ([Crossing between dataflow and transactions](#crossing-between-dataflow-and-transactions)). |

## Principles

1. **Isolation is fixed.** Every transaction is strictly serializable. A program that gives up a
   static guarantee gets runtime conflict checks, never weaker isolation.
2. **A contribution goes to exactly one place.** A `Mut` or a cell is a history, and a deferred
   collection is its final value. `Mut`s and deferred collections satisfy the rule because they
   have no aliases. Cells satisfy it because each cell is one place with one history, whether a
   variable names it or a `Ref` points at it.
3. **Only a cell can be pointed at by a `Ref`.** Sharing a mutable place between concurrent
   computations, and storing or returning a reference to one, need a `Ref`. A program that needs
   any of these uses a cell. A key or an index points at a place within a collection, relative to
   that collection.
4. **Static knowledge buys performance, not semantics.** Footprints, commutativity and the type
   graph of cells let the engine skip conflict checks and collector work. The result is the same
   with or without them.
5. **Integrity checks are explicit or proved.** The compiler never inserts a runtime check that
   can fail a transaction. A deletion that could leave a validated key dangling is either proved
   safe or guarded by a check the program writes.

## Values, Places, and Variables

A **value** is pure data, such as an `Int` or a `Ref`. It is immutable.

A **place** holds a value. `Mut` and `Cell` are mutable places: the value a place holds changes over
time. `Feed` and `OnceMap` are immutable places, whose value is defined piecewise elsewhere in the
code.

A **variable** is a name bound to a value or to a place. A variable whose type is `Mut`, `Cell`,
`Feed` or `OnceMap` is a **place variable**, and every other variable is a **value variable**. Place
variables are restricted in how they are used, so that each keeps naming its one place.

A **reference value** is a value that points at a place: a `Ref`, a `Pin`, a map key or a list
index. Dereferencing a reference value reaches its place. `Ref::new` **allocates** a place at run
time. No name in the program denotes such a place, and the program reaches it only through `Ref`s.

Places are mutable or immutable:

| Place | Holds | Contributions |
|---|---|---|
| `Mut(𝑉)` | A mutable value | Exclusive and sequential |
| `Cell(𝑉, 𝑅)` | A mutable value | Shared, in transactions |
| `Feed(𝑇)`, `OnceMap(𝐾, 𝑉)` | An immutable value, defined piecewise | Combine without order; the value is read only when final |

Place variables have rules defining their semantics and governing their use:

| Variable type | Merge law | Contributors | History over | Pointed at by a `Ref` |
|---|---|---|---|---|
| `Mut(𝑉)` | Overwrite | Exclusive and sequenced | Its induction domain | No |
| `Cell(𝑉, 𝑅)` | Overwrite | Serialized by transactions | `Txn(𝑅)` | Yes: `ref(x)` gives a `Ref` |
| `Feed(𝑇)` | Commutative union | Unordered | None | No |
| `OnceMap(𝐾, 𝑉)` | Disjoint definition | Unordered | None | No |

The spec states the rules for place variables ([Places and
values](../../../docs/chl-spec.md#places-and-values)): a place variable is never stored in data,
returned, aliased or public, and no operation moves it; a place type nests in nothing; using a place
variable as a value copies its value at the reader's position; `&x` lends a place for one call or
run and is marked at the use; and a parameter's borrow mode is part of its type, which the body
supplies. Each rule keeps a place variable naming its one place:

- **A borrow is marked at the use, and an unmarked argument is always a copy.** A body's writes,
  contributions and `&` forwarding decide a parameter's mode. A written annotation asserts it, and
  a type with no term to infer from states it: a Module type, a trait method's signature, or an
  alias of a function type. A body that starts or stops contributing to a parameter makes every
  caller whose mark disagrees a type error, so no caller's meaning changes silently.
- **A parameter is never rebound locally.** `a := …` on a parameter writes the caller's place. A
  function that wants its own copy writes `b := a`.
- **A projection maps a place to a place.** `.f` and `[k]` extend a place's path from the same
  root, by rule 3 of [The rules](#the-rules). `*r` is the place of the content of the cell `r`
  names, rooted at that cell, and `r->f` is `(*r).f`. A function call yields a value, never a
  place.
- **No operation moves a place variable.** A place variable is introduced by its declaration and
  ends with its scope. [Parameter conventions](#parameter-conventions) lists no consume convention.
- **A place variable is never public.** A module exports a place's value, `pub output = f`, and
  no module names a place that another module declares; it calls one of that module's functions
  instead. The declaring module may still lend its place as any borrow does, with `&` at a call of
  another module's function, `lib::bump(&cnt)`, or at a `run` statement, for the duration of that
  call or run.

| Written | Lends |
|---|---|
| `f(&n)`, with `n = 3` a value variable | Nothing: a type error |
| `tally(&counts, order)` | `counts` |
| `&xs.push(v)`, which is `(&xs).push(v)` | `xs` |
| `&s.cart.items.push(v)` | `s.cart.items`, not `s` |
| `swap(&xs[i], &xs[j])` | `xs[i]` and `xs[j]`, which must be disjoint |
| `x = &stack.pop()` | `stack`; `x` is bound to the result |
| `&*r`, with `r: Ref(𝑉)` | The content of the cell `r` names |
| `&r->items.push(v)` | Field `items` of that cell's content |
| `&r`, with `r: Ref(𝑉)` an immutable binding | Nothing: a type error |
| `&x`, with `x: Mut(Ref(𝑉))` | The variable `x`: which cell it refers to |
| `&*x` or `&x->items`, with `x: Mut(Ref(𝑉))` | The content of the cell `x` refers to, or its field `items` |

Footprints and exclusivity use the lent path, so `&s.cart.items.push(v)` does not overlap a use of
`s.name`. Only a place is lent. A temporary is not a place, so `xs.sorted().push(v)` is a type
error when `push` takes a `Mut(Self)` receiver.

Every contribution to a place variable is therefore marked at a site in the variable's scope: `:=`
and the other assignment operators, `<<`, `m[k] = v`, and `&x` in a borrowing position. A `def`
never writes a captured `Mut`, by rule 2 of [The rules](#the-rules). A contribution to a deferred
collection inside a `def` that captures it is a site in the collection's scope when the `def` is in
that scope ([Which contributions participate](#which-contributions-participate)). A caller of that
`def` does not see the contribution, as it does not see any write a function makes to its own
module's cells; the function's inferred effects record it.

A cell is written with the same marks as a local `Mut`. A transaction makes the cells it touches
appear exclusive to it, because transactions are serializable. Sharing happens between
transactions, outside any one block.

A place is accessed in three ways:

| Access | Marked by | Lasts | Who can contribute | Where the contributions are found |
|---|---|---|---|---|
| Copy | Nothing | It is a value | No one | Nowhere: no one contributes to a copy |
| Borrow | `&x` at the use | One call | The callee: exclusively for a `Mut`, shared for a deferred collection | In the variable's scope |
| `Ref` | Nothing at the call | Until the collector reclaims the cell | Any holder of the `Ref`, inside a transaction in the cell's realm | At each write site, `r->f := v`, and in the inferred `WriteCell` effects ([Footprints are requirements and effects](#footprints-are-requirements-and-effects)) |

A `Ref` gives mutable access with no marker at the call, because pointing at a place is what a `Ref`
is for (principle 3). The search of a place variable's scope therefore finds every contribution to a
`Mut`, a deferred collection and a root cell named directly, and no write to a cell reached through
a `Ref`. Footprints find those. A closure that holds a `Ref` and writes its cell is called with no
marker, and its effects record the write. No `Ref` points at a deferred collection, so a borrow is
the only way to contribute to one from outside its declaring scope.

An allocated place's content is reached through `*` or `->` (`to_mut`), which yields a `Mut` for
the duration of the access.

The merge law decides the rest. Overwrites do not commute, so the contributors to a `Mut` are
exclusive and sequenced, and the contributors to a cell are serialized by transactions. Unions
commute and disjoint definitions do not overlap, so the contributors to a deferred collection need
neither, and a deferred collection has no history to read.

## Mutable Value Semantics

The rules in this section are `Mut`'s. [Values, Places, and Variables](#values-places-and-variables)
states which of them deferred collections and cells share.

### The rules

MVS (Racordon et al., "Implementation Strategies for Mutable Value Semantics", 2022, the model of
the Hylo language) has four rules:

1. **Values are independent.** `b = a` copies `a`'s value. A write through one name is never
   visible through another.
2. **References are second-class.** A reference exists only as a `Mut` parameter for the duration
   of a call. It cannot be stored, returned or captured by a closure that outlives the call. MVS
   needs no lifetimes because every reference ends with its call.
3. **Writing a part writes the whole.** `m[k]!.f += 1` writes one field of one entry of `m`, in
   place.
4. **Exclusivity.** While a value is passed for mutation, nothing else accesses it.
   `swap(&xs[i], &xs[j])` is legal only where `xs[i]` and `xs[j]` are disjoint.

The rules hold at the granularity of parts:

- **Paths are write targets.** `m[k].f := v` writes a part, and a path can be passed to a `Mut`
  parameter. The history records the write at that path.
- **Exclusivity is checked per part.** Two `Mut` arguments must be disjoint paths. Disjointness of
  computed indices (`i != j`) is a refinement obligation discharged by z3.

[No aliasing: `Mut` values are second-class
(downward-only)](#no-aliasing-mut-values-are-second-class-downward-only) and [`Feed` is a CCL
type](#feed-is-a-ccl-type) give the checks. A `def` that writes a `Mut` it captures is rejected,
since the write would have no position in its caller's history. The spec's **[Interim]** notes on
[projected writes](../../../docs/chl-spec.md#projected-writes) and
[loans](../../../docs/chl-spec.md#places-and-values) state the paths the compiler does not reach
yet.

```python
def tally(counts: Mut(Map(Sku, Int)), order: Order):
    for line in order.lines:
        counts[line.sku]! += line.qty      # writes one entry, in place

def swap(a: Mut(Int), b: Mut(Int)):
    t = a                                 # a snapshot of a's value
    a := b
    b := t

swap(&xs[i], &xs[j])                      # accepted only where i != j is provable
```

### Exclusivity within a statement

Rule 4 covers the parts of one statement as well as the arguments of one call. A statement's parts
are ordered only by the values one uses from another and by `and` and `or` ([Ordering within a
statement](../../../docs/chl-spec.md#ordering-within-a-statement)), and the compiler may run the
parts it leaves unordered in either order. Two such parts that touch a place one of them writes
would make the statement's meaning depend on that choice, so the statement is an error. A program
that means one order computes the part in a statement of its own first:

```python
r.a += bump(&r)          # error: the write reads r.a beside a call that writes r
n = bump(&r)
r.a += n                 # the statements order the call before the read
r.a += bump(&r.b)        # the call writes r.b, which the write does not touch
```

Two reads, or two appends to one feed, commute, so they do not conflict. The check compares regions
as exclusivity does: two parts that write entries at keys the compiler proves distinct do not
conflict. `unordered_accesses` checks it ([`Feed` is a CCL type](#feed-is-a-ccl-type)).

### Parameter conventions

| Convention | Hylo | Cambra | Native code |
|---|---|---|---|
| Read-only borrow | `let` | plain parameter | pointer, no copy |
| Exclusive mutable borrow | `inout`, with `&` at the call | `Mut(𝑉)` parameter, with `&` at the call | pointer, no copy |
| Initialize | `set` | `:=` introduction | — |
| Consume | `sink` | none | move |

`sink` is left out until profiling shows copies that uniqueness analysis cannot remove.

### Performance under native code generation

**Not implemented.**

Mutability elimination already turns local mutation into pure recurrences. In-place update is an
optimization on that pure program. A value is updated in place when it has one consumer. Under MVS
exactly three things create a second consumer:

1. a snapshot (`b = a`) followed by a write to either name;
2. a read of the history at a position earlier than the predecessor;
3. a value that reaches two consumers in the dataflow graph.

Where none applies, a recurrence compiles to one register and an aggregate to one buffer. Where
uniqueness is not provable, the fallback is reference counting with reuse when the count is one, as
in Perceus (Koka) and Lean 4.

### What MVS cannot express

Shared mutable graphs, back-pointers and callbacks that write shared places. In Cambra each is
either a structure of cells linked by `Ref`s, or a table whose rows hold keys.

## Cells

### Types

| Type | What it is | Copyable and storable | Lifetime |
|---|---|---|---|
| `Cell(𝑉, 𝑅)` | A cell declared at a module's top level: `x: Cell(𝑉, 𝑅) := init`. A **root cell**; each run of the module has its own. | The variable is not; `ref(x)` gives a `Ref` | Until every consumer releases it |
| `Ref(𝑉, 𝑅)` | An opaque reference to a cell | Yes | Keeps its cell alive |
| `Pin(𝑉, 𝑅)` | A transparent key to an allocated cell, for references that leave the program | Yes, and serializable | Until `unpin`, or until its time-to-live passes |

**Not implemented:** `Pin`, and reclaiming a cell's storage by part beyond the commit store's
compaction of old versions ([The runtime engines](#the-runtime-engines)).

`Mut(𝑉)` has an inferred sequencing domain. `Txn(𝑅)` is the internal domain of cell histories.

The second argument is the cell's realm ([Realms](#realms)), fixed where the cell is created. A root
cell's declaration names it; `x: Cell(𝑉) := init` places the cell in the default realm.
`Ref::new` allocates in the realm of the enclosing transaction. An annotation that omits the realm,
as in `Ref(𝑉)`, names the default realm, as `Cell(𝑉)` does. `Ref(𝑉, _)` leaves the realm to
inference, which supplies it from the flow of the value.

A root cell's consumers are the code that names it, the materialized views defined over it, and the
`Ref`s to it. A consumer **releases** a part of the cell once it can no longer read that part.
Storage is reclaimed per part, once every consumer has released it:

| Part | Released when |
|---|---|
| A past version | No consumer can still read at that version: the low watermark has passed it |
| A deleted key, and the history under it | No consumer can still read a version in which the key was present |
| A key range | No consumer can read keys in that range again, for example below a bound it has passed |
| The whole cell | Every consumer has released it: no loop or transaction that names it can still run, and no `Ref` to it is reachable |

Until a part is released by every consumer, it is a root for the collector.

A cell's content `𝑉` is a value. It may contain `Ref`s, keys and nested collections. A row inside a
cell's collection is part of the cell's value: removing it from the collection deletes it.

### Operations

**Not implemented:** `Ref::new`, `pin`, `unpin` and `resolve`. `ref(x)`, `*r`, `r->f` and `==` are
implemented for root cells ([Root cell references](#root-cell-references)). The spec states both
([References to root cells](../../../docs/chl-spec.md#references-to-root-cells), [Cells allocated at
run time](../../../docs/chl-spec.md#cells-allocated-at-run-time)).

```text
Ref::new(v: V) => Ref(V, R)            requires Transaction(R)
ref(x: Cell(V, R)) => Ref(V, R)
to_mut(r: Ref(V, R)) => Mut(V)         requires Transaction(R)   # spelled *r; r->f is (*r).f
r == s                                                           # same cell; hashable
pin(r: Ref(V, R)) => Pin(V, R)               requires Transaction(R)
pin(r: Ref(V, R), ttl: Duration) => Pin(V, R)   requires Transaction(R)
unpin(p: Pin(V, R))                          requires Transaction(R)
resolve(p: Pin(V, R)) => Option(Ref(V, R))   requires Transaction(R)
```

- **`Ref::new` requires a transaction**, so a cell's creation is part of a commit. The new
  place is named by its allocation site and the position where `Ref::new` runs, so allocation
  never conflicts.
- **A pin ends by `unpin` or by its time-to-live.** `pin(r, ttl)` suits a reference that expires,
  such as a session cookie. Once `ttl` has passed since the pin committed, the system unpins the
  cell in a commit of its own.
- **`Ref` has equality and hashing but no order.** An order would expose allocation order.
- **A root cell is read and written by name. A cell reached through a `Ref` is read and written
  through `*r` and `r->f`** ([Converting a cell to a Mut](#converting-a-cell-to-a-mut)).

### Converting a cell to a Mut

`to_mut` yields a cell's content as a `Mut`, and requires a transaction in the cell's realm. It has
two cases, which differ in whether the access goes through a `Ref`:

| Case | Spelling | Inserted by the compiler |
|---|---|---|
| A root cell named directly | `x`, as for a local `Mut` | Always |
| A cell reached through a `Ref` | `*r`, or `r->f` for a field | Never |

- **A root cell's name always means its content.** No parameter has a `Cell` type, so a root cell is
  never an argument. Only `ref(x)`, `history(x)` and `await_final(x)` take the cell itself, and
  they take it by name as special forms. Everywhere else the conversion is unambiguous.
- **`*` and `->` mark where an access goes from a `Ref` to the place it points at.** They apply to
  a `Ref`. On a cell
  they are type errors.
- **`*` binds looser than the postfix operators, as in C, and `->` is a postfix operator beside
  `.`.** `*r.f` is `*(r.f)`, the content of the cell named by the `Ref` in field `f`. `r->f` is
  `(*r).f`. A chain through `Ref`s needs no parentheses: with `s: Ref(Session)`, whose `cart`
  field holds a `Ref(Cart)`, the cart's items are `s->cart->items`, as in [Example](#example).
- **`.` never dereferences.** A `Ref` is opaque and has no fields, so `r.f` with `r: Ref(𝑉)` is a
  type error. Field projection keeps one meaning whatever type inference assigns its receiver.
- **Entry lists and entry comprehensions are bracketed collection forms.** An entry list
  `[k: v, …]` contains only key/value entries, and an entry comprehension is `[k: v for …]`.
  These forms denote collections of pairs; repeated keys are allowed, and `map` constructs a
  map from the entries. `:` is not tuple syntax. An ordinary tuple is `(k, v)`, including when
  it is an element of an ordinary list. A loop binds an entry's halves with a tuple target,
  `for k, v in m`. The key is an expression without a one-line `match`, and a `forall … requires`
  type inside brackets is parenthesized, because both forms contain their own `:`.
- **`->` is the field access through a `Ref` and the lambda's separator.** A lambda keeps
  `\x -> body`. The parse is
  unambiguous, because a lambda's binders are names and type annotations, and no type uses `->`.

`to_mut` is a projection, not an ordinary function. Rule 2 of [The rules](#the-rules) forbids a
function from returning a `Mut`; a projection yields a `Mut` place that lasts as long as the
access, as a Hylo subscript yields an `inout` projection. The result is read, written and passed to
`Mut` parameters, and is never stored, returned or used outside the transaction that produced it.
The `Ref` operations follow from it:

| Form | Meaning |
|---|---|
| `v = *r` | Copies the cell's content: a snapshot, by rule 1 of [The rules](#the-rules), which later writes to the cell do not change |
| `*r := v` | Writes the whole cell |
| `r->f`, `r->xs[k]` | `(*r).f`, `(*r).xs[k]`: parts of the cell's content |
| `r->f := v`, `r->xs[k]! += 1` | Writes a part |
| `r.f` | A type error: a `Ref` has no fields |
| `r == s` | Whether `r` and `s` point at the same cell |

`to_mut(𝑥)` is a `Mut` seeded with the cell's content at the transaction's read version. A write to
it, or to a path within it, changes that `Mut` and nothing else. The commit writes only its final
value to the cell ([Transaction boundaries](#transaction-boundaries)).

Nothing is inserted at an argument, so an argument's spelling says which place is lent.
`tally(&counts, order)` with `counts: Cell(Map(Sku, Int))` lends the root cell's content, and
`tally(&*r, order)` lends the content of the cell `r` names.

Rule 4 of [The rules](#the-rules), exclusivity, applies to `Mut`s that come from cells. A local
`Mut` and a cell's `Mut` never overlap, because no `Ref` points at a local `Mut` and no cell can
name it. Two cells' `Mut`s overlap when they can name the same cell and their paths within that cell
overlap. The compiler proves them disjoint from:

| Fact | Example |
|---|---|
| Two root cells with different names are different cells | `swap(&x, &y)` |
| Two `Ref`s, or a `Ref` and a root cell, whose site kinds share no site, name different cells. `ref(𝑥)` has `𝑥` as its site. | `swap(&x, &*ref(y))` is accepted; `swap(&x, &*ref(x))` is rejected |
| A refinement establishes that two `Ref`s differ | `swap(&*r, &*s)` inside `if r != s:` |
| Two paths within one cell are disjoint, as for local values | `swap(&r->xs[i], &r->xs[j])` where `i != j` is provable |

A borrow must also be disjoint from the callee's writes through `Ref`s passed beside it. In
`f(&*r, s)`, `f` may write through `s` while the content of `*r` is lent. The call's lent paths must
be disjoint from the callee's inferred effects through its other arguments, and the facts above
discharge that obligation as they do for two borrows.

A program whose disjointness the compiler cannot prove is rejected until it writes the check, such
as `if r != s:` around the call. The compiler never inserts it (principle 5).

### When a transaction is required

| Operation | Requires a transaction |
|---|---|
| Reading or writing a `Mut(𝑉)` variable | No |
| Holding or passing a `Cell(𝑉)`, `Ref(𝑉)` or `Pin(𝑉)` | No |
| Reading or writing a cell, through its name, a `Ref` or `to_mut` | Yes, in the realm its type names |
| Reading a view | Yes, in the view's realm; see [Views](#views) |
| Holding a value whose type is version-indexed, such as a `UserKey` | Yes; see [Types that require a transaction](#types-that-require-a-transaction) |

A local `Mut` variable may hold a value containing `Ref`s. Writing through those `Ref`s still
requires a transaction.

### Example

**Not implemented:** the example allocates cells with `Ref::new` and pins one.

```python
Cart = {items: Map(Sku, Int)}
Session = {user: UserId, cart: Ref(Cart)}

carts_by_user: Cell(Map(UserId, Ref(Cart))) := Map::empty

for req in logins:
    token = with begin():
        u = req.user
        cart = carts_by_user[u]! if u in keys(carts_by_user) else Ref::new((items=Map::empty))
        carts_by_user[u] := cart
        pin(Ref::new((user=u, cart=cart)))                # the Pin goes into a cookie
    login_resps << str(token)

for req in adds:
    with begin():
        match resolve(parse_pin(req.token)):
            case Option::some(s):
                s->cart->items[req.sku]! += req.qty
            case Option::none:
                pass                                      # unknown session: no write
```

The transaction in the `adds` loop reads a `Session` cell allocated in `logins` and writes the path
`items[req.sku]` of a `Cart` cell allocated in `logins`. Which cells those are is known only after
the transaction reads the `Pin`.

`Ref::new` returns a `Ref`, and the cart's cell lives in the implicit map of its allocation site
(see [Ref as a key into an implicit map](#ref-as-a-key-into-an-implicit-map)). It stays reachable
through `carts_by_user` and through the pinned `Session`; a transaction that stored the `Ref`
nowhere would leave the cell garbage.

### Transaction boundaries

Every transaction is an explicit `with begin():` block. No transaction is implicit: a statement
outside a block never runs as its own transaction, and a loop iteration is a transaction only where
its body opens a block.

Inside a block, a cell is read and written through `to_mut`, and a `Mut` declared outside the block
is read and written as a `Mut`. The transaction reads its own writes. Nothing outside the block sees
them before the commit: another transaction sees a cell's new content at the commit's version, and
the enclosing loop sees a write to an outer `Mut` at that loop step. A denied or aborted transaction
leaves no write. An append to a feed inside a block is therefore a contribution only on commit,
which is the gating [spec 8.4](../../../docs/chl-spec.md#84-deferred-collections) states for a reply
fed inside `with begin():`. A `OnceMap` definition inside a block is partial ([Totality and
transactions](#totality-and-transactions)).

### Transaction outcomes

**Not implemented:** deadlines, `GaveUp`, and the guarantee of progress under contention ([Retries
and deadlines](../../../docs/chl-spec.md#retries-and-deadlines)).

[Spec 8.2](../../../docs/chl-spec.md#82-transactions-with-begin) decides what a block yields. A
block in value position is the value of its last statement. A path that writes nothing, such as the
deny idiom, commits with no writes, and the code after the block runs with that path's value. An
exception that escapes the block aborts the transaction: none of its writes commits, it takes a
commit position at which it commits nothing, and the exception propagates to a `try`
([Exceptions](../../../docs/chl-spec.md#exceptions)). A block may also carry a deadline:

```python
for k, req in srv::requests:
    try:
        v = with begin(deadline=time::milliseconds(50)):
            reserve(req.body.sku, req.body.qty)
        resps[k] = http::ok(v)
    except GaveUp:
        resps[k] = http::unavailable()
```

- **A deadline sheds load.** `with begin(deadline=𝑑):` raises `std::txn::GaveUp`, a nominal
  exception, when the transaction has not committed within `𝑑`. The limit is a duration, not an
  attempt count, because the number of attempts depends on the engine's strategy.
- **A block with a deadline causes `Raise(GaveUp)` and requires `ObserveWorld`.** Whether it gives
  up depends on load and time, as a reading of the clock does.
- **A transaction that gives up takes a commit position with no writes, as an aborted transaction
  does.** Its outcome depends on load and time, so the commit order records it, and reload and
  recovery replay it. The commit position is where the sequencer decides between the last attempt
  committing and the deadline firing.
- **A program catches `GaveUp` inside the loop body.** An exception that escapes an iteration
  orders the iterations ([Exceptions](../../../docs/chl-spec.md#exceptions)).
- **Conflict retries are internal to the engine.** A program observes one result per transaction and
  never the attempts behind it.
- **The engine guarantees progress under contention.** A transaction that conflicts repeatedly
  still commits, so no program needs a retry limit to terminate. Many established techniques
  provide this guarantee, and this design does not choose one.
- **No write survives an abort.** Writes to cells and to outer `Mut`s stay gated on commit. A retry
  policy is ordinary code outside the block: it catches the exception, counts attempts in its own
  `Mut`, and passes the attempt number into the body as an argument. A policy that needs data from
  a failed attempt gets it from the exception's payload.
- **Isolation is unchanged.** An aborted transaction and a transaction that gave up write nothing,
  so no other transaction can tell them apart from a transaction that wrote nothing.
- **A failed attempt has no output.** No log or sink receives output from an attempt that did not
  commit, so whether the engine retries or takes locks stays unobservable. The engine's
  per-transaction metrics show contention. A logging channel for failed attempts is left out until
  a program needs one, because it would make the engine's strategy observable.

### Realms

**Not implemented:** inferring a realm, `requires Transaction(_)` ([Inferred
realms](../../../docs/chl-spec.md#inferred-realms)). Lowering refuses it.

A realm is a nominal type with an instance of the marker trait `std::txn::Realm`. A program that
declares none has one unnamed default realm:

```python
type Analytics = {}
instance std::txn::Realm(Analytics)

with begin(Analytics):
    ...
```

- **A realm is identified by its type.** A nominal type is identified by its declaring module's
  path, its name and its implicit arguments (`src/ccl/design/nominal-types.md`), so a realm stays
  the same realm across reloads. `requires Transaction(𝑅)` takes a type, so a transaction's realm is
  known statically, and generic code takes the realm as a type parameter:
  `def f(R, …) requires Transaction(R)`.
- **The marker trait is required.** A nominal type without a `std::txn::Realm` instance is not a
  realm, so `Transaction(User)` is an error.
- **Runs share a realm.** Two runs of a module given the same arguments hold the same nominal
  type, so they share its realm, while each run has its own cells. A module that needs a realm
  per run takes the realm as a type parameter.
- **Visibility controls access.** A module that does not export its realm type keeps the realm
  private.
- **Each realm has its own commit order**, `Txn(𝑅)`, and is strictly serializable on its own.
  No ordering holds between two realms except what a deferred materialized view establishes (see
  [Deferred materialized views](#deferred-materialized-views)).
- **A transaction runs in one realm.** It reads and writes only that realm's cells and views. A
  value crosses between realms only as plain data: a transaction's result, or an argument to a
  later transaction.
- **The capability takes the realm.** `requires Transaction(𝑅)` requires a transaction in `𝑅`. A
  bare `requires Transaction` means the default realm, on a function, a view and a type
  declaration alike. `requires Transaction(_)` infers the realm from the cells the definition
  reads. An omitted realm is the default realm and is never inferred.
- **The engine may split a realm.** It may run a realm's transactions in several smaller commit
  orders when no transaction spans two of them. No program can observe the split. The compiler
  splits each realm into one commit store per set of cells that blocks relate
  ([How many commit stores a program has](#how-many-commit-stores-a-program-has)).

## Versions and version-indexed types

**Not implemented**, except that a written type annotation whose predicate reads a root cell is
already one type per version: it requires `Transaction` and grants no access to the cell
([type-inference.md](type-inference.md), "Capabilities on every expression"). A `type` declaration
cannot read a cell yet. The spec states the rules ([8.10 Types that read
cells](../../../docs/chl-spec.md#810-types-that-read-cells)).

### A cell's content depends on the version

A cell denotes a history `Txn ⤇ 𝑉`, and a version is one of its committed values. Inside a
transaction, the cell's content is `to_mut(𝑥)`, a `Mut` seeded at the transaction's read version
([Converting a cell to a Mut](#converting-a-cell-to-a-mut)). The transaction reads its own writes,
so each write moves that `Mut` to a new position, and only its final value commits. Mutability
elimination already represents those positions as a chain of shadowing `let`s, so the content at
each position is an immutable value:

```text
let users₀ = <snapshot read of users>
let k : {Int | k ∈ users₀} = …
let users₁ = users₀ ∖ {j}
… a use of k against users₁ requires k ∈ users₁, that is, k ≠ j
```

A refinement over the content at a version or a position is therefore an ordinary refinement, and
z3 discharges its obligations. What remains to design is how a type names the version and position
it is checked against.

### Types that require a transaction

A type whose definition reads a cell is declared with `requires Transaction`. It is a
**version-indexed type**: one type per version.

```python
users: Cell(Set(Int)) := Set::empty
type UserKey requires Transaction = {Int where _ in users}
```

The version belongs to the realm of the cells the definition reads, and a definition reads cells of
one realm. The clause names that realm, `requires Transaction(App)`, or infers it,
`requires Transaction(_)`; a bare clause names the default realm ([Realms](#realms)).

`UserKey` elaborates to `UserKey@𝜏`, and inside a transaction the application also names a
position. A value's type is always applied, so every mention of `UserKey` as the type of a value
needs a version supplied by something in scope:

| Supplier | What it supplies |
|---|---|
| A `with begin():` block | Its read version, and its position at each point in the block |
| `Cell(𝑉)`, `Ref(𝑉)`, `Pin(𝑉)` | To `𝑉`: every committed version, and inside a transaction, the read version and position |
| A type declared with `requires Transaction` | To the types in its definition: the version and position it is checked at |
| A function type with `requires Transaction` | To its parameter and result types: the caller's read version and position, at each call |

A constructor that supplies no version inherits the requirement from its arguments.
`Map(UserKey, Int)` requires a transaction. `Cell(Map(UserKey, Int))` does not, because `Cell`
supplies the version.

### Functions

`requires Transaction` on a function gives the function an implicit parameter: the caller's read
version and position. A signature that mentions `UserKey` without the clause is ill-formed:

```python
def f(k: UserKey) => T:                          # error: UserKey requires Transaction,
    ...                                          #   and nothing in f's signature supplies it

def f(k: UserKey) => T requires Transaction:     # ok
    ...
```

The clause stops the requirement at the function type. `(k: UserKey) ⇒ 𝑇 requires Transaction` is
a function value that can be held anywhere. Calling it requires a transaction, and the callee
receives the caller's read version and position.

The clause has the same meaning in both places: it adds that implicit parameter to an abstraction.
On a type it sits in the declaration's head, before `=`. On a function it follows the result. A
declaration can use both, and each attaches to its own abstraction:

```python
type Handler requires Transaction = (k: UserKey) => T requires Transaction
```

A function's `requires` clause lists requirements ([6.9
Capabilities](../../../docs/chl-spec.md#69-capabilities)): `Transaction`, and `ReadCell(𝑝)` for each
path it reads. A type's clause supplies a version and grants no access, so it is exactly
`Transaction`.

### Version-indexed parameters

A version-indexed type can be passed unapplied where the expected kind is version-indexed:

```python
def eg(Fam: Type requires Transaction, v: Fam) => R requires Transaction
```

`v: Fam` is an application, so `eg` needs its own clause. `Cell` has this kind for its argument: it
takes a version-indexed type and supplies each committed version to it.

### Leaving a transaction

A value whose type is version-indexed cannot leave the transaction's `with begin():` block. To
leave, it is explicitly converted to a type that mentions no version. A `UserKey` returned from the
block is cast to `Int`, which makes it correct data and an unvalidated key. A value whose type has
no version-free supertype, such as a closure whose type mentions the version, cannot leave at all.

- **The cast is required.** A block whose result type is version-indexed is an error without one.
  The compiler asserts that no type outside a transaction is version-indexed.
- **A cell initialized from the result holds the cast's type.** The value has lost its version, so
  it is not a `UserKey`:

```python
def pick_user() => UserKey requires Transaction: ...

u: Int = with begin(): pick_user()      # the cast: a type ascription on the binding
k: Cell(UserKey) := u                   # error: an Int is not a UserKey
k: Cell(Int) := u                       # ok
```

The cast is a type ascription on the binding that receives the block's result, `u: Int = with
begin(): …`. A result with no version-free supertype is an error at the ascription.

## Views

**Not implemented**, except an in-transaction materialized view whose maintained parts are sums,
per-group aggregates, lookups joined into sums, pointwise collections and sets
([Maintaining an in-transaction view](#maintaining-an-in-transaction-view)). The spec states the
rules ([8.11 Views](../../../docs/chl-spec.md#811-views)).

A **view** is a function `() ⇒ 𝑉 requires Transaction` whose definition reads cells. Calling it
evaluates the definition at the caller's read version and position, so it sees the calling
transaction's own writes. A view needs nothing beyond an ordinary function.

- **A view reads one realm.** Its definition reads the cells and views of the realm its `requires`
  clause names. Values move between realms only as plain data or through a deferred materialized
  view ([Deferred materialized views](#deferred-materialized-views)).
- **A view is not a `Cell`.** A cell's value at a version is whatever the last write left there.
  A view's value at a version is determined by the cells it reads, and a view admits no writes.
- **The definition is available to the refinement checker.** A fact read from a view, together
  with the definition, entails a fact about the cells it reads.

`@Materialize` makes a view a **materialized view**: the system maintains its value eagerly and
incrementally as the cells it reads change. Caches and indexes are materialized views.

### Two kinds of materialized view

|                                 | In-transaction materialized view                | Deferred materialized view                                                                |
| ------------------------------- | ----------------------------------------------- | ----------------------------------------------------------------------------------------- |
| Declared                        | `@Materialize`                                  | `@Materialize(realm=𝑅, delay=𝑡)`, or `@Materialize(delay=𝑡)`                             |
| Realm                           | Its sources' realm                              | `𝑅`, or the default realm when the annotation names none; it may be its sources' realm  |
| Value read at version `𝜏`      | Its definition applied to the sources at `𝜏`   | Its definition applied to the sources at a committed version `src(𝜏)` of the source realm |
| Maintained                      | Inside each transaction that writes a source    | After the sources commit, by commits in the materialized view's realm                    |
| Cost to writers                 | Footprint and latency of the maintenance writes | None                                                                                      |
| Discharges deletion obligations | Yes                                             | No                                                                                        |
| Typical use                     | Indexes, integrity                              | Analytics, streaming                                                                      |

Both kinds reuse DBSP's incremental view maintenance (Budiu et al., VLDB 2023). A `@Materialize`
definition that DBSP's operators cannot maintain incrementally is rejected. Coverage of every
definition is not a goal.

### In-transaction materialized views

Each write to a source also writes the affected entries of the materialized view, inside the writing
transaction, so the definition holds at every version and at every position inside a transaction.
The maintenance writes are part of the writer's footprint.

#### Indexes

An index is an in-transaction materialized view. With the running example from
[Four kinds of reference](#four-kinds-of-reference):

```python
@Materialize
def carts_by_item() => Map(ItemKey, Set(CartKey)) requires Transaction:
    refs = [(i, c) for c, cart in carts for i in cart.lines]
    [i: set([r.1 for r in g]) for i, g in groupby(refs, \r -> r.0)]

with begin():
    if k not in keys(carts_by_item()):
        items.remove(k)        # carts: proved by the view's definition
```

- **An absent entry discharges the deletion obligation.** `k` absent from the index, together with
  the definition, entails that no cart's `lines` contains `k`.
- **An index has a narrow footprint.** Adding a cart with lines `[i₁, i₂]` writes
  `carts_by_item()[i₁]` and `carts_by_item()[i₂]`. The set inserts commute, so they do not conflict
  with each other. Testing `k in keys(carts_by_item())` conflicts only with writers that add or
  drop a reference to `k`. A scan would conflict with every writer to `carts`.
- **[Open]** — a declaration of an index by its source cell and field function, such as
  `@Index(carts, \c -> c.lines)`, and the declaration it decorates. Such an index maps each item
  key to the carts whose `lines` contain it, as `carts_by_item` does. The checker carries a built-in
  lemma for it, "an absent key implies no occurrence in the source field", in place of unfolding a
  comprehension into quantified formulas.

### Maintaining an in-transaction view

**Implemented** for a view whose cells are `Map` cells and whose maintainable parts are sums of
per-element pipelines, lookup sums, sums over equi-joins, distinct counts, per-group sums, counts,
maxima and minima, and a returned pointwise collection or set. The tests are in
`tests/it/compilation_pipeline/materialized_views.rs`. Other definitions are refused at compile
time ([Rejected views and writes](#rejected-views-and-writes)).

Maintenance is a rewrite of CCL into CCL. After it the program holds only cells, reads and writes,
so the transaction phase, the commit store, planning and the operators have no code for views.

- **A part of the body is kept in a hidden cell when its change under every write of each cell it
  reads is maintainable.** The cell `𝑣'𝑖` holds the view `𝑣`'s `𝑖`th kept part. Its initial value is
  the part over the initial values of the cells.
- **State a part's change reads is kept in hidden cells beside it, as views of the sources.** An
  index `𝑣'index` is the group-by of a cell's positions by the key a lookup computes from each
  entry. A members cell `𝑣'members` is the group-by of a cell's values, for a `max` or `min` of
  each group. A count `𝑣'count` is the sum of `1` per key of a group-by. Each is a kept part, so
  its initial value and its maintenance are a kept part's.
- **The rest of the body is a residual over the hidden cells.** A call `𝑣()` reads the hidden cells
  and evaluates the residual, which reads no source cell.
- **Each write of a source cell is preceded by writes of the hidden cells over it, in the same
  transaction.** A read of the view after the write in the same block sees both.

#### Change structures and derivatives

The calculus of changes, derivatives, state and cost is
[incremental.md](incremental.md#incremental-view-maintenance). The implementation maintains a
fragment of it: [The implementation](incremental.md#the-implementation) lists what it covers and
where it departs. A write `c[k] := v` is the entry change `⟨old ↦ v⟩` at `k`, and
`c.remove(k)` is `⟨old ↦ ⊥⟩`.

#### Choosing the hidden cells

The selection walks the body from the top. A part that reads only cells, and whose derivative
under an entry write and a whole write of each is maintainable, is kept in a hidden cell. Otherwise
the selection descends into its children, and the part stays in the residual. A cell read that no
kept part covers is refused, naming the subterm that blocks
derivation and the bindings that derive under that write.

For `reserved = sum([o.qty for o in values(orders) if o.qty > 0])`, the sum is kept. Under the write
`orders["a"] := (sku="a", qty=2, price=3)`, its additive change is a term that leaves with the
replaced entry and one that arrives with the written value. The splice writes it as follows, once
inlining has run. `the_rewritten_program` holds the term, with types; the listing drops them.

```
let __view_key = "a" in let __view_written = (sku: "a", qty: 2, price: 3) in
match (orders, __view_key) ▷ lookup? {
  Option::some(__view_removed) →
    let __view_d = __view_removed.qty > 0 in
    let __view_d = 0 - ({ __view_d → __view_removed.qty; true → 0 }) in
    reserved'0 := reserved'0 + __view_d; unit;
  Option::none(__match_payload) → unit };
let __view_d = __view_written.qty > 0 in
let __view_d = { __view_d → __view_written.qty; true → 0 } in
reserved'0 := reserved'0 + __view_d; unit;
orders[__view_key] := __view_written
```

The entry write reads and writes one entry of `orders`
(`a_maintaining_transaction_accesses_one_entry`). A whole write `orders := 𝑚` replaces the sum by
the sum over `𝑚`, which reads the value written and no stored collection.

#### Where the rewrite runs

The rewrite has two passes.

- **`materialize::derive` runs after the first inlining**, on the typed program. That inlining keeps
  each view's binding and its calls. The derivation replaces each kept part by its hidden cell and
  declares the hidden cells below the last top-level name the kept parts read. For each source cell
  it binds the tuple `(put, whole, remove, put_after, remove_after, cell)` under a maintenance
  binder (`Name::maintenance`). `put`, `whole` and `remove` run before an entry write, a whole write
  and a removal. `put_after` and `remove_after` run after an entry write and a removal, and are
  `unit` unless a part is maintained by re-entry ([Re-entry](incremental.md#re-entry)). Each
  function applies the kept parts' changes under its write, then the changes of the indexes of the
  cell. A whole write recomputes each stored part from the written map and the current
  values of the other sources. Every term is built through `src/ccl/typed.rs`, which stamps
  the types the phase checks derive. A
  second inlining then inlines each view's residual at its call sites. For a parameterless root
  with views, `cambra check` stops after derivation and before the second inlining.
- **`materialize::splice` runs after inlining** (`inline_compute_lambdas`) and before
  `transact_phase`. It precedes each write of a source cell with calls of the maintenance functions
  in scope, follows it with the calls that run after the write, and then drops their bindings. A
  write through a helper function, of a captured cell or a borrowed parameter, is a write of the
  cell only once inlining has run. The maintenance writes then enter the transaction's commit and
  footprint like any write in the block.

Inlining runs between the two. The pipeline passes each inlining a `materialize::ViewInlining`. The
first one's names the views' bindings, which it keeps. In the second, a hidden cell counts as
written wherever a cell it is maintained from is written (`inline::is_mut_written`,
`ViewInlining::maintained_from`). Alias inlining therefore moves no read of a view across a write
the splice will maintain.

#### Rejected views and writes

Each refusal names the construct, at its span, and says that materialization does not support it
yet. Lowering refuses:

- an argument other than `realm=` and `delay=`, and a deferred declaration without `delay=`;
- a view with a parameter or a type parameter, without a result type, with a `causes` clause, or
  without `requires Transaction`; one that is not at a module's top level, or is an associated
  function;
- a read of a source cell that no kept part covers, naming the part whose derivative fell back:
  a `max` or `min` of a whole cell, a product of two cells without a key equality, a part whose
  change evaluates an aggregate over a whole cell at each write, a call such as `len(𝑐)`, or a
  collection the view returns other than a pointwise collection, a collection of groups whose
  aggregates are `Int`s, or a set;
- a part whose change needs [re-entry](incremental.md#re-entry) where an index cannot
  account for every position that reads the written cell;
- a source that is not a `Map` cell.

The splice refuses a write of part of an entry, `𝑐[𝑘]!.𝑓 := 𝑤`, a write inside a function the
program keeps, and a write that stands above the hidden cells' declarations.

#### Reloading a view

A hidden cell is a cell, and a reload carries it as one
([State takeover](program-evolution.md#state-takeover)). Its identity (`VarPath`) is the view's
binding and the cell's spelling, with the content hash of its seed. The seed is the definition over
the sources' initial values, so a changed definition, or a changed initial value of a source, makes
a different variable.

- **A reload that leaves the view's definition unchanged carries its hidden cells' values.**
- **A version may drop a view.** Its hidden cells are not reported as dropped state, because the
  source cells hold what determines them.
- **A version that adds a view, or changes one, over a source cell holding state is refused**
  (`StateConflict::ViewOverHeldState`). The new hidden cells would start from the definition over
  the source's initial value rather than over the value the source holds. Seeding them from the
  source's value at the swap would lift the refusal.

The tests are `a_view_carries_unchanged_and_may_be_dropped` and
`a_view_added_or_changed_over_held_state_is_refused`.

### Deferred materialized views

`@Materialize(realm=𝑅, delay=𝑡)` declares a deferred materialized view in realm `𝑅`. The
declaration names both realms:

- **The `requires` clause names the source realm.** The definition is an ordinary view and is
  checked as one: `requires Transaction(App)` means a transaction in `App`, the realm of the cells
  it reads.
- **The annotation names the materialized view's realm.** Callers in `𝑅` read the materialized view
  as `() ⇒ 𝑉@src(𝜏) requires Transaction(𝑅)`; the annotation derives this type, and the `requires`
  clause keeps its meaning. Without `realm=`, the materialized view is in the default realm.
- **The two realms may be one.** A deferred materialized view in its sources' realm is still
  maintained after the writing transactions commit, not inside them. A program that never names a
  realm can use one this way, at the cost of rule 5.

Each maintenance step is a commit in the materialized view's realm that installs the definition
applied to the sources at a later committed version of the source realm. `delay=𝑡` is a
scheduling target, not a bound on staleness: the engine schedules maintenance so that each
maintenance commit installs a source version committed `𝑡` before it, and maintenance that runs
long installs an older one. Commit order comes from each realm's sequencer, not from a clock, and
clock readings carry no ordering guarantee ([`docs/durability.md`](../../../docs/durability.md)).

```python
type Analytics = {}
instance std::txn::Realm(Analytics)

@Materialize(realm=Analytics, delay=time::minutes(5))
def revenue_by_sku() => Map(Sku, Int) requires Transaction:
    return map([sku: sum(o.qty * o.price for o in values(orders) if o.sku == sku) for sku in skus])

for req in dashboard_reqs:
    report = with begin(Analytics):
        revenue_by_sku()
    dashboard_resps << render(report)
```

The rules:

1. **A read has a version in the materialized view's realm.** At each version `𝜏` of that realm,
   the materialized view holds its definition applied to the sources at version `src(𝜏)` of the
   source realm. `src` is monotone in `𝜏`, and the engine schedules maintenance so that `src(𝜏)`
   committed `delay` before `𝜏`. A read at `𝜏` has type `𝑉@src(𝜏)`.
2. **`source_version` exposes the source version.** `source_version(revenue_by_sku)` returns
   `src(𝜏)` at the reading transaction's read version, a position in the source realm's commit
   order. Two deferred materialized views in one realm can have different source versions at one
   `𝜏`, for example when their delays differ; a transaction that reads both sees each consistent
   with its own sources and compares their source versions. Other data is aligned with a result by
   an as-of join against its source version, in dataflow rather than in the reading transaction
   ([history and await_final](#history-and-await_final)).
3. **A deferred materialized view is computed from one committed prefix.** Its definition is a
   view, so it reads one realm, and it reads all of its sources at one source version, never at a
   separate lag for each source. A deferred materialized view defined over another reads it in the
   upstream's realm, as it reads any source.
4. **A deferred materialized view moves values between realms.** No view reads two realms. To join
   data in `R1` with data in `R2`, a program declares a deferred materialized view in `R2` whose
   sources are in `R1`, and joins it with `R2`'s other data in a view or a transaction in `R2`.
5. **Only a separate realm keeps a deferred materialized view apart from its sources.** A
   transaction in a separate realm reads no cell of the source realm, so it never sees a
   source-realm write beside a materialized view that predates it, a combination no serial order
   produces. A transaction in the sources' realm can read both, and then sees the sources at `𝜏`
   and the materialized view at `src(𝜏)`. The program's own constraints decide whether that is
   correct, as for a search index that lags its documents. A separate realm is the practice
   wherever they do not.
6. **Dataflow through a deferred materialized view may be cyclic.** A value derived from a deferred
   materialized view reaches a write to its sources only as plain data: a transaction's result,
   passed to a later transaction in the source realm, which is strictly serializable in its own
   realm like any transaction that receives input. The cycle is a feedback loop with a lag, as in
   a fraud score that gates new orders. Whether the loop settles is a property of the program.
7. **Keys from a deferred materialized view are data.** `ItemKey` is indexed by versions of `App`,
   and a key read from the materialized view is valid at `src(𝜏)`, not at the reader's read version.
   A key leaves the materialized view only through an explicit cast to its base type, and a
   transaction in the source realm validates it with a guard. A deferred materialized view never
   discharges a deletion obligation.

**[Interim]** — The compiler accepts one source map declared above the view, with no
reference in its type. It checks that the source belongs to the declared transaction realm.
After inlining, the definition may read only its mirror. A helper that captures another cell
is refused. The target defaults to the default realm even for a named source realm. Sharing
a realm is possible when the source and target remain in separate logical stores. The usual
history cycle check refuses a writer whose own store supplies its input.

The initializer is bound once. The source and its target mirror start from it, and a second
target cell holds position zero in the source realm. A map's edit history projects the source
store's existing changelog at each writing position. A row gives one optional value per
changed key. Replacing a whole map visits all old and new entries. A change to some entries
visits only those entries. An ordered loop applies the row to the mirror and
writes the position in a single target transaction. The ordinary maintenance rule applies at
each mirror write. A call of `source_version` reads the position cell at the same snapshot as
the view. A write that aborts leaves no edits to install.

A positive constant delay requests monotonic commit timestamps on the source log. Each
timestamp retires with its commit. The history reader and its timer input both inspect the
published tile. They cut its decided prefix just before the first pending write. A gap needs
no timer. Even a closed source has a pending suffix until its last deadline passes. The
dispatcher polls the timer at a drained boundary, as for a live input, and routes only the
newly eligible region. No worker waits for a deadline. The history slot retains each row
until the target transaction accepts it, so an unsafe reload that would discard an unread
write encounters the ordinary history refusal.

## Deferred collections

**Not implemented:** `OnceMap` ([`OnceMap`](../../../docs/chl-spec.md#oncemap)). `Feed` is
implemented ([`Feed` is a CCL type](#feed-is-a-ccl-type)).

`Feed(𝑇)` and `OnceMap(𝐾, 𝑉)` are **deferred collections**: immutable places whose value is defined
piecewise, by contributions that combine without order. A deferred collection has no history. Its
name denotes its final value, and no read observes it partly defined. Their semantics is
**deferred value semantics**, the counterpart of [Mutable Value Semantics](#mutable-value-semantics)
for places whose contributions combine without order.

| Type | Contribution | Denotes | Obligation on the contributions |
|---|---|---|---|
| `Feed(𝑇)` | `f << v` appends `v` | The union of its contributions, each keyed by the positions of the loops around its `<<` ([spec 3.7](../../../docs/chl-spec.md#37-feed-operator-)) | None |
| `OnceMap(𝐾, 𝑉)` | `m[k] = v` defines `k` | A total map `𝐾 ⤇ 𝑉` | Each key of `𝐾` defined exactly once |

```python
out: Feed(Int)
for x in [1, 2, 3]:
    out << x * 10
total = sum(out)                          # 60
```

`f <<= xs` defines a feed outright as the value `xs`
([spec 4.4](../../../docs/chl-spec.md#44-define-statement-)).

### Contributions

- **A `OnceMap` entry is a definition.** `m[k] = v` is written with `=`, because nothing is
  overwritten. A `OnceMap` has no `:=`.
- **Each key is defined at most once.** This is a refinement obligation. A key that is distinct by
  construction discharges it, such as the key of the enclosing loop's position, or the key of a
  source that declares its keys distinct. A definition whose obligation is not proved is a type
  error, not a runtime failure ([Principles](#principles), 5).
- **Every key is defined.** A `OnceMap(𝐾, 𝑉)` is total over `𝐾`, so a lookup `m[k]` has type `𝑉`,
  not `Option(𝑉)`. The compiler proves totality from the declaring scope's own code: a loop over a
  source of the keys of `𝐾` that defines `m[k]` on every path through its body. A function that the
  program may call any number of times, or never, does not establish totality.
- **Neither type has a contribution that removes or replaces.** A program that needs one uses a
  `Mut` or a cell holding a `Map` or a `List`. An entry defined once by a transaction, such as an
  idempotent charge, is a cell holding a `Map`, written under an `if id not in keys(receipts):`
  guard.

### Totality and transactions

A contribution inside a `with begin():` block happens only if its transaction commits
([Transaction outcomes](#transaction-outcomes)). A `OnceMap` definition inside a block is therefore
partial, and it does not count toward totality. The program defines the entry outside the block,
from the block's value:

```python
for k, req in srv::requests:
    v = with begin():
        reserve(req.body.sku, req.body.qty)
    resps[k] = to_response(v)             # defined on every path through the block
```

Every path through a block in value position commits, a deny path included, so the definition
after the block runs on every path. A block that may raise needs a `try` around it, as in
[Transaction outcomes](#transaction-outcomes), for the definition to be total.

A feed has no totality obligation. An append inside a block is a contribution only if its
transaction commits ([Transaction boundaries](#transaction-boundaries)).

### Which contributions participate

The program text determines the contributions that define a deferred collection:

- the `<<` and `=` contributions in its declaring scope;
- the contributions in a function to which the declaring scope lends the collection, `hungry(&f)`,
  for the duration of that call;
- the contributions in a module to which the declaring scope lends the collection at a `run`
  statement, `run m(&f)`, for the duration of that run;
- the contributions in a `def` in the declaring module that captures the collection.

The third case departs from rule 2 of [The rules](#the-rules). That rule forbids a `def` from
writing a captured `Mut`, because the write would have no position in its caller's history. A
contribution to a deferred collection needs no position, and its site is still in the declaring
module. The contributions of different calls to such a `def` are keyed by call site, as a feed with
contributions from several sites is a `Copair` tagged by its sites (`src/ccl/design/sites.md`,
"Channel tags").

Nothing else contributes to a deferred collection. Every use of it as a value copies its final value
([Values, Places, and Variables](#values-places-and-variables)), so a function that returns one
returns that value, and no caller contributes to a collection a callee returned. A deferred
collection has no move. A move would make the participating contributions depend on where the move
falls among them, and the contributions have no positions to order them by.

Two borrowers of one deferred collection are not ordered. `hungry(&f)` called twice runs both
calls concurrently, because their contributions commute in a feed and do not overlap in a
`OnceMap`. Two borrowers of one `Mut` are sequenced. The `&` marker is the same for both; the
merge law decides the ordering.

### Reads

- **A pointwise read waits for its point.** `m[k]` completes once `k` is defined, before the rest
  of the map is. This is the read of an I-structure (Arvind, Nikhil & Pingali, TOPLAS 1989).
- **A read of the whole collection waits until it is complete.** `sum(f)`, `sum(values(m))` and a
  scan complete once every contribution has been made. A deferred collection whose contributors
  never finish has no complete value, and such a read never completes. The compiler does not reject
  it: termination checking is future work ([Termination checking](#termination-checking)).
- **A read does not depend on its position.** `g = f` gives `f`'s final value even where the
  assignment stands above some of `f`'s contributions. A read of the whole collection inside a loop
  that contributes to it would make the collection depend on itself, and it is rejected.
- **Elements are delivered before completion.** An element of the final value is delivered to
  consumers once it is contributed. Which consumers produce output before completion is a property
  of the operational semantics (`docs/operational-semantics/`), and types do not record it.

A deferred collection is not a queue. It has no operation that consumes an element, peeks at one,
or counts the elements not yet processed. A queue that one loop fills and another drains is a cell
holding a list.

Both merge laws are instances of LVars (Kuper & Newton, FHPC 2013): contributions are joins in a
lattice, and a pointwise read is a threshold read. Other lattices are future work ([Other merge
laws](#other-merge-laws)).

## Crossing between dataflow and transactions

**Dataflow** is the computation outside every transaction: comprehensions, loops and reads of
deferred collections over immutable data, ordered only by data dependence. A value whose parts are
never overwritten, such as a source, a comprehension result, a deferred collection or a history's
final value, is immutable data, and time does not appear in its type. A source's elements arrive
over time, and the run records each arrival in its observation log
([`docs/durability.md`](../../../docs/durability.md#the-observation-log)), but no element is
replaced. A `Mut` or a cell has a history of overwrites, and a read of it names a position. Each
crossing between dataflow and a transaction has one form:

| From | To | Form |
|---|---|---|
| A value | A transaction | Read as plain data. A read of the whole value waits until the value is complete. |
| A source or a deferred collection, arriving over time | A transaction, as of the transaction's read version | A loop writes each element into a cell in a transaction; transactions read the cell |
| A transaction | A deferred collection | An append inside the block, delivered on commit, or a definition outside the block from the block's value |
| A `Mut` | Dataflow | The trailing read after its loop |
| A cell | Dataflow | `await_final`, or a transaction's result |
| A cell's committed versions | Dataflow | `history(𝑥)`, a collection keyed by commit position |
| A cell's committed versions | Later transactions, in any realm | A deferred materialized view ([Deferred materialized views](#deferred-materialized-views)) |

A transaction that reads a source or a deferred collection directly reads the whole collection and
waits for it to be complete. The second row is the form that reads arriving elements as of a
version:

```python
arrivals: Cell(List(Req)) := []
for r in reqs:
    with begin():
        arrivals := arrivals ++ [r]
```

The loop also keeps realms independent. A collection carries no commit order. Each realm that reads
it orders its elements by the commits of its own loop.

### history and await_final

A root cell of realm `𝑅` has history
`Σ (σ : LosslessSubtypesOf(Txn(𝑅))). σ ⤇ 𝑉`. The witness gives the subset of positions that
write this cell. Different cells can have different subsets of the same clock. The seed has
no commit position. A cell with no writer has an empty history.

All histories of one realm use the same order. A transaction that writes several
cells contributes the same position to each one. Two different transactions occupy
different positions even if they have no cells in common. A read, a denial or an abort
can settle a gap in every history. An unsuccessful validation is an attempt, so it takes
no position. Advancing a prefix never waits for a writer whose input is still open.

**Current limits.** An await consumes each possible
target for the later-use check. At runtime only the selected cell determines completion.
The clock `Txn(𝑅)` is a closed type. If a parameter's realm is still unknown at a call
to `history`, declare its `Ref` type on the parameter.

`history(𝑥)` on a cell `𝑥: Cell(𝑉, 𝑅)`, named directly or through a `Ref`, is a collection keyed by
commit position, with one element per commit that writes `𝑥`. The element at a commit's position in
`Txn(𝑅)` is the content `𝑥` holds after that commit. It is the cell's history ([The model: histories
and causal recursion](#the-model-histories-and-causal-recursion)) as a value, and the cell's change
log, which a deferred materialized view consumes, deriving each change from two consecutive
elements. It is a value, so it is read outside any transaction, and its elements are delivered as
the commits happen. `await_final(𝑥)` returns its last element if there is one and the initializer
otherwise. Both accept a `Ref`. A loop that reads either is a consumer of the cell and keeps it
alive ([Types](#types)).

Only a cell has `history`. A deferred collection's contributions have no order, and a history of one
would make the engine order contributors that otherwise run in parallel.

`history(𝑥)` is complete only when no transaction can write `𝑥` again, at the end of the run, so a
transaction that reads it as plain data waits for the run to end, and a join against it runs in
dataflow. Aligning a deferred materialized view's result with `history(𝑥)` is such a join: the
elements keyed at or before the result's `source_version`.

The join is a dataflow operation over a collection keyed by `Txn(𝑅)` and a position `𝑝` in `Txn(𝑅)`.
It yields the elements keyed at or before `𝑝`, and it completes once delivery of the feed has passed
`𝑝`, before the run ends. To detect that, the engine delivers `history(𝑥)` in commit order or
carries the latest delivered position with it. The operational semantics needs a completion rule for
this prefix of a collection whose elements arrive over time.

A deferred materialized view whose sources the program writes only by appending receives only
insertions. If its definition is monotone, DBSP maintains it without retractions. The compiler
infers append-only writes from the whole program. The inference changes only how maintenance runs,
so a reload that adds another kind of write changes performance and not meaning (principle 4).

### Sinks

**Not implemented:** `OnceMap`. A route's responses are defined today by one total function of its
requests, passed to `srv::respond` ([7.3 Sources](../../../docs/chl-spec.md#73-sources)).

A sink consumes a collection that the program defines, and it takes that collection as an argument.
A source and a sink that are paired, such as an HTTP route, are one run of a module. The module
exports the source as a member, the key type of the source as a type, and a function that takes
the sink's collection:

```python
run std::http::serve(port="8080", method="POST", path="/order") as srv
resps: OnceMap(srv::Reqs, http::Response)
for k, req in srv::requests:
    v = with begin():
        reserve(req.body.sku, req.body.qty)
    resps[k] = to_response(v)
srv::respond(resps)
```

- **Every request gets a response.** `srv::respond` takes a `FullMap(srv::Reqs, http::Response)`, so
  the call is where `resps` must be total, and `respond` sends each entry once it is defined. The
  proof of totality is in the caller's code, and `http::serve` needs none. A response escapes only
  once the observations it depends on are durable
  ([`docs/durability.md`](../../../docs/durability.md#escape)).
- **The module provides the key type.** `srv::Reqs` is the domain of `srv::requests`, so the program
  declares `resps` over it with no refinement of its own.
- **`respond` declares its dependencies.** Consuming `resps` never feeds `srv::requests`. That fact
  makes the definition of `resps` from `srv::requests` well-founded, and the program's own code
  needs no causality check across calls.
- **The module's feeds stay inside it.** `http::serve` may connect `respond`'s argument to its sink
  through a feed of its own. Whole-program compilation joins each module's feeds into one dataflow.
- **A sink never hands its caller a collection to fill.** A callee that returns a deferred
  collection returns its final value ([Which contributions
  participate](#which-contributions-participate)), so no information flows back through a return.

## Modules and deferred collections

A module exports values as members and takes input through functions:

- **A module exports values, never places.** A place variable is never public ([Values, Places,
  and Variables](#values-places-and-variables)). A module that defines a deferred collection
  exports its final value, `pub output = out`, or exports the value directly when no out-of-order
  definition is needed. Another module reads it through a qualified reference, `bob::output`. No
  module contributes to another module's deferred collection or writes its cells, except by
  calling its functions or through a place that module lends it with `&`.
- **A module takes input through a function.** A function such as `receive` loops over its argument
  and writes its own module's cells. Its `requires` and `causes` clauses name those writes.
- **Wiring is a call below the runs.** A `run` statement's arguments name only runs above it, so
  two runs cannot each be passed the other's output ([spec 9.3](../../../docs/chl-spec.md#93-runs)).
  A call below both runs passes each its peer's output, with no cycle between runs and no `rec`
  ([spec 9.11](../../../docs/chl-spec.md#911-the-module-graph)).

```python
# agent.cambra
prompts: _                            # the run's own source

pub output = [stuff(m) for m in prompts]

pub def receive(input):
    for i in input:
        do_recv(i)                    # writes the run's cells

# root.cambra
run agent as alice
run agent as bob
alice::receive(bob::output)
bob::receive(alice::output)
```

- **The cycle between the two runs goes through their cells.** `do_recv` writes a run's cells in
  transactions, and `stuff` reads them in later transactions, so no value depends on itself. If
  `receive` contributed to `output` directly, `alice::output` would depend on `bob::output` and the
  reverse. That cycle of values is well-founded only where each element depends on earlier
  elements, which needs a causality check across calls.
- **A call that starts a loop returns at once.** Its loop runs for as long as its input does, as the
  loop in spec 3.7's `fanout` does.
- **`receive` may be called any number of times.** Each call is a loop over its own input. A call
  that never happens leaves `alice` with no input from that peer.
- **Modules are not records.** A run bundles cells and logic under one name. Its outputs are
  members, and its inputs are functions.
- **A wiring call is a statement.** `receive` causes effects, so a call to it is not a bare value
  expression, and [spec 9.17](../../../docs/chl-spec.md#917-no-trailing-expressions) admits it at
  a module's top level.

## Four kinds of reference

A borrow is not a value, and it ends with its call ([Values, Places, and
Variables](#values-places-and-variables)). The other three are reference values, which can be stored
in data and outlive the code that made them.

### Comparison

| | Borrow, `&x` | `Ref(𝑉)` | Validated key | Unvalidated key |
|---|---|---|---|---|
| Representation | None: not a value | Opaque | Transparent, with a proof in the type | Transparent |
| Holders | One callee, for one call | Internal, and every one is typed | Internal, in cells the compiler knows | External, unknowable |
| Deletion | None: the place outlives the borrow | The collector, by reference counting | The program, proved safe | The program, unchecked |
| Version-indexed | No | No | Yes | No |
| Dereference | Always succeeds | Always succeeds | Always succeeds | A guard or `resolve`, which can fail |
| Classic analogue | Hylo's `inout`; Rust's `&mut` without lifetimes | Managed reference | Foreign key with `ON DELETE RESTRICT`, checked at compile time | Manual memory management |

A database checks foreign keys at run time. The validated key is the new form: at each deletion,
the compiler proves that no dependent holds the key, or the program writes the check.

The running example in this section:

```python
items: Cell(Map(Int, Item)) := Map::empty
type ItemKey requires Transaction = {Int where _ in keys(items)}

type Cart requires Transaction = {lines: List(ItemKey)}
carts: Cell(Map(Int, Cart)) := Map::empty
type CartKey requires Transaction = {Int where _ in keys(carts)}
```

`carts` is a dependent of `items` through the key set `keys(items)`.

### Validated keys

**Not implemented.** The spec states the rules ([Validated
keys](../../../docs/chl-spec.md#validated-keys)).

An entry removal `items.remove(k)` is implemented, and the compiler checks no obligation at it: a
dependent may still hold `k` after the removal commits.

1. **In a cell's content type, a refinement is an invariant.** `Cell` supplies every committed
   version, so every `ItemKey` in `carts` is in `items` in every committed version. A key read from
   `carts` is valid at the position of the transaction's last write to `carts`, or at the read
   version before the transaction writes it. Rule 3 carries it to later positions.
2. **Elsewhere, a refinement holds at the transaction's read version and current position.** A guard
   `if k in keys(items):` refines `k` to `ItemKey`, as any guard refines.
3. **A write to a key set re-checks later uses.** An insert preserves every key. A remove of `𝑗`
   requires `𝑘 ≠ 𝑗` at each later use of a key `𝑘`. z3 decides each obligation from the chain of
   positions.
4. **A key leaves the transaction only through an explicit cast to its base type**, as in
   [Leaving a transaction](#leaving-a-transaction).
5. **A refinement may mention only cells of its own module.** Every dependent of a key set is then
   visible to the module that owns it. Adding a module never makes another module's deletions
   fail. A key that crosses a module boundary is an unvalidated key. A module parameter is never a
   cell: a run passes a cell to another module as a `Ref`. A refinement therefore never mentions a
   cell its module received, and the rule covers child modules.

Removing `𝑗` from a key set narrows `ItemKey`, and every dependent must hold no `𝑗` at the commit
point. [Invariants over cell contents](#invariants-over-cell-contents) states that obligation, the
writes that create one, and the four ways to discharge it. Overwriting the value under an existing
key changes no key set and creates no obligation.

### Concurrency

**Not implemented.** It lands with validated keys.

A transaction that holds a validated key read the entry that justified it: either the key's
membership in the key set, or a dependent entry containing the key. That read is in its footprint.
A concurrent deletion must write one of those entries, because restrict requires removing every
reference first, so the two transactions conflict. Validated keys add no conflict checks beyond
the reads that justified them.

### Ref as a key into an implicit map

**Not implemented:** `Ref::new`'s abstract address types. Root cells are the sites the compiler
builds today, each with a `Unit` address ([Root cell references](#root-cell-references)).

Each allocation site `𝜌` has an implicit cell keyed by an abstract type `Addr_𝜌`, which has no
constructor and no order:

```text
heap_ρ : Cell(Map(Addr_ρ, V))
Ref(V) = Σ (ρ : Sites(V)). {a : Addr_ρ | a ∈ dom(heap_ρ)}
Ref::new(v) = insert v at a fresh Addr_ρ
*r          = heap_ρ[r]            r->f := v  is  heap_ρ[r].f := v
```

The site-indexed sum is represented by a finite variant type. Each tag names one allocation site,
and its payload is the address in that site's map. A root cell has a singleton address type `Unit`;
`Ref::new` uses an abstract address type that distinguishes allocations at the same site. The
address variant is an inferred covariant argument of the compiler's `Ref` type. Joining references
unions their possible sites without merging their address types across sites. Nominal constructor
types that contain a reference abstract over the omitted address argument ([Anonymous
parameters](nominal-types.md#anonymous-parameters)). Site sets therefore join along value flow, not
across all constructions of a nominal type.

A `Ref`'s deletion policy differs from a validated key's in which holders it counts. A validated
key counts references in committed dependent cells, and the program deletes once the obligation is
discharged (restrict). A `Ref` counts every holder, in cells, in locals and in values held outside
any transaction, and the collector deletes (collect). A `Ref` can be held outside a transaction
and a later transaction must still reach its cell, so every holder counts; counting every holder is
decidable only if the holders are exactly the `Ref`-typed values, which requires that `Addr_𝜌`
cannot be built from data. The collector is what collect adds over restrict: it finds holders
outside cells.

Consequences:

- **One footprint system.** The per-site, per-path requirements and effects in [Footprints are
  requirements and effects](#footprints-are-requirements-and-effects) are per-key requirements and
  effects on `heap_𝜌`.
- **A collected map cannot be enumerable.** Iterating `heap_𝜌` would hand out keys from the map
  itself, so every entry would stay reachable. A program-declared map with the collect policy is
  possible only if its keys are minted by `Ref::new` and it has no `keys` or iteration.
- **A `Ref` leaves a transaction only if the transaction commits.** An aborted transaction
  delivers no result. A later transaction sees the allocation by real-time order.

### Unvalidated keys

**Not implemented.**

An unvalidated key is an `Int` or other plain data naming a row, or a `Pin(𝑉)` naming an allocated
cell. A guard validates it at the transaction's current position: `if k in keys(items):` for a row,
`resolve(p)` for a pin. `resolve` returns an `Option` because the key may name nothing.

The holders of an unvalidated key are outside the program, so the collector cannot see them. A
program that hands a reference to an allocated cell to the outside world roots the cell itself:
`pin` adds the cell to a root set of `heap_𝜌`, and `unpin` removes it. A key to a row in a
program-declared map needs no pin, because only the program removes rows.

### References to substructure

A `Ref` points at a whole cell. An element of a cell's collection is a place, a projection of the
cell, but no `Ref` points at it. Each need for a reference to substructure is met by an
existing form:

| Need | Form | What it gives |
|---|---|---|
| Access for the duration of one call | Lend the path to a `Mut` parameter: `f(&xs[i])` | A borrow that ends with the call (see [The rules](#the-rules)). For a cell reached through a `Ref`, the path crosses with `->`, `f(&r->xs[i])`, inside a transaction. |
| A durable reference whose target the program deletes | `Cell(Map(𝐾, 𝑇))` and a validated key `{𝐾 where _ in keys(xs)}` | A transparent key, valid within one transaction, under restrict |
| A durable, opaque reference that the collector manages | Allocate each element as its own cell: `Cell(List(Ref(𝑇)))` | A `Ref(𝑇)` that keeps its element alive, at the cost of an edge in the type graph of cells |

An opaque reference that pairs a container's `Ref` with a path does not exist. Two facts rule it
out:

- **A position does not follow its element.** After an insert at the front, `xs[3]` names a
  different element; after `xs[0] := xs[1]`, no element is the one the reference meant. A key into a
  `Map` is a stable position, which is the validated-key row above.
- **The entry can be deleted while the reference is held.** Holding the pair keeps the container
  alive, not the entry. Restricting the entry's deletion makes the reference valid only within the
  transaction that checked it, a validated key; having the collector keep the entry alive manages
  it apart from its container, a separately allocated cell.

A program that wants the pair writes the record `{map: Ref(Map(𝐾, 𝑇)), key: 𝐾}` and validates
the key with a guard in each transaction.

## Invariants over cell contents

**Not implemented.** The spec states the rules ([Invariants over cell
contents](../../../docs/chl-spec.md#invariants-over-cell-contents)).

A refinement in a cell's content type is an invariant over every committed version, because `Cell`
supplies every committed version to its content type. Any write to a cell that the refinement
reads can break it. Removing a key from a key set, which breaks every dependent that still holds
the key, is one case of the rule below.

### The obligation

- **Read set.** The read set of a version-indexed type is the cells its definition reads.
  `ItemKey` reads `items`.
- **Dependents.** The dependents of a cell `𝑑` are the cells whose content types mention a
  version-indexed type whose read set contains `𝑑`. `carts` is a dependent of `items`.
- **The rule.** A transaction that writes `𝑑` commits a version `𝜏′`. Each dependent's content at
  `𝜏′` must inhabit its content type instantiated at `𝜏′`.

A write to a dependent has no additional obligation: the value written is typed at the transaction's
current position, as any value is. A dependent that may violate its type at `𝜏′` is a type error
that names the dependent and the write: after `items.remove(k)`, "`carts` may contain `k` in
`lines`".

### Which writes create an obligation

Whether a write to `𝑑` can break a dependent depends on how a version-indexed type `𝑇` occurs in the
dependent's content type, and on whether the write narrows or widens `𝑇`:

| Occurrence                                                | Example                                                            | Writes that create an obligation                                   |
| --------------------------------------------------------- | ------------------------------------------------------------------ | ------------------------------------------------------------------ |
| Covariant: the dependent holds values of `𝑇`              | `List(ItemKey)`, the keys of a `Map(K, V)`                         | A write that narrows `𝑇`, such as a remove from the key set |
| Contravariant: the dependent accepts values of `𝑇`        | A stored function of type `(k: UserKey) ⇒ 𝑇 requires Transaction` | A write that widens `𝑇`, such as an insert                  |
| Invariant: the dependent's type is exactly `𝑇`            | `FullMap(UserKey, 𝑇)`, whose domain is every `UserKey`            | Every write that changes `𝑇`                                |

Whether a write narrows or widens `𝑇` is a comparison of two instances, `𝑇@𝜏′ ⊆ 𝑇@𝜏` or `𝑇@𝜏 ⊆
𝑇@𝜏′`. Membership in a key set is monotone in the set, so an insert widens and a remove narrows with
no solver query. Other predicates go to z3 ([Classifying writes](#classifying-writes)). A write
the compiler cannot classify creates an obligation for every occurrence. A write that changes no
instance, such as overwriting the value under an existing key, creates none.

### Examples

**A total map over a key set.** Every user has preferences:

```python
users: Cell(Set(Int)) := Set::empty
type UserKey requires Transaction = {Int where _ in users}
prefs: Cell(FullMap(UserKey, Prefs)) := …

with begin():
    users.add(u)                # widens UserKey: prefs needs a row for u
    prefs[u] := default_prefs   # supplies it

with begin():
    users.remove(u)             # narrows UserKey: prefs must drop u's row
    prefs.remove(u)             # drops it
```

Adding a user obligates `prefs` to gain a row, and removing one obligates `prefs` to lose it. In
both transactions the content between the two writes violates the invariant whichever write comes
first, and both typecheck because obligations are checked at the commit point.

**A bound held in a cell.** Every expense fits the current budget:

```python
budget: Cell(Int) := 1000
type Spend requires Transaction = {Int where _ <= budget}
expenses: Cell(List(Spend)) := []
```

Raising `budget` widens `Spend` and creates no obligation for `expenses`, a covariant occurrence.
Lowering it to `𝑏` obligates every expense to be at most `𝑏`. A guard over an in-transaction
materialized view of the largest expense discharges it.

### Discharge

An obligation is discharged by the commit point of the transaction that creates it, in one of four
ways. Each is written by the program or proved, and an obligation none discharges is a type error.

- **A compensating write.** The new `prefs` row above, or a cascade. A filtering comprehension
  gives each element the type `{ItemKey | _ != k}`, so the new value of `carts` typechecks at the
  new instance with no quantified reasoning:
  ```python
  with begin():
      carts := map([c: Cart::new(lines=[i for i in cart.lines if i != k]) for c, cart in carts])
      items.remove(k)
  ```
- **A guard.** A key-position dependent needs one lookup: `if k not in keys(carts):`. A
  value-position dependent needs a scan:
  `if sum(1 for cart in values(carts) if k in cart.lines) == 0:`. A scan's footprint is the whole
  dependent, so it conflicts with every concurrent writer to `carts`.
- **The transaction's own writes alone.** For example, the transaction has just removed the only
  entry that could hold `k`.
- **A lookup in an index.** An in-transaction materialized view whose definition entails that an
  absent key means no occurrence ([Indexes](#indexes)).

A materialized view is not a dependent. An in-transaction materialized view's value at `𝜏′` is its
definition applied to the sources at `𝜏′`, which typechecks by construction. A deferred materialized
view holds its definition at `src(𝜏′)`, which also typechecks by construction
([Deferred materialized views](#deferred-materialized-views)).

### When obligations are checked

Obligations on cell contents are checked at the commit point, against the content the transaction
commits. A check at each write's position would reject every invariant occurrence, as the `prefs`
example shows, and deleting a reference cycle fails the same way.

Inside a transaction, a cell's content is typed like a local value. It has the type it had at the
position of the transaction's last write to it, or at the read version if the transaction has not
written it. Rule 3 of [Validated keys](#validated-keys) re-checks each use at a later position: a
key read from `carts` after `items.remove(𝑗)` needs `𝑘 ≠ 𝑗` at its use, as a local key does.

A write through `*r` may write a cell `x` when `r`'s site kind contains `x`. Unless the exclusivity
facts ([Converting a cell to a Mut](#converting-a-cell-to-a-mut)) separate such a write from `x`, it
counts as a write to `x` at an unknown path. `x`'s content returns to its declared type, and
rule 3 of [Validated keys](#validated-keys) re-checks the keys read from it earlier. Refinements
learned about `x` before the write are lost where the facts cannot separate the cells.

Between two writes, a cell's content can have a type that no signature names. In the first `prefs`
transaction, after `users.add(u)` and before `prefs[u] := default_prefs`, `prefs` is not a
`FullMap(UserKey, Prefs)` at that position, because it has no row for `u`. A call there to a
helper that takes `p: Mut(FullMap(UserKey, Prefs))` is a type error, although the declared types
suggest it is allowed, and the error names a type the program never wrote.

The module-local rule ([Validated keys](#validated-keys), rule 5) and the concurrency argument
([Concurrency](#concurrency)) apply to every obligation unchanged.

## Footprints and elision

### Footprints are requirements and effects

A transaction's footprint is its read requirements and its write effects. As in [6.9
Capabilities](../../../docs/chl-spec.md#69-capabilities), a read is a requirement, `requires
ReadCell(𝑝)`, and a write is an effect, `causes WriteCell(𝑝)`. The argument `𝑝` is a place
expression, written as the access it names is written, and type-checked as that access is:
`ReadCell(carts_by_user)`, `WriteCell(items[k])`, `WriteCell(s->cart->items[sku])`. A path has no
syntax of its own. A place starts at a root cell or at a parameter in scope. `.f` and `[k]` select a
field or an entry, and `*` and `->` cross into the cell a `Ref` names ([Values, Places, and
Variables](#values-places-and-variables)). A place with no steps names the whole cell. An access's
footprint names the place the access names, so `r->f := v` has the effect `WriteCell(r->f)`. A place
the type checker rejects as an access is rejected in a footprint.

A footprint names a path rather than a variable, so it can name a key within a collection, and
decide whether `xs[i]` and `xs[j]` are disjoint. A written clause follows the rules of
[6.9 Capabilities](../../../docs/chl-spec.md#69-capabilities): in a `def` it is a lower bound that
inference extends, `only` makes it an upper bound as well, and a written function type's clauses
are exact.

A `Ref`'s address type carries the allocation sites of the cells it can name ([Ref as a key into an
implicit map](#ref-as-a-key-into-an-implicit-map)). The flow of references determines the variant's
tags. Every site in the kind allocates in the `Ref`'s realm, and a root cell `x` is its own site.
The compiler resolves each path to the sites it can reach and to the path within each. A site
variable `𝜌` appears only in the compiler's form of an effect, as `?N` does; a program never writes
one.

**Not implemented.** It lands with `Ref::new`.

A cell allocated during a transaction needs no effect until it escapes. No other transaction can
hold a `Ref` to it before the commit, so its reads and writes conflict with nothing and stay out of
the footprint. The allocation inserts a fresh key into `heap_𝜌`, which conflicts with nothing
either. The cell escapes by being returned or stored into another cell, and later effects on it
name a path through that value: the caller's binding of the return value, or the cell that holds
it, as in `WriteCell(carts_by_user[u]->items)`. Every effect a signature states therefore has a
path in scope, and a signature needs no site parameters.

### Elisions

**Not implemented:** partitioning, commutativity and deterministic scheduling. Disjointness is
realized by the store partition ([How many commit stores a program
has](#how-many-commit-stores-a-program-has)) and by per-entry validation ([Map entry
commits](#map-entry-commits)).

| Elision | Condition | Effect on the engine |
|---|---|---|
| Disjointness | Two transactions' footprints are provably disjoint | No conflict check between them |
| Partitioning | Two transactions are disjoint whenever their inputs differ in a known way, such as different `req.user` | Route by key; check only within a partition |
| Commutativity | A write whose read feeds only that write, such as `balance += x` or `events := events ++ [e]` | No validation of that read |
| Deterministic scheduling | The footprint is known before execution | Order transactions without aborts, as in Calvin |

Strict serializability constrains every elision: a commutative update merged late, or a read served
from an old snapshot, can be serializable without respecting real-time order, so each elision needs
an argument for real-time order as well as for serializability.

### References read from cells

**Not implemented.** Every reference names a root cell today, and a transaction's footprint holds
each root cell a reference it reads can name ([Root cell references](#root-cell-references)).

When a transaction obtains a `Ref` or a key by reading a cell, as the `adds` loop of
[Example](#example) does, its footprint's sites are known statically and its exact cells and keys
are not. Execution then needs a reconnaissance step that performs those reads first, as in Calvin's
OLLP. This is the main runtime cost of `Ref`s.

### Across modules

Every module is linked into one program before inference and planning. The planner therefore sees
every `with begin():` block that touches a cell, whichever module it is in, and elision needs no
footprint declarations in signatures. Declared footprints serve a different purpose: stability
across reloads. An elision is a proof about the whole program, and a reload that adds a write to a
shared cell can invalidate it. A module type that bounds its runs' footprints lets a reload within
those bounds keep other modules' plans ([Reloads that widen
footprints](#reloads-that-widen-footprints)).

A `Ref` that crosses a module boundary has an abstract site kind. Its effects name the run's cells
as a whole. The clause `WriteCell(inv::*)` covers the run's cells.
That is not a place expression, and in this design `*` is the dereference of a `Ref`.

## Garbage collection

**Not implemented.** Only root cells exist today. Their storage lives for the run, apart from the
commit store's compaction of old versions ([The runtime engines](#the-runtime-engines)).

Unreachable cells, and versions no consumer can read, are eventually reclaimed. Cells are
reclaimed by reference counting. A program whose type graph of cells has a cycle is rejected, so
no cycle of cells forms and no cell is traced.

### The type graph of cells

After specialization every type is concrete. The compiler builds a graph whose nodes are
allocation sites. An edge from 𝐴 to 𝐵 means a value stored in a cell of 𝐴 can hold a `Ref` to a
cell of 𝐵. The graph is complete only if every type shows the `Ref`s its values can hold; a
closure whose captured `Ref`s did not appear in its type would add an edge the compiler cannot
see. A cell's content refers to other data in one of four ways, and only the last two are edges of
the graph:

| Kind | Example | Collector work |
|---|---|---|
| Key | A row stores a `UserId` or an `ItemKey` | None. Validated and unvalidated keys are data. |
| Containment | A row inside a cell's `Map` | None. The row is deleted when removed. |
| Counted | A `Ref(𝐵)` in 𝐴's content, with 𝐴 and 𝐵 in no cycle of the graph | A count update per `Ref` stored or removed |
| Cyclic | A `Ref(𝐵)` in 𝐴's content, with 𝐴 and 𝐵 in one strongly connected component of the graph | None: the program is rejected |

A recursive type whose cycle passes through no `Ref` adds no edge. Its values, such as an
immutable tree or DAG, are built from values that already exist, so they form no cycle and need no
tracing. Only mutable recursive structure, a cycle through `Ref`s, would need it.

### Guarantees

1. **A collection whose type contains no `Ref` is never visited by the collector.** This is decided
   from the type. A table keyed or filled by validated keys is such a collection.
2. **A write costs collector work proportional to the `Ref`s it stores or removes.** No table is
   scanned to find roots.
3. **No cell is traced.** A cycle in the type graph is a compile error that names the cycle. The
   check reads only types: `type Foo` holding a `Ref(Bar)` and `type Bar` holding a `Ref(Foo)` is
   rejected whether or not a program would link two cells.

### Cycle collection

Admitting cycles is later work. It adds cycle collection, confined to the cyclic components of the
type graph: collection starts from candidates, which are cells whose count decreased without
reaching zero, and explores only what they reach within their component (Bacon & Rajan,
"Concurrent Cycle Collection in Reference Counted Systems", 2001). Partitioning the heap by static
connectivity follows Hirzel, Diwan & Hertz, "Connectivity-Based Garbage Collection", 2003.

`@NoTrace` on a root cell or a cell type then asserts that it lies in no cyclic component. If the
type graph has a cycle through it, compilation fails with an error naming the cycle. The
annotation bounds tracing, so that no collection pass explores a large collection.

### Reference counting under transactions

- **Count updates commute.** They are blind increments and decrements, and only the collector reads
  them. They need no validation and conflict with no transaction.
- **Only references stored in cells are counted.** References held in local values or in an
  in-flight transaction are not, as in deferred reference counting (Deutsch & Bobrow). A zero
  count makes a cell a candidate, and a root scan decides.
- **Reclamation at zero is safe.** Suppose a cell's count reaches zero at commit 𝑇. A transaction
  that read a reference to it from a version before 𝑇 read it from a cell content that changed by
  𝑇. If that transaction stores the reference, its read fails validation. No reference to the cell
  can reappear after 𝑇.
- **Old versions are covered by the watermark.** The cell is reclaimed once the low watermark
  passes 𝑇, so reads of older versions still reach it. The same watermark drives removal of old
  history versions, which is the past-version case of release (see [Types](#types)).

The safety argument for reclamation depends on the read being validated. An elision cannot apply
to that read, because the transaction that removed the reference is a conflicting writer.

### Pins

A pinned cell is a root until `unpin`, or until its time-to-live passes. The collector does not
count unvalidated keys. A `Pin` whose cell has been unpinned and reclaimed resolves to `None`.

## The idea in one line

The rest of this document realizes the design above. A mutable variable is a function from a
**sequencing domain** (a time axis) to a value. "Mutation" is the incremental revelation of that
function's values as the domain advances; "reading the variable" is looking up a value at a
position. Sequential rebinding, loop accumulation, and concurrent transactions are then one model
over three domains, not three mechanisms.

A **feed**, written `out: Feed(T)`, is an immutable place defined by its contributions.
It has no surface history. Each read denotes its final collection; the runtime delivers that
collection incrementally. A mutable place instead gives its value at the read's source position.

`place::PlaceKind` distinguishes mutable and deferred places. `Type::as_place` exposes their
kind and read type, and `Type::read_value_type` implements the shared place-to-value operation.
`Type::History` remains the compiler's internal carrier: `Overwrite` stores a mutable history,
and `Append` stores a deferred collection. `HistoryKind::Append` does not expose historical Feed
snapshots in CHL. Both compile into pure dataflow.

This rests on the existing extent-vs-tiling correspondence
([operational-semantics/summary.md](../../../docs/operational-semantics/summary.md)) applied to a
time domain: a value type's *extent* is its set of final values; its *tiling* is the progress
algebra of partial states. A mutable variable's extent is the set of total functions `𝐷 ⤇ 𝑉`;
its tiling is the accumulating partial function `𝐷 ⇀ 𝑉`, each mutation a `⊕`-extension by one
position. The tiling *implements* the function; it does not redefine it.

## The model: histories and causal recursion

A mutable variable of value type `𝑉` over sequencing domain `𝐷` denotes a total function
`𝐷 ⤇ 𝑉`: its **history**. The history functions of a program's mutable variables form one
**mutually recursive definition group** (a `letrec`), whose unique solution is **well-founded**
because every recursive reference is **causal** — it consults only *strictly earlier* positions
of the domain, through one of two **causal accessor** builtins:

- `get_prev_seq(ℎ, 𝑖, 𝑑)` — for an **induction domain** (a loop's iteration index): the value of
  history `ℎ` at its latest position strictly before `𝑖`, or the default `𝑑` where it has none. An
  accumulator's history is the view of its writes, which holds only the positions that write it.
- `get_prev_txn(𝑤, 𝑡, 𝑑)` — for the **transaction domain** `Txn` (a total order of commit times):
  the value carried by the latest commit in collection `𝑤` at a time *strictly before* `𝑡`, or
  the default `𝑑` if there is none.

Because every cycle in the group crosses a causal accessor, values at any position depend only on
strictly earlier positions, and the group has a unique (well-founded) solution by induction along
the domain order. (Only the *overwrite* law forms these cycles: an append feed carries no
carry-forward, so channels never close a causal cycle — see [merge laws](#the-idea-in-one-line).
The one exception is a `Set`/`Map` fed from a loop over itself, as in transitive closure, which
closes a cycle well-founded by monotone lattice convergence rather than causal decrease;
`plan_loops` rejects it as a non-causal cycle, and admitting it is unspecified.)

### Sequencing domains

| Mutation context | Sequencing domain | Causal accessor |
|---|---|---|
| Sequential statements | degenerate (each position used once) | plain `let` shadowing; no letrec binding |
| `for` loop | the iteration source's domain (`UIntRange` for a literal list, a `DataSource` domain for a stream) | `get_prev_seq` |
| `with begin():` transaction | `Txn`, an anonymous total order issued by the runtime | `get_prev_txn` |
| `while` loop *(future)* | a prefix of `Nat` bounded by the running condition | `get_prev_seq` over a self-ceiling domain |

A loop runs in its source's key order, because the store is keyed by the source's positions. A
comprehension across two sources (`[e for x in xs for y in ys]`, join or not) is keyed by
`(𝑖, 𝑗)`, so a loop over one runs its pairs lexicographically. A concatenation `xs ++ ys` is keyed
by a tagged union, whose parts have no order between them, so a loop that must run in order is
refused over one (`docs/chl-spec.md`, "Ordered loops"). A source that delivers out of its order, as
a product with a streamed part does, is still run in it (`src/interpreter/design-operators.md`, "The
driver").

A mutable variable's domain is the domain of the context that **writes** it (`Txn` excepted — never
inferred, always spelled at the introduction). A `:=` inside a `for` body introduces one whose
domain is nested within the enclosing loop's, and the nested `Transact` is what carries it: the
introduction seeds the read-your-writes environment, an inner `for` that writes it folds it into its
own recurrence, and a statement after that loop reads the final value. `body_introduced_mut_vars`
in `lower/loops.rs` names them and the `MutDecl` arm of `mut_elim.rs`'s `WriterWalk` seeds them.
The variable restarts at its seed on the next iteration, the seed being re-evaluated there; the
write set the enclosing loop carries never names it, so the enclosing store has no key for it.

The scope is the block that writes it, so an `if` branch introduces one of its own. The walk seeds
it in that branch's environment, and the merge after the `if` covers only the variables bound before
the `if`, so the introduction ends with the branch.

Three introductions have no nested `Transact` to carry them. A **transactional** one inside a `for`
body would need a `Txn` order per iteration, so it is rejected at lowering. One inside a loop that
writes no mutable variable declared before it, a generator or a loop that only feeds, has no
recurrence of that loop to nest in, and is rejected at lowering too. A `:=` inside a `with begin():`
block would need one per transaction, and has no gate of its own: lowering emits it as a *write*, so
the program is rejected at inference as `Unbound variable`, naming neither the construct nor the
alternative. The rejection is right; the message is about the wrong thing. What both rejections
replace is a per-iteration shadowing `let`, which silently discards each update at the boundary —
the failure `:=` exists to make impossible.

The structural difference between the two causal accessors mirrors a difference between the two
kinds of variable:

- An **induction variable** has exactly one writer (its loop), and its domain is that writer's
  domain. Its history binding is directly the recurrence:
  `cnt = λ 𝑟 → get_prev_seq(cnt, 𝑟, init) + 1`.
- A **root cell**'s domain (`Txn`) is no writer's domain — writers iterate
  request streams, and an oracle assigns each transaction a commit time. So its history is defined
  *indirectly*, through **commit records**: each writing site produces one `{time, write}` record
  per iteration, and the variable's history searches those records by time. The commit-time oracle
  is a per-site builtin `begin_<site> : 𝐼 ⇒ Txn` mapping the site's iteration index to the
  transaction's position in the commit order.

Feeds, the **append-only** form of mutability, are realized as the letrec's **outputs**. The body
of the letrec is a record of channels, one field per defer or sink. Each channel is a function over
its contributing loop's domain, or over `Txn` for a feed inside a `with begin():` block, and may
reference the letrec's bindings. A feed is an output by realization, not by nature: `<<`, like `:=`,
is surface mutation rather than a purely functional representation, and the same eliminator
discharges both into a pure history. The append merge law has no carry-forward, and that is what
lets a feed be a plain output rather than a cyclic binding.

### A mutable variable read is an explicit operation

`infer::emit::emit_value_read` reads a place before constraining a value operand. Assignment,
return, product fields, ordinary arguments, operands and collection sources are value positions.
A Mut gives its current value. A Feed gives its complete collection, retaining the dependent
key binder. Neither read is a subtype coercion.

`Borrow(place)` preserves the place in a call argument. The source writes `&x`, and `emit_apply`
checks that its operand names a place. Unmarked arguments always read values. `ParameterMode`
records whether a source parameter receives a value or a temporary borrow. Lowering infers a
borrow from writes, contributions or forwarding with `&`; an explicit place annotation also
asserts borrowing. A caller cannot change a value parameter's mode by passing `&x`.

`Borrow` and `MutWrite` carry the same `Place` representation: a root and a path of fields
and indices. A binding root names its storage without reading the content. A reference root
evaluates a Ref value and projects that cell's content. A-normalization names the reference
operand before the indices, and a compound assignment shares these operands with its read.
The reference and index operands are value reads, not borrows of the parameters they name.
`await_final` names its cell directly because it reduces a complete mutable history. Every
source function result
reads a value, including a bare final place name. No tail walk rejects that read as an escape.

Inlining consumes each `Borrow` when substituting the argument into its named parameter.
A borrow surviving to channelization violates the pass invariant. No executable reference
operation reaches planning.

### A read is performed where it is written

A read denotes the value the variable holds at the point it is performed, so A-normalization
(`ccl/anf.rs`) names one where it stands, in sequence with the writes beside it. Every other atomic
term denotes one value wherever it stands, which is what makes leaving one in a position a hoist
moves past free. A hoist moves the terms beside a read earlier, so the read is performed after them:
in `t = (x, g(x))`, with `g` writing through a `Mut` parameter, hoisting the call leaves the element
reading `x` to be performed after the write. Named, the element is the value `x` held where the
tuple was written.

An application's borrowed argument is the position this does not reach. A read there may be the
place a callee's borrowed parameter writes through, which is a question about the callee's
parameter and so unanswerable before inference, and the mention has to stay bare for `emit_apply` to relate it to
that parameter. Such a read is performed at the call.

### A read is named while inference runs

Each of those bindings is a **read segment**'s — the statements between one write to that variable
and the next — and `mut_read` (`ccl/mut_read.rs`) adopts it as one, minting for the single value
position A-normalization leaves in place, a value-position `match`'s scrutinee. Every read in a
segment references the segment's binder, which is opaque (`^=`), so a type lifted out of its scope
keeps the binder rather than reading the mutable variable back in its place.

The snapshot binding holds the root's value at its original evaluation position even when its
read requirement names only a part
([A read requires the parts its uses select](#a-read-requires-the-parts-its-uses-select)).

A refinement is what demands the name. Inference refines a computed value by the term that computed
it, so an operand reading `x` types as `{Int | __elem == x + 1}` — a type naming a mutable
variable, which is [what no type may do](#a-mutable-variable-read-is-an-explicit-operation) and
which nothing binds where the type travels. Read through a binder, the same operand types as
`{Int | __elem == __read + 1}`.

A call that borrows a place can both read and write it. A binding of its result is opaque for
the same reason as a binding of a read. For example, the membership predicate of
`m[next_key(&calls)]` names the returned key. Discharging the call into that predicate would
state a second access to the place and, on substituting the function, put its writes in a type.
Each call keeps its own result. It opens no read segment.

#### Where a segment continues

A segment ends at a write or an explicit borrow of its variable, and at a call that may write it.
A `for` body, a `with begin():` body and a lambda body start their own segments. Four constructs
continue the segments open where they stand instead:

- **A loop body that does not write the variable.** A `for` body reads a variable it never writes
  through the enclosing block's segment binder, so the binding stands once ahead of the loop rather
  than once per iteration. No iteration changes the variable, so the two denote the same value,
  and a type naming the read, such as the rows of a feed in the loop filtered on it, names a binder
  bound outside the loop.
- **A comprehension's element.** Its sources and guards are read in the enclosing segment, and the
  element reads a variable it never writes through that segment's binder. A key of `keys(x)` and a
  lookup `x[k]` in the element then project one read of `x`, so the key's type names the
  collection the lookup reads (`a_cell_s_keys_in_a_transaction` in
  `tests/it/compilation_pipeline/lookups.rs`).
- **A `match` arm.** An arm runs at most once, where the `match` stands, after its scrutinee and
  guards, so it continues every segment they leave open. A read in the arm of a variable the
  scrutinee read names the scrutinee's binder, and the arm's fact about the scrutinee is a fact
  about the arm's reads: in `match c[k]: case some(s): c[k]! += 1`, the `!` reads the `c` the
  fact names.
- **A statement spine in a value position**, such as the bindings lowering puts around a projected
  write. It is evaluated once where it stands. Its writes end the segments for the statements
  after it.

A call to a let-bound function that writes nothing ends no segment. Such a function's body holds no
write, borrow or `with begin():`, and calls only primitives, trait functions that cause nothing, and
other such functions (`mut_scope::functions_writing_nothing`). `std::keys` is one, so `keys(x)` in a
block reads the segment's binder rather than ending the segment.

A binding of `await_final(x)` or `history(x)` is opaque as well, whether A-normalization hoisted
it or the source wrote it. A transparent binder would put `x` back into a type lifted out of
its scope. A read through a reference also needs an opaque binding because resolving the
address introduces the root names. Its operand is a value and may itself need a sampled read.
Reading the committed versions opens no segment on the selected root.

A binder `mut_read` minted is substituted back immediately after inference, except where a type
spells it: a binding on a writer's spine is an operator in the graph, and the phases below recognize
a read by its term. Every use of such a binder precedes the write that ended the segment, which is
what makes the substitution sound; `inline` moves uses, so it runs after.

Captured Mut writers are rejected after inference (`captured_mut_writes`), including writers
capturing ordinary borrowed parameters even when the loan is made from a cell. Contributions
through a Mut must be marked within its scope.
Root cells, declared with `Cell(V)`, support captured writers because commit time
orders its writes. Deferred writers may capture a Feed within its declaring scope because their
contributions need no source ordering.

A-normalization's binding stays. Its uses carry no such ordering — one hoisted out of a value
position can stand after the write that ended the segment — and the binding is what holds the read
at its source position. `inline`'s read-once rule drops the ones read exactly once whose definiens
no write in the body disturbs, and `mut_elim` inlines the ones standing on a writer's spine; one
read twice, spelled in a type, or blocked by a write reaches planning as an opaque `let`. A
transparent binding of a read, `k = x`, stays where a type spells `k` for the same reason: `inline`
substituting it would put `x` in that type. A diagnostic raised past inference — `lambda_elim`'s,
or op-conversion's — spells such a read `__anf`, the rename below reaching inference errors alone.

A diagnostic spells the binder as the variable it reads. `mut_read::read_respelling` builds that
rename and `compile_program` applies it to an inference error's types and the binders it names, so
a message reports `{Int | __elem == x + 1}` where the type carries the binder. The rename is
display alone: substituting the variable into a type inference still holds is
[what no type may do](#a-mutable-variable-read-is-an-explicit-operation). A binder the user wrote
keeps its spelling — `x0 ^= x` names the read itself.

An unannotated mutable variable takes such a refinement as a contribution. Its value type is an
inference variable minted at the declaration, outside every read binder. `x := 0` followed by
`x := x + 1` records `{Int | __elem == __read + 1}` on that variable, over a binder the variable's
own scope does not hold; the binder is opaque, which is what admits the reference
(`src/ccl/design/type-inference.md`, "The invariant"). The join over the seed and the write
establishes neither predicate, so the variable types as `Int`, and the joined value type of a
mutable variable written more than once carries no refinement.

A write inside a `for` body is the case still refused. Its contribution names the loop target, which
carries neither a definiens to discharge nor a fact that outlives its scope.

A read that reaches a refinement predicate before inference is named by A-normalization ahead of
the term carrying it, one binding per variable, and renamed in every copy at once. Two terms do: a
comprehension's guards and sources, which `ccl/comprehension.rs` places in its cast's predicate, and
a refined cast's value, whose target holds a copy of the term. Neither performs a write, so every
read in one denotes the value at the term's position, the place positions inside it included.
A-normalization does not descend into a type, and this rename is what keeps such a predicate off the
variable: `[z for z in xs if z > acc]` types over `{… | z > __anf}`.

Outside those terms, four positions keep the read as lowering built it, in both passes, each because
a later pass reads the term there: an application's function, an explicit borrow argument,
a block's terminal expression and the value of a feed (`rewrite_as_of_reads`). Ordinary call
arguments are atomized as value reads before sibling computations can mutate their places. The
module docs carry the per-position detail.

A read binder is opaque only while inference runs. Mutability elimination gives every value a
mutable variable holds a binder of its own, so a read binder's definiens is then that value, and
`mut_read::reveal` makes every opaque binder transparent: a type lifted past one reads its
definiens, as past any `let`. It does so in the terms the types hold as well as in the tree. Held
copies and the tree are compared by normal form, which discharges only a transparent `let`
([Predicates are compared by normal form](type-inference.md#predicates-are-compared-by-normal-form)).
A value a loop computes is read through the loop's history, which no term outside the loop spells. A type that leaves its scope holds a sum over the domains it could
have, `Σ (𝐷 : LosslessSubtypesOf(𝐵)). 𝐷 ⤇ 𝑉`, and a fact about a value naming it is dropped; a `box`
introduces the sum where the value crosses, at the scope's result or at a feed to a channel declared
outside it. A tuple or record holding such a collection is boxed at each component, spelled out by
its projections where it is not a literal, and a list literal at each element.
`[z for z in [1, 2, 3, 4] if z > acc]` after a loop writing `acc` is fed as a collection over some
subset of `0..4`.

### A read requires the parts its uses select

A read takes the variable's whole value where it is performed, and a transaction depends only on
the parts the program then looks at. A read's region is the union of what its uses select
(`mut_read::selections`):

- A product projection selects a component and an application at a key selects the entry there,
  as in `x.a[k]`. A checked lookup selects the entry too, and its `Option` holds that entry.
  Applying a stored function selects its result at the key: a function is written only whole,
  and a whole write overlaps every key. A key that is neither a literal nor the name of an
  immutable value selects every entry.
- A `match` whose one arm that computes is `Option::some`, over a checked lookup's `Option`,
  binds its payload to a copy of the entry's selection, so `x[k]!.a` selects the component `a` of
  the entry at `k`. Its other arm is `case Option::none: unreachable`, which leaves no branch in the
  `Case`, so the `match` does not read which constructor built the `Option`
  ([Unreachable arms](type-inference.md#unreachable-arms)). Any other `match` takes its scrutinee
  whole.
- A `let` copying a selection binds it, whether `mut_read` minted the binder or the source wrote
  it (`s = x`), and each use of the binder selects from it as the same use of the read would. A
  copy is never an alias: `s` keeps the value `x` held where the read was performed.
- A call the collection rule answers is its argument, so `x[k]`, which reads
  `Indexable::values(x)` at `k`, selects the entry at `k`
  ([A collection is answered off the table](type-inference.md#a-collection-is-answered-off-the-table)).
  A call that an instance answers, or that the rule has not answered when inference leaves the
  call, takes the value whole.
- Any other use takes the value whole: an operand of a call, a constructor or an operator, a place
  declared from it (`local: Mut(V) := x`), a type naming a copy, and a copy nothing uses.
- A type that names a copy only in the domain of a membership proposition `(𝑘 : 𝐷)` selects
  nothing of it. Only a checked lookup states that proposition, of its own key and collection
  operand, and the lookup selects the entry at `𝑘` or more of that operand.
- A type that names a copy `𝑐` only as the operand of a checked lookup `(𝑐, 𝑘) ▷ lookup?` selects
  nothing of it either (`type_mentions` in `src/ccl/mut_read/selections.rs`). The checked read
  that lowering binds beside a write through `m[𝑘]!` has such a type, with the facts
  `ctor_is(some)` and `ctor_payload(some)`. The term that the type stands on holds the same lookup,
  and that term selects the entry at `𝑘`. Selection is sound because a type fact is read only where
  its term is evaluated.

Inference applies these rules as it emits each node. The mention begins a selection, each node
selecting from an operand extends the operand's selection by its step, and a use taking it whole
records its region on the mention's own capability variable, because the mention performs the read
([Capabilities on every expression](type-inference.md#capabilities-on-every-expression)). A region
recorded after the mention left emission reaches every variable the mention's reaches, since a
capability variable resolves through its edges when it is read. A key bound after the mention is
outside the mention's scope, so the region names any key there. A read through a reference selects
from its cell's region the same way.

Transaction planning walks a block by the same rules to name the entry keys a decision evaluates
([Map entry commits](#map-entry-commits)), including the terms of keys bound after the mention.
Neither analysis changes the read segments, the bindings or the evaluation order.

## Surface language

The surface syntax and the behaviour a programmer observes — `:=` mutation, `with begin():`
transactions, the read rules (read-your-writes, the trailing induction read, reading a `Txn` mutable
variable only inside a transaction), feeds as deferred collections, `await_final`, and the
ordering-and-concurrency contract — are specified in the
[CHL spec, "Mutability, transactions, and feeds"](../../../docs/chl-spec.md#8-mutability-transactions-and-feeds).
The sections from here on specify the **realization**: how lowering, `mut_elim`, `channelize`,
planning, and the runtime engines eliminate all of it into pure dataflow.

Two surface facts are load-bearing for the realization and worth restating here:

- **`:=` introduces and writes; sharing is never inferred.** A mutable variable is made by the `:=`
  operator, not the annotation; a cell is declared as `x: Cell(𝑉) := …`
  (sharing never arises by inference). Type application is parenthesised at both the surface and the
  CCL `Display` level, so `Mut(𝑉, 𝐷)` renders the same way throughout this document and in the
  language.
- **A `Txn` mutable variable is read only inside a `with begin():` block.** Every block that
  mentions one is a transaction, whether or not it writes, so every such read is a snapshot read at
  the tick the engine places the transaction at ([Every transaction takes a
  tick](#every-transaction-takes-a-tick)), and a reply it feeds rides its commit ([Replies ride
  their transaction](#replies-ride-their-transaction)). The one read that waits for the whole
  history instead is [`await_final`](#await_final).

> **Design commitment — transactional mutability is unordered.** There is no ordering guarantee
> between transactions on the same `Txn` variable beyond the existence of *a* commit order the
> runtime picks; a program may not assume one transaction serializes before another, and nothing in
> the compiler or engine should impose such an order. The read of a transaction that only reads is
> the direct consequence, **not a defect**: a trailing `with begin(): out << balance` after a loop
> may take its tick before the loop's first commit and read the seed. The only ways a `Txn` value
> interacts with the world are: read/written **inside** a `with begin():` (rejected outside one — as
> a feed RHS or anywhere else), or observed as a definite committed value through
> [**`await_final`**](#await_final) — the single sanctioned terminal read. Do not add
> inter-transaction ordering to "fix" the early-read case; the unordering is the intended model, and
> `await_final` is where determinism comes from when a program needs it.

> **Direction [Decided].** Under
> [chl-proposal-sequencing.md](../../../docs/chl-proposal-sequencing.md#transactions),
> `with begin():` is spelled `with txn::begin():`. Two transactions juxtaposed in a sequential
> context commit in written order, and two juxtaposed in a concurrent context stay unordered. A
> transaction also requires `Temporal`, so a block at a module's top level, such as the trailing
> block above, is an error.

### Named realms

Every realm `R` has commit domain `Type::Txn(R)`, where `R` is the concrete nominal type that
`Cell(V, R)` and `begin(R)` name. Lowering refuses an instance of `Realm` for a type not declared
as the unit type, `type R = {}` (`declare_instance`). The default realm is `std::txn::Default`, a nominal type that
`stdlib/src/std/txn.cambra` declares with an instance of `Realm`. Lowering records it when
`std::txn` lowers (`InstanceTable::declare_realms`), and the prelude imports `std::txn` so that it
lowers before every module outside the std root. Lowering stamps it on `Cell(V)`, `begin()` and
`Transaction`, so inference and the later passes read every realm off a type or a node. A default
realm's domain renders `Txn`, and any other renders `Txn(R)`.

Each block's domain travels on its `Begin` marker, and each cell's domain travels on its history
type. Inference requires `std::txn::Realm(R)` of every cell's and block's realm through the trait
solver, the default realm's included.

The `Transaction` requirement carries the realm type `R`, not the commit domain, so a use of a
function whose clause names a realm type parameter instantiates the realm with the use's other
types. A block discharges a requirement whose resolved realm is its own (`Requirement::implied_by`),
and reports one whose resolved realm is not by the same test (`InferCtx::transaction_realm_errors`).
A realm instantiated at a use resolves as emission constrains the use's types, so a resolution
computed before then may not yet discharge the requirement. Settlement invalidates cached
capability resolutions (`capability_types_settled`), and the block's filter decides again by the
resolved realm, as each `try` decides by resolved exception types (`settle_catches`).

The transaction phase forms stores from connected cell footprints. A block's footprint keeps only
the cells of its own realm: every read, write or loan of a cell requires the cell's
`Transaction(R)`, which only a block of realm `R` discharges. A top such as a call's declared
`WriteCell(*)` names every cell but reaches none of another realm's, so a store's cells share one
realm. The cell's domain also types its split record-field histories, commit records and terminal
reads. The interpreter runs the commit operator for each store, and each store has its
own clock.

## CCL representation

### Root cell references

`ref(x)` takes the name of a root cell. Its operand retains its place type through inference, just
as the operand of `await_final(x)` does. The reference's content type and realm come from that place
type. The inferred third argument of the compiler's `Ref` is its address type: a variant whose tags
name allocation sites. A root cell's tag has a `Unit` payload. Joining reference values joins their
address variants. `Ref(V)` names the default realm, as `Cell(V)` does, and `Ref(V, _)` infers it.
A nominal declaration whose constructor holds a reference abstracts over its omitted address
argument. The anonymous parameters carry the site types
through the enclosing nominal values, so their site sets join where the values join. Forming a
reference requires no snapshot.

The parser expands `r->f` to a dereference followed by a field projection, moving a borrow
marker to the dereferenced place. Every dereference lowers to `CellDeref`, `*ref(x)` included,
so a reference formed in place and one held in a variable take one path. Inference records
`Transaction(R)` and a read requirement rooted at the reference's address type and evaluated
key. A reference whose address type is one site reads that site's cell, which the read's region
names after inlining. Its uses select from it as they do from a named cell read
([A read requires the parts its uses select](#a-read-requires-the-parts-its-uses-select)).
A write or borrow uses a reference-rooted `Place` with the same address type and key.
The ordinary path checker types its projections against the content type; a loan has the
same `Mut(V)` type as a loan of a named cell. The type of the Ref operand names the realm,
which the place's transaction requirement records. Read and write capabilities use the
transactional family for a reference root, including after substitution of a lent path.
Cell regions use allocation-site address types for named and indirect accesses. A named cell's
region has one site with a Unit key; it retains its lexical name for scope and substitution.
Coverage and overlap compare site sets, keys and projected paths. A local declaration
does not alias a cell; a loan parameter whose storage is unknown may. The shared SMT encoder
compares reference addresses as structural variants: a guard such as `r != s` establishes
disjointness even when the references' site sets overlap.

A written cell capability uses the ordinary place syntax, including `ReadCell(*r)` and
`WriteCell(r->cart->items[k])`. The signature's parameter types supply each reference operand's
address type. Clause keys close over the parameter coordinates and restate at the caller's
arguments, including reference paths and their address types. A reference region with a key covers
only a region with the same key. One whose key is a wildcard covers a region whose settled
allocation sites are a subset of its own. Substitution of a specialized reference argument restates
the address type at the argument's settled type before restating its key. A `let` that copies a
reference-valued access records the access's path as the binder's key, so a region keyed by the
binder names the path. An evaluated key names an immutable value or a literal. A reference key can
also be a path that reads another cell; it names the content that read selects
([A path through a reference reads it when the function starts](#a-path-through-a-reference-reads-it-when-the-function-starts)).
Entry indices and the equality terms in loan overlap queries admit only evaluated keys. Restating
an entry index to a symbolic path widens its region or discards its exclusion.

#### A path through a reference reads it when the function starts

A clause path names the content each dereference in it reads when the function starts, or, in a
function that runs transactions, when the transaction reading it starts (`docs/chl-spec.md`,
"Discharging requirements and effects"). `WriteCell(r->target->a)` names part of the cell that
`r->target` holds at that point. Inference keys a body's region by the content its reads select at
the points they read, and the edge from the body to its function's type restates each key as the
path a clause would write.

A dereference in a key (`FootprintKey::Deref`) carries the **read point** it read at, the
`ReadPoint` naming the lambda whose body read it and a point in that body. A dereference with no
point reads the content when the function starts, which is how a clause writes it. The body's
`ReadPoints` (`crate::ccl::read_points`) records each point and each write that can change what a
later read selects: a write of a transactional cell's part, with the key of the value it stores, a
loan of one, and a call. Each also records the loops, transactions and `match` arms it stands in.
Two reads with no write between them in the same constructs share a point.

A `let` that copies a reference-valued access stamps each dereference in the access's path with the
current point. A call's edge stamps each dereference that carries no point in what the callee
requires and causes, because the callee reads at its start what the caller reads at the call. The
edge of a collection, which is evaluated where it is built, stamps the point where it is built.

The edge from the body's capability variables to its function's type restates a key read at one of
the body's points by the writes that can precede the read and change the place it reads:

- With no such write, the key is the read's path, with no point.
- With one such write that runs before every read at the point and writes exactly that place, the
  key is the key of the value the write stores. `r->target := o` followed by `r->target->a += 5`
  causes `WriteCell(o->a)`.
- Otherwise the key widens to a wildcard, which only a wildcard region or a top covers.

A write precedes a read when it comes earlier in the body and is not in another arm of a `match` or
an `if` the read is in, or when a loop runs both. A read in a transaction sees only writes in that
transaction. A call can change a place when its settled capabilities hold a `WriteCell` that
overlaps the place, a top over `WriteCell`, or a clause parameter.

A call's capabilities are complete once inference settles the capabilities' types
(`capabilities::capability_types_settled`). Each body's table reads them the first time it
restates a key after that point. Until then every key keeps its points, and a scheme `cambra check`
writes is rendered after it. A copy of a body made at instantiation renames the table's keys and
takes the copy's call variables, so a call through a parameter is decided by what each use passes.

Before inlining, each reference becomes a value of the compiler's `Ref` whose payload is the
variant of the linked cell's declaration site with a `Unit` key. The site includes its run path and
survives recompilation. Nominal equality compares the tag and key. After inlining, each reference
access with a closed address variant over root cells becomes a match on
the nominal payload and its site tag. Each arm reads or writes the corresponding named cell.
The branch writes retain the original projection path. Inlining substitutes a reference loan
as a place before this dispatch, so it introduces no storage or separate loan mechanism.
Before transaction planning, cell regions resolve to the corresponding storage bindings and
paths, including the singleton regions of directly named cells. A positive
region can widen to the union of the possible roots; an exclusion of a single unknown choice
of root cannot widen to that union.

The reference interpreter resolves the address to a root cell and evaluates projected paths from
that cell. It can evaluate stored and runtime-selected references as an oracle for compiler
support. Transaction reads and writes identify the actual root cell, including accesses through
loans and references. The interpreter judges a transaction's reads against the writes named by
its body and the cells its evaluated writes reach.

### Surface-marker nodes: `For`, `MutWrite`, `Begin`, `Feed`

Lowering emits **surface-CCL** markers — nodes in 1:1 structural correspondence with the CHL
statements, doing no semantic work; they change representation only, leaving structure for the type
checker and `mut_elim` to interpret. ("Surface CCL" names the short-lived dialect that still carries
these markers; `mut_elim` + `channelize` rewrite it into **pure CCL** — the marker-free value algebra
the rest of the pipeline runs on. This is the concrete input→output contract of the mutability
eliminator, stated by content rather than by a "mirrors CHL" adjective.)

- `For { position, target, iter, body }` — every statement `for` loop, generator / side-effecting /
  mutation alike (comprehensions keep their expression lowering). Lowering does not distinguish
  the loop kinds — that classification is the phase's, post-inference (see
  [Mutability is the type](#mutable-declarations-and-writes)). Value `Unit`;
  `iter : (𝑟 : 𝐼) ⤇ 𝑇(𝑟)`, with `position : 𝐼` and `target : 𝑇(position)` bound in `body`. The
  recurrence `mut_elim` builds binds the loop's position as its own.
- `MutDecl { storage, binding, init, body }` — one mutable variable **introduction** (`x := init`),
  binding `x` as a mutable variable over `body`. The declaring half of `:=`, paired with `MutWrite`
  for its writing half; before it existed the introduction was a `Let` carrying a `Mut` annotation,
  and every pass that had to recognize one consulted that annotation as a proxy for the declaration.
  It is the only node that binds a mutable variable (a borrowed `Mut` parameter aside), which is
  what makes "is this binder mutable?" a question about the node rather than about a type that
  happened to survive inference. `storage` names the declared storage class, local induction or
  run-owned cell, independently of the history domain. `Cell(V)` declares default-realm storage.
  Inside a transaction, a cell is a `Mut(V, 𝐷)` seeded with its content at the transaction's read
  version, and the commit writes only its final value. The domain `𝐷` is a fresh variable for each
  loan: the loan is one version of the cell inside one commit, so it has no position in the cell's
  history over `Txn`. A cell therefore lends its content by the ordinary `&place` construct, and
  one helper can take a local or a cell. A loan requires `Transaction`. `Place::root_ty` retains the
  root's storage type, `Mut(V, Txn)`, for substitution, and its footprint and `Transaction(R)`
  requirement identify the access. When inlining retargets a borrowed
  parameter to a root cell, the capabilities on the parameter move to the cell's family:
  `Write(p)` becomes `WriteCell(c)` and a read of `p` becomes a read of `c`'s history
  (`Capabilities::in_cell_family`). The transaction phase collects cells by their declaration
  kind.
- `MutWrite { place, value, kind }` writes a place and yields `Unit`. The root must have type
  `Mut(𝑉, 𝐷)` or be a reference to a cell with content type `𝑉` in the active realm. Inference walks
  the path in `𝑉` and checks the contribution against the selected type. A product field uses the
  product's field type. A terminal map index checks the declared key type; it may insert a missing
  entry. An index into an exact-domain collection requires a key in that domain. An intermediate
  index in a partial map is a `!` step, and lowering proves it by the checked read of the entry: it
  binds `c[k]!` around the write (`lower::exprs::lower_place_write`), so the write compiles only
  where the facts in scope prove `k` present, and the refusal is the `!`'s own type error. Emission
  names the place's region without a proof of its own. The compiler refuses dependent codomains
  and projected writes through refined or dependent containers that it cannot check. Product
  shape must be known where the write is emitted.

  `kind` is `WriteKind::Replace` for `p := 𝑣` and its compound forms, and `WriteKind::Remove` for
  an entry removal `p.remove(𝑘)`. A removal's place is `p[𝑘]`, and its value is the `unit` it
  stores nothing of. Lowering builds it through `lower_place_write` as it builds an assignment, so
  `m[𝑘]!.remove(𝑥)` proves `𝑘` present as `m[𝑘]!.x := 𝑣` does. Inference checks `𝑥` against the
  key type, as a terminal index's key, and requires that the indexed collection be a sum, a `Map`
  or a `Set`, whose keys its type leaves open. The removal contributes no value to the entry.

  The facts reach the `!` through three rules. A `match` arm continues the read segments open at
  the `match` ([Where a segment continues](#where-a-segment-continues)), so the arm's read of `c`
  is the scrutinee's. The encoding interns a checked lookup by its terms after
  replacing A-normalization temporaries and copies by their definitions (`smt::dealias`), and it
  reads a tag test or a payload projection of an `Option` as the constructor test or payload read
  (`smt::ctor_tests`), so a key read out of an outer arm's payload is one atom in the inner arm's
  fact and in the `!`. After the transaction phase flattens a nested arm's guard to
  `{ 𝑐 → 𝑏; true → false }`, the guard's facts are `𝑐` and `𝑏` (`smt::guard_facts`).

  Executable, the write is an entry edit at every level of its path: `idx[k]![x] := ()` is the
  packet `(index: k, edit: (index: x, edit: (replace: ())))`, which commits as
  `Change::Entries{k: Entries{x: Replace(())}}`, and `idx[k]!.remove(x)` is the packet
  `(index: k, edit: (index: x, edit: (remove: ())))`, which commits as
  `Change::Entries{k: Entries{x: Remove}}`. Their entry accesses are the outer map's entry at
  `k`.

  A projected assignment keeps its path until the statement. A transaction can emit a guarded
  edit directly. When the body needs the updated value, `mut_elim::resolve_write` rebuilds
  the root. A sequential write uses the current binding. In a loop or transaction,
  `WriterWalk` supplies the root and operands from the environment at that statement. Each
  enclosing product retains its other fields. An index replacement uses `insert`, and a removal
  uses `remove`: `(𝑐, 𝑘) ▷ remove` is `𝑐` without `𝑘`'s entry. An intermediate index first reads
  the existing entry (`place::select_entry`). Over an explicit domain the read is the total
  application `𝑘 ▷ 𝑐`. Over a collection indexed by a witness, a partial map or a list, it is the
  checked lookup's payload `(𝑐, 𝑘) ▷ lookup? ▷ variant_project(`some)`: the step is a `!` step,
  so the facts where the write stands prove `𝑘` present, and no type of `𝑘` states membership in
  the witness that a total application requires. A loan never reads through a partial entry
  (`emit::projected_entry_type` refuses one), so `Place::read_term` and inlining's
  `Place::read_path` read through explicit domains only.

  The write capability names the root and path. A literal or immutable value identifies an
  entry. A wildcard covers a key that has no name. Transaction planning captures the entry
  accesses before the writer chooses how to represent the assignment.
- `Begin { domain, body, commits_on }` — one transaction block, made a *single* statement
  (`ExprStmt(Begin{block}, rest)`), or bound by a `let` in value position
  ([A block in value position](#a-block-in-value-position)), so a loop body may freely mix a
  per-iteration transaction, sibling induction writes, and feeds. `body` is the per-transaction
  statement chain. The transaction phase strips it: a block reading or writing a root
  cell becomes a commit site (partitioned by mutable variable domain — induction writes
  lifted onto the enclosing loop); a block that mentions none is unwrapped where it stands. A
  standalone block lowers to a `Begin` on its statement chain, and the phase runs its site over the
  singleton `[unit]`. `commits_on` is `` `__ok `` on a block an exception escapes
  ([A block an exception escapes](#a-block-an-exception-escapes)) and `None` on every other.
- `Feed { name, value }` / `Defer` — a `<<` feed and its channel. These survive into inference (so
  a defer binding is typed, at `Feed(𝑉)`) and are eliminated by mut_elim (feeds via channelize).

`For`/`MutWrite`/`Begin`/`Feed`/`Defer` are **pre-phase surface-structure nodes**: pure placeholders
no pass executes, eliminated wholesale by mut_elim + channelize. The purity invariant
([src/ccl/CLAUDE.md](../CLAUDE.md)) holds the same way it does for `Defer` — the phase asserts no
residue, and planning/op-conversion never see them.

### Mutable declarations and writes

A mutable place has an internal `Type::History { history_kind: Overwrite }`.
A `MutDecl` for local storage has a domain inferred from the writing loop or statement spine.
A cell declaration fixes its domain to the commit order of its realm. Lowering tracks root cell
names to route writes and recognize `ref` and `await_final`. Inference checks the place types
of reads, writes and borrowed parameters.

Lowering decides nothing about the loop: every `for` becomes a `For` marker (above), generator
and mutating alike, because the classification needs a type that does not exist yet.
Loop routing follows inference and reads the `Type::History`:

1. **Writes require a mutable** (`MutWrite` target must be `Mut`, above). A `+=` / `:=` to a plain
   binding is a type error, not a shadow. This is the single rule that makes "declare it with `:=`"
   a real discipline rather than a lowering-time heuristic.
2. **A borrowed parameter carries a place type.** `lower_params` uses an explicit `Mut(…)` or
   `Feed(…)` annotation, or seeds that type from writes or contributions in the body. Forwarding
   with `&` sets the borrowing mode and leaves the place kind to inference. Inference checks the
   caller's loan against the parameter's place type. See
   [place reads and borrowing](#a-mutable-variable-read-is-an-explicit-operation).
3. **Loop routing is the phase's** (see [mut_elim](#mut_elim-eliminating-overwrite-mutability)): a `For` whose body
   writes a `Mut` variable bound outside the loop is an accumulator recurrence; any other `For` (only
   feeds/yields, or writes to loop-local mutable variables) is a plain map — rebuilt as the
   `Compose([iter, λ target → body])` generator shape. Transactional-context checks (a `Txn`
   mutable variable written outside `with begin():`, an induction accumulator written inside one) are likewise
   post-inference, dispatching on `Mut`'s domain.

The payoff: lowering has one loop path and one write path, no `is_mutable`/`with_shadowed`
book-keeping, and no base-name scoping scaffolding — a shadowing parameter spelled like an outer
mutable variable is a different binding with its own (non-`Mut`) type, handled by ordinary inference.

### `Mut` is a CCL type

`Type::History { function: 𝐷 ⤇ 𝑉, history_kind: HistoryKind::Overwrite }` (displayed `Mut(𝑉, 𝐷)`) — a
wrapper variant carried on the introduction's binding and on every reference to it. It shares the
`Type::History` variant with a feed channel, distinguished by `history_kind`; a mutable variable is the
`Overwrite` (last-write-wins) kind. Making mutability a real type buys two things:

- **Borrowed parameters.** A function can borrow a mutable variable as a parameter
  (`def bump(c: Mut(Int)): c += 1`) and write *the caller's* variable. Because mut_elim
  runs after inlining, this needs no new machinery: beta-reduction substitutes the argument
  variable for the parameter, so the callee's `MutWrite`s land at the call site naming the actual
  mutable variable. A function can also take references and open the transaction that writes them.

  ```python
  def transfer(src: Ref(Int), dst: Ref(Int), amt: Int):
      with begin():
          *src -= amt
          *dst += amt
  ```

- **Mutability survives α-renaming structurally** — a type rides the binding through every rename.

Typing:

- **Reads deref at the rule that emits them**: `cnt + 1`, `f(cnt)` for an `Int` parameter, and a
  trailing `cnt` all read, and each reads because the rule typing that position asks for a value
  operand (`emit::emit_value_read`). An explicit `Borrow`, a write target and `await_final` preserve
  the place. `Mut(𝑉) <: 𝑉` is not a subtyping
  fact; see [A mutable variable read is an explicit operation](#a-mutable-variable-read-is-an-explicit-operation)
  for why putting it in the relation could not distinguish a read from a place lent along.
  After inlining, no `Mut`-expecting positions remain, so the phase's rewrite is purely structural
  — every surviving `Mut`-typed occurrence is a write target or a read, decided by context.
- **A read derefs the constraint, not the node.** The deref decides what an operand is
  *constrained against*; the operand's own type slot keeps `Mut(𝑉, 𝐷)`, because that stamp is
  how the phase finds the read in the first place. So the parameter a mutable variable was passed to
  holds 𝑉 while the argument node holds the place type, and a later pass comparing the two is
  comparing types at different levels unless it reads through the place itself. `inline`'s
  refinement-entailment check is where that bites: an unwritten mutable variable's value type is still
  its seed's singleton, so a parameter left to inference acquires a refinement — one the
  argument does establish, but of the value it denotes rather than of the place.
- A parameter `Mut(Int)` means `Mut(Int, _)`; the domain instantiates per call site through the
  let-generalization of UDF bindings. A cell loan's domain is a fresh variable rather than
  the cell's commit domain, so one `bump` can serve an induction accumulator and a cell. The
  transaction requirement follows the cell access and not the borrowed parameter's type.

#### A mutable collection's key set varies with the position

`Mut(𝐶, 𝑆)` for a `Map` denotes `𝑆 ⇒ Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉`, the sum sitting in the
codomain. A value of a sum is a domain paired with a map over it, so the history yields a
different pair at each position and the key set varies with the position. This is the
quantifier order `∀s. ∃𝐷`, and it admits exactly the histories a mutable variable has.

Every contribution injects by kind containment: the seed names one key domain, each write
names another, and both are members of `LosslessSubtypesOf(𝐾)`. So the single value type on `Mut`
needs no per-position reconciliation — nothing has to relate a write's domain to the seed's.

**The type does not name the domain at a position, and cannot be made to.** A sum is what a
collection type says when it forgets its domain — the same job `List(𝑇)` does for a length —
so every use opens it to a fresh opaque domain and no sentence relates `𝐷` at two positions.
The proven lookup `m[k]!` and read-your-writes as a type fact both need `𝐷(s⁻) ⊆ 𝐷(s)`, which
has no subject here. Reaching them replaces this type rather than extending it. Reads are the
checked `m[k]`, answering `Option(𝑉)` with no membership proof.

Two forms that would name it are rejected on what they require. A **position-indexed
family**, `Σ (𝐷 : 𝑆 ⇒ LosslessSubtypesOf(𝐾)). ((s: 𝑆) ⇒ 𝐷(s) ⤇ 𝑉)`, needs the witness to range over
functions from positions to domains, so it needs type-level functions and their application.
A **refinement naming the position**, `(s: 𝑆) ⇒ ({𝐾 | present(s)} ⤇ 𝑉)`, needs only machinery
that exists — the Pi binder and a refinement carrying a term — but needs a position term in
scope where the mutable variable is typed, and `with begin():` binds none. The
[transaction handle](#with-t--begin-transaction-handle) is the binder that would supply one.

#### No aliasing: `Mut` values are second-class (downward-only)

A mutable place is borrowed for one call. Its declaration identity determines every write's
target. The discipline:

1. A borrow operand must name a place: `bump(&x)` accepts a mutable declaration or a borrowed
   parameter. A call or an operation yields a value, so lowering refuses `&f(x)` and
   `&(x if c else y)`, and emission refuses a value variable or a path from one. `&s.items`
   lends the selected content of a mutable place. The loan keeps the root history's domain.
   Its index terms are named before inference and evaluated at the call. Unlike a terminal
   map write, a loan requires the selected entry to be present.
2. `Mut` may not appear **inside any composite type** — tuples, records, lists, function codomains
   (so it is never a return type), `Feed` payloads, or another `Mut`.
3. A plain `=` off a mutable **reads** it: `b = a` binds `b` at `a`'s value — a
   snapshot, exactly as any other value position reads a mutable variable. This is not a
   rule but a consequence: `emit_let` reads through an initializer that is a mutable variable, so a
   `Let` cannot bind a mutable variable, so the alias is unrepresentable rather than
   rejected. Writing through the copy (`b += 1`) is then the ordinary
   write-to-a-non-mutable error, which blames the write instead of the binding.
   An `=` binding's annotation states no place type, written or through an alias: lowering
   refuses one (`lower_let_annotation`), whatever the initializer.
   The only mutable variable binders are `MutDecl` (a `:=` introduction) and a
   borrowed `Mut` parameter — both declarations by construction. Pinned
   by `infer::api::debug_assert_no_mut_var_let`.

Emission preserves explicit borrow arguments and refuses an operand that is not a place variable
(rule 1, `emit::emit_borrow`). It refuses a write whose target is not a mutable variable (rule 3). Lowering refuses a
written type with a place type nested in it (`place::visit_places`), and an inferred one needs
resolved types: `check_places` checks the coalesced tree with the same walk as the last step of
each run and reports its errors with coalesce's. It also checks each definition inference checked
alone, so a function no use calls is held to the same rules
([type-inference.md, "Checking a definition alone"](type-inference.md#checking-a-definition-alone)).

The merge law determines the writer restrictions. Feed contributions combine by `++`, and
transactional writes merge by commit time. Both support multiple statically identified writers.
Induction accumulators compile to a single-writer `InductionStore` changelog. Both history kinds
use non-storable references, so their writer sets remain associated with declarations.
Functions with writable parameters must inline at their calls. General recursion with writable
parameters requires a separate compilation rule.

### `Feed` is a CCL type

`Type::History { function: 𝐷 ⤇ 𝑉, history_kind: HistoryKind::Append }` represents a deferred place.
The rules below implement those for place variables in [Values, Places, and
Variables](#values-places-and-variables) for `Mut` and `Feed`, and a feed is a deferred collection
as [Deferred collections](#deferred-collections) describes. `out: Feed(V)` declares it. A function
parameter temporarily borrows it through `&out`. Place types occur only at declarations and borrowed
parameter roots. They never nest in values, return types, other places or stored fields. Ordinary
reads produce values at those positions. One walk, `place::visit_places`, states these positions:
lowering refuses a written type by it, and `check_places` an inferred one.

A borrowed parameter is an ordinary binder of its function: what the function does to it is bound at
its body, as a local variable's is, and the call records it for the place it lends
(`emit::borrowed_arguments`). So a function capturing a borrowed or local place cannot outlive it: a
returned one is refused by the escape check (`InferCtx::escaping_results`), and one handed to a
longer-lived place by the same check or by the clauses the place's function type states. Capture
reaches through tuples, records, nominal wrappers and collections, since the check reads every
function a value holds. A `Mut(V)` or `Feed(V)` type is well-formed only if no function type in `V`
causes `Append`, `Write` or `WriteCell`, so no place is inside a place. `check_no_nested_place`
checks it on resolved types beside the rule that a place type nests in no other type
(`InferError::PlaceValueActsOnPlace`). A write or an append handing a place such a function is
refused at inference (`InferCtx::escaping_results`, `InferError::HandsOutAWriter`), since the
function's effect does not reach a target whose type was formed outside the written variable's
scope. After inference, `check_places` classifies declarations by their storage kind and parameters
by their place type, with regular mutable loans retaining their binding class even when lent a
cell's content. It refuses a `&` reaching a value parameter, an exclusive loan overlapping another
loan or captured access through the callee or argument functions (`exclusive_borrows`), and a
function writing an Mut it captures (`captured_mut_writes`). Loan pairs and captured capabilities
use `Footprint::overlaps_in` to compare regions. The existing SMT scope supplies the types and facts
for their shared symbolic keys. Disjointness holds when the shared indices cannot all be equal. The
call check retains each loan separately because a set of capabilities does not record repeated
loans. `unordered_accesses` refuses two parts of one statement that no rule orders when one writes a
region the other reads or writes (`docs/chl-spec.md`, "Ordering within a statement"). A statement's
parts are the chain of A-normalization's bindings ahead of it, with a compound write's indices among
them, and a part runs after the parts it names. A read binding is shared by the reads of a segment
and may move ahead of a loop (`mut_read`), so the check counts a read at each use: beside the
operands of the part it is an operand of, or within the part whose branch or body holds it. It
compares regions in the same SMT scope as `exclusive_borrows`, with the statement's parts bound, so
indices at keys the scope proves distinct do not conflict. A compute function's latent capabilities
state its captured access. A captured region's key can name a value parameter of that function; its
latent contract binds the parameter's reference, and the call restates it at the actual argument
before checking overlap. Its own place parameters and local places do not enter the latent clause.
`find_latent_capability` checks the functions in a value's type, including nominal payloads, both
for overlapping access and for effects forbidden inside a place's content type. A collection's
capabilities record its construction and do not represent a later access through that value.
Deferred borrows are shared and unordered. A module-local function may capture its module's Feed and
contribute when called from another module. It may also capture its module's transactional state and
write it in a transaction.

After inlining, `channelize::check_definition_scopes` rejects a `<<=` that crosses a loop,
transaction, lambda or conditional branch relative to its Feed declaration. This check precedes
transaction and induction lowering, which accept no nested definitions in statement chains.

A module `param` binding, and a compiler binding transporting one, keep the place their initializer
names rather than reading it (`Expr::binding_a_place`). A run lends it with an explicit `&`. Before
read naming, `place::resolve_borrow_bindings` makes uses name the lent declaration, retaining the
compiler binding for its annotation check. Inlining consumes that binding as it consumes a borrowed
function parameter. Module syntax checking rejects `pub` on Mut
and Feed declarations. A module exports a value read explicitly, `pub values = out`. Exported input
functions may capture and contribute to its private Feed. Qualified collection reads are ordinary
values.
Calls with unresolved effects separate the reads of state that a callback may write through
a capture. Induction variables retain their read segments because captured induction writers
are forbidden. Borrowed parameters whose sequencing domain is still unknown may be transactional.

HTTP exposes `Reqs`, `requests`, and `respond(values)` from the embedded `std::http::serve`
run module. Its private response Feed is registered as a sink separately from the pure CCL tree.
`respond` defines it once with a `Reqs |=> http::Response` data function. The nominal response
type comes from importable `std::http`. No writable place crosses the module boundary as data.

Inlining substitutes borrowed places into named parameters. Channelization gathers each Feed's
contributions at its declaration and substitutes its assembled collection for reads. Its existing
scope rewrites also handle generated collections. `check_unrouted_feeds` rejects unrouted writes,
and no append-history type reaches planning.

#### Value reads share the Mut rule

`Type::read_value_type` returns a Mut's value type with its refinements and a Feed's full
collection type with its dependent binder. It is the identity on ordinary values. Inference uses
it in every value position, including function results. Both internal history kinds remain
invariant in domain and value; a plain collection cannot acquire a write capability through
subtyping or a place annotation.

### `Txn` is a CCL type

`Type::Txn` — the commit-time domain: an anonymous total order issued by the runtime. It is the
domain of transactional histories (`Txn ⤇ 𝑉`), the codomain of the `begin_<site>` oracles, and the
type of a transaction handle. Like a `DataSource` domain, it has no enumerable static extent; its
positions exist only in the tile.

### `LetRec`

```rust
LetRec {
    /// The mutually recursive definition group. Every binding's name is in
    /// scope in every binding's body (and in `body`). Each binding carries
    /// its full type (generated by mut_elim; always concrete).
    bindings: Vec<(TypedBinding, TypedExpr)>,
    /// The continuation, with the group in scope.
    body: Box<TypedExpr>,
}
```

Typing: with `Γ, 𝑏₁ : 𝑇₁, …, 𝑏ₙ : 𝑇ₙ` check each binding body against its declared `𝑇ᵢ` and
synthesize the letrec body as usual. The phase generates the binding types itself (from inferred
loop-source domains and value types), so the post-phase strict `typecheck` validates them directly.

**Well-formedness (causality).** In the reference graph over the group, an edge is *causal* when
the reference is the history argument of a `get_prev_*` call; non-causal references must be
position-non-increasing (they pass the ambient position through, as `balance(𝑡)` does inside the
commit record for time `𝑡`). Every cycle must contain a causal edge — equivalently, the
non-causal-reference subgraph is acyclic. A structural check enforces this; op-conversion treats an
unrecognized non-causal cycle as a compile error rather than attempting fixpoint iteration.

`LetRec` is more general than mutability needs: `while` loops (recursion over a
condition-bounded prefix of `Nat`), recursively-defined collections, and general structural
recursion all target the same node.

Symbolic rendering: `letrec 𝑏₁ = 𝑒₁; …; 𝑏ₙ = 𝑒ₙ in body`.

### Builtins

| Builtin | Type | Meaning |
|---|---|---|
| `get_prev_seq` | `(𝐼 ⤇ 𝑉, 𝐼, 𝑉) ⇒ 𝑉` | history value at its latest position strictly before the given one; the default where it has none |
| `get_prev_txn` | `(𝐼 ⤇ {time: Txn, write: 𝑉}, Txn, 𝑉) ⇒ 𝑉` | write of the latest commit strictly before the given time; default if none |
| `begin_<site>` | `𝐼 ⇒ Txn` | the commit-time oracle for one `with begin():` site — where site `𝑠`'s iteration `𝑟` lands in the global commit order |
| `final_or_default` | `(𝐷 ⤇ 𝑉, 𝑉) ⇒ 𝑉` | final value of a completed stream; the default if the domain is empty. Compiles to `ExtractFinal`. A mutable variable's final value is `final_read`, a different term |
| `final_read` | `(𝐷 ⤇ 𝑉) ⇒ 𝑉` | a mutable variable's value where its writers finish, sampled from the settled store, and its seed where they wrote nothing. `mut_elim` mints it for a loop's trailing read and `transact_phase` for `await_final`; it compiles to `StoreFinalRead`, one per enclosing position for an inner loop's |
| `await_final` | `Mut(𝑉, Txn) ⇒ 𝑉` | the terminal read of a root cell — a surface marker `transact_phase` replaces with a `final_read` over the mutable variable's history binding, which compiles to `StoreFinalRead`. Its domain is the **handle**, not a value. See [`await_final`](#await_final) |

Lowering records each block's structure, and the transaction phase mints one `begin_<site>` per
site. The opaque oracles have pairwise-disjoint ranges and preserve the program's causal
ordering dependencies, an arrival's on every commit whose output was sent before it included
([8.5 Ordering and concurrency](../../../docs/chl-spec.md#85-ordering-and-concurrency)). A source's arrival order alone imposes no order on its transactions
([Ordered loops](../../../docs/chl-spec.md#ordered-loops)). The commit engine realizes the oracles
by allocating a commit time to each transaction it validates ([Every transaction takes a
tick](#every-transaction-takes-a-tick)).

Multi-variable transactions produce one shared record `{time, writes: {𝑘₁: 𝑉₁, …}}` per commit,
and each variable's history reads it through a per-key view — atomicity by construction, since one
record either exists or does not. Each key's write in that record is `` `fired(𝑣) `` where the
transaction writes it and `` `idle `` where it does not, so the per-key view's
``variant_project(`fired)`` keeps exactly the transactions that write the key, and
`get_prev_txn` searches the latest write `≤ t` with no filter, matching its declared
`{time, write}` codomain. Multiple writer sites for one variable merge their commit
streams (ordered by time) before the search — the emitted term is spec-true: each key's history
searches the `⧺`-union of its writing sites' per-key views
``commits_j ≫ (λ 𝑐 → {time: 𝑐.time, write: 𝑐.decision.writes.𝑖 ▷ variant_project(`fired)})``,
shapes the causality check
admits (pointwise maps and unions of causal streams change *what* is read per position, never
*which* positions the accessor consults).

### Tagged sums in a decision, and in a mutable variable

A decision states, for each variable its writer may write and each reply it may send, whether
it does, and the value where it does: the record `{writes: {𝑘: …}, __to_<defer>: …}`, each entry
`` {`fired{𝑉} | `idle} `` ([`writer_decision`](../ccl_utils.rs)). An `` `idle `` entry carries
no value, so nothing can read a write the transaction did not make, and a path that leaves a
variable alone writes nothing to it rather than writing back the value it read.

What builds and reads those sums is the algebra a tagged sum needs, in both directions:

- **Introduction.** A conditional write is a value-`Case` inside the writer lambda, so a
  variant-valued arm has to be a *composable morphism* `param_ty ⇒ Union` — the RHS of a `≫` in
  the fan-out `⧺ᵢ (filter_values(π̂ᵢ) ≫ 𝑒ᵢ)`. That is `variant_wrap(𝑐ᵢ)`, and `lambda_elim`
  elaborates a `VariantCtor` in a lambda to `𝑒ᵢ ≫ variant_wrap(𝑐ᵢ)` to produce it.
- **Elimination.** Reading a write back is ``variant_project(`fired)``, which restricts the
  history to the positions that write it: ``𝑐.decision.writes.𝑖 ▷ variant_project(`fired)``. A
  scrutinee-`Case` in general compiles to the union of tag-restricts
  `⧺ᵢ (𝑑 ≫ variant_project(𝑐ᵢ) ≫ (λ 𝑤ᵢ → 𝑒ᵢ))` — a `≫`-chain, since `𝑑` is the eliminated
  scrutinee morphism and both elements after it are functions of its output.

Both are specified in [design-operators.md](../../interpreter/design-operators.md#tile-operators) (the `VariantWrap` and `VariantProject` rows).

**A variant-valued mutable variable** follows from the same law, and needs nothing specific to
mutable variables. A
mutable variable's seed and its writes are *alternatives at one position*, exactly as a conditional's arms
are, so the mutable variable's value space is their **join**: a `` `none `` seed with `` `some `` writes is
the two-tag sum `` {`none | `some{Int}} `` with the arm that did not occur left empty, and every
emission is built at that declared space rather than at the width of whichever alternative occurred.
``acc := `some(𝑖)`` under a `` `none `` seed, and a conditional write choosing between tags, are both
instances of it.

## Compilation pipeline

```
CHL source
  → parse              (annotations incl. _, Mut(…)/Feed(…)/Txn forms, with begin())
  → lower              (surface CCL: For / MutWrite / Begin / Feed / Defer; Mut/Feed types from annotations;
                        NO mutability classification — every loop is a `For`, intro-vs-write is scope-only)
  → uniquify
  → anf                (A-normalization: every operand position holds an atomic term, and each
                        mutable-variable read is named where it is performed)
  → mut_read           (read segments: adopt A-normalization's read bindings, mint for a
                        value-position `match`'s scrutinee)
  → comprehension      (the surface `Comprehension` node → the cast/λ/▷ encoding; eliminates
                        Comprehension)
  → infer + check      (on the surface-CCL tree; Feed(V) with a rigid ChanDom domain types the defers)
  → mut_read unbind    (substitute the binders mut_read minted back, except where a type spells one;
                        A-normalization's read bindings stay)
  → inline             (UDFs — incl. writers and defer-mediating lambdas — reach their call sites;
                        a `@Materialize` view's binding and calls are kept)
  → materialize::derive (each view's kept parts → hidden cells, its body → a residual over them,
                        and per source cell a maintenance binding; then a second inline)
  → materialize::splice (each write of a materialized view's source cell is preceded by the
                        view's maintenance writes; see "Where the rewrite runs" under Views)
  → transact_phase     (the transactional slice of overwrite elimination, and the three rejection
                        gates ahead of it: strip each `with begin():` site → commit records +
                        Txn histories; runs first so the induction slice never sees a txn loop)
  → mut_elim           (the induction slice: collect mutable state + emit causal LetRec,
                        writer bodies decision-factored; eliminates For / MutWrite)
  → channelize         (append-mutability elimination: route feeds on the LetRec tree; erase ChanDom
                        by substitution; eliminates Feed / Defer)
  → lambda_elim        (the LetRec travels through — bodies point-freed, group intact)
  → typecheck          (strict, no relaxations)
  → plan_loops         (planning/loops.rs: point-free letrec patterns → `Transact`;
                        causality re-checked by the point-free matcher)
  → planning           (stages the `Transact`'s writer sources) → simplify
  → operator_conversion (Transact → engines, dispatched on the domain)
```

**Mutability elimination has two halves, one per merge law** — `mut_elim` discharges *overwrite*
mutability (`:=`/`+=`/`MutWrite`) into a causal `LetRec`, and `channelize` discharges *append*
mutability (`<<`/`Feed`/`Defer`) into the letrec's output channels. Together they are the surface-CCL
→ pure-CCL step, the mutability analog of `lambda_elim` (which eliminates lambdas → point-free CCL).

**One `LetRec` representation travels from `mut_elim` through `channelize` and
`lambda_elim`; `plan_loops` consumes its point-free normal form.** `mut_elim`
emits every binding **decision-factored** — the writer body is an opaque
tuple-param lambda applied to a snapshot (`(get_prev_*(…), 𝑟 ▷ iter) ▷ body`
for induction; the commit-record `decision` for transactions) — so after
`lambda_elim` both domains share one shape, `(snapshot, source) ▷ zip ≫ body`,
and `plan_loops` splits scaffold from body structurally, lifting the body
**verbatim**. A body that reads neither the snapshot nor the loop item is the one exception:
`lambda_elim` point-frees it to `⟨record⟩ ▷ const`, and `simplify`'s const-reduce drops the
snapshot and source in front of it. The `Transact` is born at loop planning and spans only
`plan_loops` → planning → op-conversion.

Inlining runs before `mut_elim`: a UDF that writes a `Mut` parameter or feeds a `Feed` parameter
is beta-reduced to its call site, where `mut_elim` sees its writes and feeds in the scope of the
mutable variables and channels they target. Generators survive inlining because surface-CCL lowering
leaves nothing to lose — a generator body is `For` + `Feed` nodes against an implicit result feed,
substituted wholesale.

**A call in a `with begin():` block joins the block's transaction.** A function that reads or
writes a cell outside a block of its own requires the transaction of that cell's realm. A block's
body supplies that requirement, so inference
refuses a call of it that no block encloses (`InferError::TransactionOutsideBlock`). Lowering
does not decide it: a `:=` to a captured root cell in a function body is a
`MutWrite`, and a block holds call statements. Inlined, the call leaves the callee's body where
the call stood, in a statement, a binding's definition, an operand or a guard's first condition,
as a chain of bindings and statements ending in its value; a function passed to another and
called there leaves a lambda applied where it stands, or projected out of a tuple of arguments.
`transact_phase` first moves each such chain onto the block's spine in evaluation order
(`flatten_begin_bodies`), binding each operand's value as it is reached so it reads what the
variables hold there, reducing an applied lambda to a `let`, turning `a and b` and `a or b` with a
chain in `b` into the guard they are, walking the left operand of one with none there, and
dropping a statement left holding only a value. Two calls of one function leave two copies of its
body binding the same names, so each binding moved out of a chain takes a fresh binder. The block
is then the flat chain of writes, guards and feeds the rest of the phase reads, and a write
reached through a call commits with the block's own. A write still off that chain, in a later
guard's condition, a function value or a comprehension, is refused (`write_off_a_spine`), with
the block's statement or guard reaching it as a secondary label.

Inlining keeps the order these chains are moved in: its read-once rule moves an A-normalization
temp to its one use only when the definiens writes no variable the body reads or writes
(`inline::writes_what_the_body_touches`, read off the two nodes' capabilities), so `stock :=
take(1) + stock` reads `stock` after the call writes it.

### A condition the channel's type cannot state

`channelize` states a conditional feed's positions in its channel's type: the loop's source
restricted by the condition (`refine_source_domain`), or outside a loop the unit refined by it. The
channel's type stands where the channel is bound, on its declaration's spine above the first binding
that reads it (`bind_cluster_at_scope`), so a refinement can read what is in scope there, or what a
`let` after that point binds: a contribution reading such a binder takes a copy of the `let` along,
with its type lifted past the binder. A value a recursive group computes has no such copy, so a
refinement reads none, wherever the group stands. Such values include a mutable variable's value
after the loop that writes it, a block's value, and the source of a loop over a block's values, all
read out of a `letrec` the declaration encloses, and a `let` reading one
(`channelize::recursive_values`).

A feed under a condition reading such a value gates its values instead, as a tap of a recurrence or
a transaction does. Its contribution keeps the source's unrefined domain:

``source ≫ (λ 𝑝 → {𝑐 → `fired(𝑣); true → `idle} ▷ variant_project(`fired))``

Outside a loop, a data lambda lifts one total row over unit and projection filters the resulting
collection: ``(λ () → {𝑐 → `fired(𝑣); true → `idle}) ≫ variant_project(`fired)``.
The projection keeps the positions where
`𝑐` holds, so the channel holds the rows a refinement would give it, and its type, `𝐷 ⤇ 𝑉`, reads
nothing the declaration cannot see (`ccl_utils::gate_values`). The projection stays inside the
step, so loop extraction can bind its source position around a step whose input type depends on
that position. An aggregate condition takes this path too where the fed type is uniform: its
nested collection filters compile as code once, rather than being copied through the channel's
domain types. Other conditions keep the refinement.

Value gating currently accepts only a uniform payload type `𝑉`, independent of the step's binding
and the `let`s ahead of the feed. A dependent payload keeps the refined-source path where the
condition permits it. Under a condition reading a recursive value, `channelize` still refuses
such a feed as not compiled yet (`DeferError::GatedValueReadsItsIteration`), for example
`out << [y for y in ys if y < r]` in a loop over `r`.

### Product cell keys

A cell whose content is a nonempty record or tuple has one storage key for each immediate
component: each field of a record, each position of a tuple. The components share the cell's
commit clock. `product_cells::split` binds the initializer once and seeds each key from its
projection. The store installs all components together. A writer that reads or writes even
one field waits for the entire cell to initialize.

A projection read takes its component's value at the read's position. A whole read
assembles the product from one snapshot. A copy of a read reads the components its uses select, as
the read itself would
([A read requires the parts its uses select](#a-read-requires-the-parts-its-uses-select)). A whole
write evaluates its operand once and contributes all its components at one commit. A write within
one component updates that component's value.

`txn_keys` uses the inferred and written footprint regions to select storage keys. The store
validates only the keys in the proposal's snapshot. Sibling updates therefore have independent
validation and carry forward through each other's commits. Projections beneath the same component
share its key. A cell whose content has an enclosing refinement, or is a dependent tuple, uses the
whole value as its key: its components have no closed types of their own.

Each key's binder records its cell and its component (`Name::for_cell_part`). The key reaches
planning as a history binding of the transaction phase's `LetRec`, through every pass between, and
its binder is what each of those passes carries, as a member's binder carries its home
([modules.md](../../../docs/modules.md#names-carry-their-home)). The transaction phase, planning and
the interpreter read the cell and the component there (`Name::cell_part`), never off the key's
spelling, which only keeps the key's label distinct within its store.

`await_final` observes completion of every writer of the cell. The keys share that completion even
when a consumer selects only one result component. State takeover assembles the components under
the cell's declaration identity and projects the carried value when seeding its keys. See
[Inherit and load](program-evolution.md#inherit-and-load).

### Map entry commits

A transaction can validate and update an entry of a materialized map whose key type is an entry
key. An entry key is plain data, whose runtime value identifies an entry by structural equality: a
primitive, a tuple, a record or a variant of entry keys, or a nominal type whose representation is
one (`entry_accesses::is_entry_key`). A function, an abstract parameter or an unsolved type is not.
This rule concerns runtime values. The checked-lookup key rule (`__LookupKey`) is separate and asks
inference for an `Equatable` instance at the key type. Any other cell, an array included,
validates and commits its whole value at each commit, whatever positions its writers name.

`transact_phase::entry_accesses` plans each map's entry reads and entry writes independently. The
keys come from the block capabilities that also select its storage keys. Projected cell writes
retain their typed paths until the planner runs.

An observation is the pair `(𝑘, (𝑠, 𝑘) ▷ lookup?)` of a key and its binding at the writer's
snapshot `𝑠`. The decision carries each observation in one of two forms:

- An observation the decision evaluates. The key is a literal, a name bound around the block, a
  spine binding of a variable or a literal, or a spine binding the block evaluates on every path
  (`entry_accesses::demanded`). The planner evaluates such a key at the decision at any of its
  occurrences. A computed write on the statement spine binds its index operand once, and the
  assignment and the decision share that binding.
- An observation fed where the block evaluates the key. The writer walk feeds it into a slot of
  the map, as a write feeds an edit slot, under the path of the statement it stands in. The slot's
  observations leave the decision as taps, each `` `fired `` where its path holds and `` `idle ``
  elsewhere. A key computed inside a branch, a key read from another entry (`revenue[old.sku]`)
  and a key built in place (`m[(k, "x")]`) take this form.

Edit slots and observation slots are one mechanism. A slot is a feed the writer walk makes under
the path of the statement it stands in, and the decision collects a slot's feeds as taps rather
than as replies. An edit slot's taps form the root's `PlaceWrites` packet; an observation slot's
taps form the map's tuple in `entry_accesses`. A loop in the block feeds an edit slot one
collection-valued tap, its history's edits over the loop's positions
([A loop in a transaction](#a-loop-in-a-transaction)). An observation slot carries a lookup in a
loop in the same way. Each position contributes the observation where the lookup runs.
A nested loop contributes a collection per outer position. The store decodes the positions
in order at each level. A projected key from another map is a valid observation key when
the witness kind states a lossless inclusion into the observed map's key type.

The walk can feed an observation wherever the block evaluates its key on every path through
that statement. The lookup itself can supply the key in a write, a feed, the first guard of a
statement `if` or a `let` whose body demands the binding. A demanded `let` can also supply the
key directly. In that case one observation per map covers every lookup by that immutable name
in its scope, including a lookup used only in one arm. A read after an edit can return a
different value but still depends on the same entry at the original snapshot.

A decision field evaluates its operands wherever the decision exists. Feeding an observation
outside the path that demands its key could evaluate a partial key (`10 // d`) where the block
does not. Each slot names the lookups and writes it must reach. A slot that misses one is
dropped, and its map keeps whole-map validation.

Two kinds of lookup need no slot of their own (`WriterWalk::drop_lookups_in`,
`WriterWalk::drop_lookups_observed`):

- A lookup in a `let` binding that no term of the rest reads. The decision does not depend on
  its result. The checked read that lowering binds beside a write through `m[𝑘]!` is such a
  binding: the write's types read it, and no term does.
- A lookup in a later guard of a statement `Case` whose observer slot and key term equal those of
  a lookup the first guard observes. `match m[𝑘]` tests each arm against one scrutinee, so the
  later guards read the binding the first guard's observation records.

The block's selections ([A read requires the parts its uses
select](#a-read-requires-the-parts-its-uses-select)) name each lookup's key. A function
returning a map uses its result whole when checked alone. Inlining can expose an entry
selection by the caller. At a direct map mention inside a transaction, the inlined program
can replace a whole read by a read at an unspecified key if every use selects an entry.
An alias used whole, a copy named in a type outside a membership test, or a discarded copy
still reads the whole map. The decision finds the actual keys at the selecting lookups.

The selection changes no term, key evaluation or effect. A conditional lookup stays under its
guard, and a transaction that aborts publishes neither its effects nor its observations. A
point delivery shares the immutable root. Entry validation still requires a separate proof
that every observed key reaches the decision on exactly the paths that need it.

A written read is independent of the body, even where both read the same map. Inference
unions them, losing this distinction. Before inference the compiler records the cells a
written clause can read. A read of such a cell retains its original region across inlining
and body replacement. An unresolved reference or unrestricted read protects all possible
targets. This conservative rule can retain whole reads at unrelated calls on the same cell.

Moving a binding onto the statement spine can give it a fresh name. To find accesses that
flattening dropped, the transaction phase compares the original capabilities with the flattened
capabilities under the original names. A read at a renamed key survives this comparison. An
additional access declared by a call beyond those in its body remains in the block's footprint.

#### Validation is sound when every dependency is observed

A commit validates a map with a read plan by its observed entries alone. The commit is serializable
when the observations of each map include every entry whose snapshot binding the decision depends
on. Every lookup that reaches the decision either has an observation in the plan or leaves its map
without a read plan. A decision that reads a map whole has no read plan for it.

A write needs no observation of its own when it reaches the store as an entry edit. The edits of a
projected root (`m[𝑘] := 𝑣`) are blind writes: their keys and values depend only on the decision's
observed reads, and a commit applies them over whatever the entries hold. So a guarded write of a
projected root has no write plan, and its map keeps its read plan. A write planned as a whole
replacement is different. The writer diffs the replacement against the snapshot at the planned
candidates and commits only the entries that differ. It observes every candidate of a fired map,
including those a branch that did not fire would have written, so an unchanged candidate that a
concurrent commit changed makes the attempt stale. A literal key and a computed key on the
statement spine are planned as candidates.

A loop's entry assignments are blind edits as well, and need no observation. A loop that reads a
cell it writes folds the cell as an accumulator, whose seed is the whole snapshot, so the cell has
no read plan and keeps whole-cell validation.

`EntryAccesses::from_value` in `src/interpreter/commit_operator.rs` decodes the observations and
skips each `` `idle `` tap. `EntryAccesses::project` adds the candidates of each fired map, and
`CommitEngine::attempt_static` checks the observed entries of each map changed since the snapshot.

Validation and delivery are separate. A read plan validates a map by its observed entries whatever
else the block does to it. The writer delivers the snapshot of a projected root as a shared root
unless the block writes the root whole, or reads it back and its entries are collections. The block
reads a root back where a read follows a write on some path through the block
(`mut_elim::read_back`). A lambda's parameter domain and a cast's target evaluate their
predicates. A group key in such a predicate sees the writes that precede the grouping. The same
predicate in a result type records the result's domain and adds no read. A write in one branch
of a `Case` precedes the statements after the `Case`, and no statement in another branch. A root
written whole has its whole value inside the decision beside the value built from the snapshot,
which a shared root cannot meet
([design-operators.md](../../interpreter/design-operators.md#ready-transaction-decisions)).
`a_whole_write_in_one_branch_beside_entry_accesses_in_the_other` and
`unwrap_or_on_an_entry_of_a_map_of_maps` check the two cases. A root with collection entries that
the block reads back only by keyed lookups is not read back: each lookup resolves through the edits
([A keyed read after an edit](#a-keyed-read-after-an-edit)).

#### A keyed read after an edit

A keyed lookup of a projected root after the block edits the root reads the snapshot's entry at the
looked-up key and the edits before the lookup, and no other entry. The writer walk applies this to
a root whose entries are collections and whose every read is a keyed lookup `(𝑚, 𝑥) ▷ lookup?`, of
the root or of a copy `let 𝑐 = 𝑚`, outside any loop, lambda, aggregate or cast in the block
(`mut_elim::keyed_read_back`). A copy must be bound on a statement spine the writer walks.
A copy inside an operand of a write can read the edited map in an inlined helper. The walk
does not record the preceding edits at such a binding, so the map keeps its whole value.

A root eligible for keyed read-back holds no whole value inside the block. The writer delivers
it as a shared root, and a lookup after edits `𝑒₁, …, 𝑒ₙ` reads

```
let p₀ = (s, x) ▷ lookup?
in let p₁ = Case[{f₁ → e₁.index == x; true → false} → a₁(p₀); true → p₀]
in …
```

`𝑠` is the snapshot, `𝑓ᵢ` the path edit `𝑖` fires on and `𝑒ᵢ` its edit record, as its tap holds
them where the lookup stands (`WriterWalk::overlay_lookup`). `𝑎ᵢ` applies the edit to the entry:
`some(𝑣)` for a replacement, `none` for a removal, and `some` of the entry with the edit's remaining
path applied for an edit into the entry. An edit into an entry rebuilds that entry, so the work is
proportional to the entries the block touches. A lookup of a copy resolves through the edits that
preceded the copy. An edit in one branch of a `Case` precedes the lookups after the `Case`, and none
in another branch. The walk binds each resolved lookup once, and a later lookup of the same entry
through the same copy reads that binding, so a `match` arm reads the value its guard tested.

The decision depends on the snapshot only at the looked-up key, and on the edits' operands, which
depend only on the decision's other reads. The block observes each looked-up key at the snapshot
like any other lookup ([Map entry commits](#map-entry-commits)). Where the key equals a written key,
the result does not depend on the snapshot's entry, and the observation over-approximates. Where it
differs from every written key, the result is the snapshot's entry, which the observation covers.
So validation stays sound: a concurrent commit that changes a looked-up entry makes the attempt
stale, and write skew through a lookup after an edit is refused
(`entry_commits_refuse_write_skew_through_a_lookup_after_an_edit`).

A refinement that reads the root or a copy of it after an edit states a fact of the snapshot about
a value the block no longer holds. The walk drops every such refinement from the statement's types
(`subst::forget_reads_in_types`).

The resolution reads the edits' taps, which already leave every branch, rather than binding each
written entry as a local for later lookups to read. A local per written entry would still need the
comparison of each lookup's key with each written key, since a lookup's key is known only where the
lookup stands.

A root with scalar entries keeps the path above it. Its shared root takes the edits as a level and
answers a lookup at a point, so resolving the lookup would only add a `Case` per edit to the
decision. A lookup after a loop's edits is not resolved this way
([Reading a loop's own edits](#reading-a-loops-own-edits-planned)).
`a_keyed_lookup_after_an_edit_resolves_through_the_edit` checks the results and the plans.

For a write such as `m[i].count := n`, the transaction walk keeps the typed place
and emits the evaluated index, the field name and the new count. Each assignment
has its own branch guard. The checked writer pairs these assignments with the
snapshot in a `PlaceWrites` expression. After planning, executable lowering keeps
only the assignments in that slot. The store supplies their base at commit. A
whole read still validates the entire cell. Entry observations travel separately.
The writer composes fired assignments in source order. A later replacement
supersedes earlier changes below it. When a later statement reads the written
variable, the body computes its local value from the same bound operands. The proposal
still carries each assignment that fired, including a write of the existing value.

An entry removal `m.remove(k)` is an assignment whose leaf is `(remove: unit)` where a write's
is `(replace: 𝑣)`. The store decodes it as `Change::Remove` at the entry
(`Change::from_write`), so it commits a per-entry edit, and its footprint is the entry, as
`m[k] := 𝑣`'s is. A removal of an absent entry changes nothing. A later assignment to the same
entry in one transaction replaces the removal.

The decision carries the observations in its `entry_accesses` field. Each retry evaluates the
decision against its own snapshot and carries that attempt's observations into the proposal.
Whole-map accesses use whole-map validation.

The store checks the last write tick of each observed entry against the attempt's snapshot.
A later assignment, removal or whole-map replacement invalidates the read, even when the value
is unchanged. A whole-map replacement also covers absent entries. Only executed writes advance
entry versions.

The changelog records each nested change at its commit tick. A whole-map write records
a replacement. Snapshot reads fold the entry edits over the seed or the latest replacement.
Completion and reload still use the cell's whole value. See
[One changelog per key](../../interpreter/design-operators.md#one-changelog-per-key).

### A loop in a transaction

A `for` loop in a `with begin():` block is an induction loop over the transaction's own value of
each cell it writes ([Converting a cell to a Mut](#converting-a-cell-to-a-mut)). The block's
decision holds the loop's recurrence, and the block commits once.

Lowering gives the loop the accumulators of a loop outside a transaction: every outer name the body
writes, root cells included (`lower_tx_loop`, `LoweringContext::with_root_cells`). A loop in a
function that the block calls is lowered the same way, so after inlining it is a loop in the block
whether it writes a cell the function names or a borrowed parameter. `transact_phase` builds the
block's writer with `mut_elim`'s `WriterWalk` ([Loop-body bindings](#loop-body-bindings)), whose
`For` arm folds the loop into a recurrence nested in the decision (`fold_with_edit_slots`). The
recurrence is seeded with each accumulator's value at the loop: the snapshot with the block's
earlier writes applied. Iterations run in the source's key order, each reading the previous
iteration's value through `get_prev_seq`. The statements after the loop read its `final_read`. A
loop inside that loop folds the same way, one level further in.

The seed of each accumulator is a binding of the block's writer (`WriterWalk::bind_inner_seeds`).
Letrec recognition restates a nested `Transact`'s seed onto the enclosing position only where it is
a projection of the writer's parameter, a filter, a zip or a constant (`onto_enclosing` in
`planning/loops.rs`). An unbound seed stands under the inner writer's parameter, and `lambda_elim`
makes it a morphism of that parameter. A merge after a `match` that writes the map in both arms is
such a seed (`a_loop_after_a_match_writing_its_map_in_both_arms`), and so is an earlier loop's
`final_read` under an `if` (`two_loops_under_ifs_edit_one_map`), both in
`tests/it/compilation_pipeline/transactions.rs`.

An entry assignment in the loop to a cell with entry commits is not an accumulator write. It is an
edit, as on the block's spine ([Map entry commits](#map-entry-commits)): the loop's history holds
one per position as a tap, and the decision's `PlaceWrites` slot for the cell takes the tap's
collection. For `m: Cell(Map(String, Int))` and the block `for k in ["a", "b", "c"]: m[k] := 1`,
the decision is

```
λ __txp →
  letrec __hist = λ __pos → (__pos ▷ ["a", "b", "c"])
      ▷ (λ __p → (writes: unit, __to___edit_0: (index: __p.0, edit: (replace: 1)) ▷ variant_wrap(`fired)))
  in let __inner_tap = λ __pos → __pos ▷ __hist.__to___edit_0 ▷ variant_project(`fired)
  in (writes: (m: (unit, (__inner_tap ▷ variant_wrap(`fired))) ▷ place_writes))
```

The loop has no accumulator, so `__hist` reads no earlier position and is a map over the loop's
positions rather than a recurrence. A loop that also writes an accumulator folds into a nested
`Transact` under the writer's parameter `P` (`recover_writer`), and its history carries the edits
beside the accumulators' writes. The block reads nothing of `m`, so the writer takes no snapshot of
it (`unit` stands in `place_writes`), and its footprint is `[]⇒[m]`.

An abort guards the loop's writes and feeds as it guards the
block's other writes: where the block raises, the decision's `writes` and taps are `` `idle ``.

A feed in the loop rides the decision as a tap holding one collection per transaction, with a
collection level per loop around the feed. The channel uncurries those levels into its key beside
the transaction's item (`HoistedFeed::levels`), as a feed under nested loops outside a transaction
is keyed by the tuple of the loops' positions.

A loop's source may read the block's snapshot: the keys or values of a map cell, or of an entry
of one (`for k in keys(g)` in the `some(g)` arm of `match groups[7]`). The nested writer's item
type then states its keys as a witness of the source, `σ₁(𝑝.0.0)`, where `𝑝` pairs the
enclosing writer's parameter with the loop's position. Loop planning curries the source into one
collection per enclosing value and rewrites each projection of `𝑝` in every term the item type
holds, the witness's sum included (`subst::rewrite_pairing_projections`). An edit names its entry
by a value of the map's key type, so an index of a narrower type, such as the loop's key, is typed
at the key type in the edit (`WriterWalk::feed_edit`).
`a_loop_in_a_block_over_the_members_of_a_cell` checks the shapes.

**Footprint and commit.** The slot of a cell a loop assigns holds the spine's edits and each loop's
edit collection in source order. `Change::from_edits` decodes a collection in position order, a
nested loop's collection beneath its position, and `Change::from_write` composes the edits into one
per-entry `Change` at the commit tick. A key written twice keeps the later edit.
When the loop iterates a sum or a domain projected from one, each edit or observation collection
binds its own witness of the same kind (`box_over_source`). The decision can then state its type
outside the scope of the loop source.

A loop's assignment that replaces or removes one entry reads nothing of the map, so validation does
not observe its key. Its edit applies to the entry as it stands at the commit, and two blocks whose
loops write disjoint entries of one map both commit from one snapshot. A cell whose entries the
block only assigns this way, reading none of it, is not in the writer's read keys at all
(`mut_elim::entry_assigned_roots`, `txn_keys`). Where the block also reads the cell outside the
loop, the decision's read plan observes the entries those reads name, and the loop's edits add no
observation ([Map entry commits](#map-entry-commits)).

A cell a loop writes keeps a whole-value commit, with the loop folding it as an accumulator, where:

- a loop that writes it also reads it, iterates it, or aggregates it, since each iteration reads the
  earlier iterations' writes;
- a statement after the loop reads it, since the edits give the cell no value inside the block;
- the loop writes it whole.

An assignment through an entry into what it holds, `m[k]!.count := 𝑛` or `m[k]!.remove(𝑥)`, reads
the entry. Where a loop makes one, the writer leaves the cell's entry accesses unplanned and
validates the whole cell (`Captures::writes`), and the cell stays in the writer's read keys. Such
an assignment needs a proof that the key is present in the map. A `match m[k]` in the loop's body
gives one in its `some` arm, and the `match` reads the cell, so the cell keeps the whole-value
commit by the first rule above. Lowering binds the checked read `m[k]!` beside the assignment
(`lower::exprs::lower_place_write`), and the transaction phase flattens a loop's body onto a spine
of its own, as it flattens a `match` arm (`hoist_onto_spine`), so the read and the assignment are
statements of that spine.

### Entry reads in a loop

An inner writer takes the enclosing writer's pending lookup occurrences. Its history carries
a tap for each lookup the walk reaches. Projecting the fired positions gives a collection of
observations, which the enclosing writer feeds into the same slot. Only the transaction writer
collects the observations in `entry_accesses`. A missed occurrence at any depth leaves its
map under whole-map validation. An empty loop contributes no observations.

### Reading a loop's own edits [Planned]

A loop that looks up entries of a cell it also writes (`match index[i]`, then `index[i]![c] := ()`
or `index.remove(i)`) folds the cell as an accumulator: each iteration reads the map that the
earlier iterations' writes produced. The cell keeps whole-cell validation and is delivered as a
level, so the block costs work proportional to the cell per attempt
(`pin_a_loop_that_reads_and_writes_entries_plans_no_entry_accesses`).

The planned form keeps the cell as a projected root inside the loop:

- **Edits.** Every assignment in the loop is an edit fed into the root's edit slot, as a loop that
  only assigns entries is today. The loop carries no accumulator for the cell.
- **Reads.** A lookup `index[𝑘]` at position `𝑝` reads the latest edit at `𝑘` that a position
  before `𝑝`, or the spine before the loop, made, and otherwise the snapshot's binding at `𝑘`. That
  is a keyed fold over the loop's edit history up to `𝑝`, whose cost is the number of iterations,
  not the size of the cell.
- **Observations.** Each position's lookup feeds `(𝑘, (𝑠, 𝑘) ▷ lookup?)` into an observation slot
  of the loop's history, under the path of the statement it stands in, so the slot holds one
  collection of taps per loop, a data-dependent set of keys. `EntryAccesses::from_value` decodes
  it in position order, as `Change::from_edits` decodes a loop's edits. A lookup that an earlier
  position's edit answers depends on no snapshot entry; observing it as well over-approximates.

The soundness invariant is unchanged: every snapshot entry the decision depends on is observed, and
every edit is blind. Two parts are missing: the operator that answers a lookup through the loop's
earlier edits, and a fold that does not carry the cell as an accumulator when the loop reads it.

### How many commit stores a program has

**One per set of mutable variables a transaction relates** — not one per program, and
not one per mutable variable. `transact_phase::partition_keys` computes the partition; each part
becomes its own `LetRec`, its own `Transact{domain: Txn}`, and its own `CommitOperator`. The
induction path partitions the same way: `mut_elim::transform_loop` emits one letrec per loop.

A transaction is what forces mutable variables together, for two reasons that coincide on its
footprint, which its block's body's type states
([type-inference.md, "Transaction footprints"](type-inference.md#transaction-footprints)). The
store is not a user-facing concept: the
[CHL spec's ordering model](../../../docs/chl-spec.md#85-ordering-and-concurrency) says only that
two transactions are ordered when they mention a mutable variable in common, and that transactions
sharing no variable are unordered. The partition is how that is realized — a program never has to
reason about it.

- **Atomicity.** A transaction produces one commit record, whether or not it writes, so every key it
  *writes* advances at one tick, and every key it *reads* is read at that tick's snapshot.
  `{reads ∪ writes}` is therefore one store — which is why the `limit` a guard consults is
  in the same store as the `total` it guards, though nothing writes `limit`, and why two
  variables a transaction only reads share a store.

Nothing else forces sharing. Two consequences are observable:

- **Completion.** A store reports terminal only once all of its writers have drained, a site that
  only reads among them. So a finite mutable variable's trailing read settles even while an
  unrelated mutable variable has a live-source writer
  (`a_finite_mut_var_completes_despite_a_live_unrelated_writer`).
- **Commit clocks.** Unrelated mutable variables share no commit order, so nothing imposes an
  interleaving between transactions that never interact.

A mutable variable **no transaction mentions** is not a key of any store. Nothing can advance it or
read it at a snapshot, so its `await_final` resolves to its seed (`resolve_writer_free_awaits`). A
variable some transaction only reads is a key of that transaction's store: nothing writes it, so its
history holds its seed at every tick.

**Placement.** `plan_store` plans each store (its keys' history bindings, its writers'
commit records, its taps) and `splice_stores` places them in one spine walk. A store's
letrec sits below everything its bindings need — a writer's iteration source, chiefly —
and above everything that reads its keys. Each spine statement gets a **level**: 0 if it
reads no store, else one past the last store it reads, transitively through statements
already carried. Level 0 keeps its place above every letrec; the rest ride inside the
store they read. A statement cannot read two stores at once, which is what makes the
level well-defined — reading two mutable variables together is a transaction, and the partition put
those keys in one store so the read has one snapshot to come from.

"Reads a store" means *names anything that store's body binds*: a key, a history binding, or a
**defer fed inside the store**, a feed inside a transaction whose tap the store's body binds. The
defer has no fallback: a key left above the letrec would still find its seed introduction, whereas a
defer fed only inside the store exists nowhere else. That is also why an effect statement counts for
the transitive step — it binds no name, but it contributes to one. A carried statement also provides
the mutable variables it writes: a loop that reads a block's value is carried into the block's
store, and a statement after it reading the loop's accumulator stays after it, inside the store,
rather than reading the accumulator's seed above the letrec.

The folded cross-domain induction loops (`CrossDomain`) get a level of their own, by the
same rule. Outermost is the usual answer and what the invariant demands — an accumulator a
commit decision reads must be bound outside any store that reads it, and outermost
satisfies that for all of them at once (`a_cross_domain_read_coexists_with_a_second_store`).
But the group can itself depend on a store, through an [`await_final`](#await_final), so
`cross_level` puts it inside the innermost store it *reads*. The two demands never
conflict, because an awaited variable's writers all precede the await while a store reading
the accumulator commits after the accumulator's loop
(`a_cross_domain_accumulator_depending_on_an_await_nests_inside_that_store` pins the
induction `Transact` landing *between* two commit stores).

**One post-condition covers all of it.** The level assignment, the cross-domain level, and
the store nesting order are three separate arguments that a reference stays in scope, none
of them enforced by the shapes being built — so `splice_stores` release-asserts the thing
they are all arguments *for*: the placed tree may not have gained a free name. An escape
survives the strict typecheck and would surface much later as an unrecognised variable in
op-conversion.

Both paths close a group through one shared routine, `mut_elim::close_recurrence_group`
— trailing reads, then feed hoists, then the causality assert, then the `LetRec`. The two
differ in how they *find* their bindings and where the group is spliced, not in how a group
is closed.

### mut_elim: eliminating overwrite mutability

Input: a typed, inlined, surface-CCL tree. Output: pure CCL (`let`/`letrec` algebra) with every
`For`/`MutWrite`/`Begin`/`Feed`/`Defer` eliminated (feeds routed here, then discharged by `channelize`). It:

0. **Normalizes to the flat-spine invariant** (`flatten_spine`). Inlining a writer that borrows
   its parameter splices its body at the call site, which can bury a mutable write off the statement
   spine: under another `ExprStmt` (`bump2(cnt)` with a two-write body), inside a `Let` bound to a
   value (`y = bump(cnt)`), in a `Let`-headed effect (a bare `bump(cnt)` whose body has a leading
   `let`), or in terminal/value position (a trailing `cnt += 1`). Whether an expression writes is
   read off its capabilities, so a write counts wherever the body holds it: past a leading `let`,
   in a nested binding's definiens (a writer calling another writer), under a mutable variable the
   body declares, in a statement `if` or `for`. A write to a variable the expression declares
   itself is its own and counts for nothing outside it. Commuting conversions lift every writer
   body's leading statements, intermediate `let`s and declarations onto the spine so the write lands
   as a direct `ExprStmt` effect, and a pure `Let` subplan is untouched; a value-position write
   terminalizes to `ExprStmt(MutWrite, unit)` (its mutable variable's final state is unobserved, so
   its value is `unit`). A slot evaluated before its node that A-normalization leaves unnamed (a
   mutable variable's initial value, a loop's source, a write's or feed's value, a `Case`'s
   scrutinee or first guard) is bound ahead of the node when it writes, and its writes lift from
   there. A writer in an operand never arises: inlining keeps a definiens that writes a variable
   it does not declare bound where A-normalization put it (`writes_a_variable_bound_outside`).
   Inside a for-loop body a `Feed` counts as a write does, because the loop's chain reads each feed
   as a tap on its path: a function that feeds and returns a value, inlined into a binding
   (`y = f(i)`), has its feed lifted onto the body's spine. Outside a loop, `channelize` collects a
   feed wherever it sits. A write left off a spine after normalization is a compiler bug, and the
   phase panics on it (`assert_writes_on_spines`), so downstream collection and read-your-writes
   rewriting see only on-spine writes, and only on-spine feeds in a loop body.
1. **Collects** the `Mut` introductions and each variable's writing sites (loops, `with begin():`
   blocks — post-inline, so writes through `Mut` parameters have landed), and each feed's sites.
2. **Resolves domains**: an induction variable takes its writing loop's source domain; a `Txn`
   variable takes `Txn`.
3. **Builds bindings**: per induction variable, the direct recurrence (in-context reads replaced by
   `get_prev_seq` / read-your-writes shadows); per `with begin():` site, a commit-record binding
   over the site's loop domain; per `Txn` variable, the history
   `λ 𝑡 → get_prev_txn(view, 𝑡, init)` over the (merged, per-key-viewed) commit streams.
4. **Routes feeds**: each channel becomes a letrec-body output, unioned (`++`) across sites. A
   feed outside a `with begin():` block is a function over its contributing loop's domain. A feed
   inside one reads its value off the commit record (a per-commit tap), keyed by the item the
   transaction ran for, so its domain is its site's source domain ([Replies ride their
   transaction](#replies-ride-their-transaction)). A feed under nested loops is keyed by the
   tuple of every enclosing loop's position. An inner loop that writes nothing outside it is not
   a recurrence: each of its feeds is a tap of the enclosing loop's decision, one collection per
   enclosing position in the form a nested comprehension lowers to. A tap holds a collection
   level per loop around its feed, which `mut_elim` counts as it builds the tap; the hoist
   uncurries those levels into the tuple key and feeds each value through a loop over the
   result, `for x in tap: defer << x`, so a `Feed` appends one element wherever it stands. A
   channel the loop body declares belongs to one iteration, so its feeds are not routed: its
   binding in the writer body becomes `let 𝑐₀ = Defer in feed(𝑐₀, 𝑣); 𝑐₀`, the value closed
   over the bindings it reads (`iteration_channel`). A feed under a condition of its own is
   gated, `{𝑝 → feed(𝑐₀, 𝑣); true → ()}`, which `channelize` lifts over a `{Unit | 𝑝}` driver.
   An inner loop's tap is the channel's whole value, `𝑐₀ <<= 𝑡`, its domain restricted by the
   condition the inner loop runs under. An iteration feeds such a channel from one place
   (`check_iteration_channel_feeds`): two would union two collections that vary with the
   iteration, which the compiler does not build yet. `lambda_elim` eliminates the channel's one-binding
   group as the `let` it is, since its type can name the enclosing parameter. A recurrence's tap
   whose rows read its loop's variable is keyed by the loop's position: the tap's history is a
   data function whose value reads the position, with the variable read as its source there
   (`type-inference.md`, "A history's value may depend on its position").
5. **Routes loops and rewrites reads**: a `For` whose body writes a `Mut` variable bound outside it is
   an accumulator recurrence (built in step 3); **any other `For` is rebuilt as its map shape** —
   `λ position → (position ▷ iter) ▷ (λ target → body)`, with feeds/yields already routed in
   step 4 — so a generator
   or bare side-effect loop needs no letrec at all. Trailing induction reads →
   `final_read(history)`.

Stateless programs never build a letrec — the phase degenerates to plain feed routing.

#### Loop-body bindings

One walk builds every writer body: `mut_elim`'s `WriterWalk`, for a mutation loop
(`fold_induction_loop`) and for a `with begin():` block (`transact_phase::build_writer`). It threads
a read-your-writes environment, and a binding the body introduces stays a binding in the writer
body. Inlining a binding into that environment copies its value into every read, so the chain
`aₖ = aₖ₋₁ + aₖ₋₁` costs a factor of two per binding and the writer body is exponential in the
body's length. The same holds for a write's value, which the next write may read twice
(`x := x + x`), for the initial value of a variable the body declares, and for the value an `if`
merges for a variable, which the next `if` reads in each of its arms: the walk binds each to a
fresh binder and the environment holds a read of it.

The walk keeps a transparent binding when every name its type reads after refinement erasure
is bound by a binding the walk keeps in scope (`keeps_under`). A value leaving the scope takes
those bindings with it. A refinement of the value may read the writer's snapshot because
erasure drops it before lambda elimination. A collection domain and its witness candidates
retain their dependencies. Both `n = string::parse_int(line).unwrap_or(0)` and
`n = m[k].unwrap_or(0)` on a cell are evaluated once.
`a_binding_refined_by_an_earlier_binding_is_evaluated_once` and
`a_binding_refined_by_a_snapshot_is_evaluated_once` in
`tests/it/compilation_pipeline/transactions.rs` check the two cases.

A statement-`if` walks each branch from the environment it meets, then merges every variable a
branch changed into `Case[𝑔ᵢ → 𝑣ᵢ; …; true → 𝑣]` over the branch guards, where `𝑣` is the value
before the `if`. A branch's own bindings stay apart from the block's, because binding them around
the decision would evaluate them on rows that never take the branch. Each value leaving the branch
takes the ones it reads with it (`close_over`): a written value the merge reads, a feed, and a
commit path. A binding the value reads once is substituted for the read, unless the read is in a
binding of an inner loop's history, such as the loop's seed (`read_by_a_recurrence`).

The environment holds one term for each variable. A merge or a write's root places a copy of that
term in the tree, and each copy renames the names the term binds (`placed_copy`), since every binder
is bound in one place
([Every binder is bound in one place](type-inference.md#every-binder-is-bound-in-one-place)). An
entry write in one arm of a `match` binds `__place`, and the merge after the `match` and a later
write each place a copy of it
(`a_written_entry_merged_after_a_match_is_read_by_a_later_write` in
`tests/it/compilation_pipeline/transactions.rs`).

A `match` arm binds its payload once at the head of the arm,
``let 𝑥 = scrut ▷ variant_project(`𝑡)``, and the walk keeps that binding as it keeps any other of
the arm (`ccl_utils::tag_case_to_guard_case`). The values leaving the arm take it
with them, so the projection is evaluated once per arm rather than once per read of `𝑥`. A tag
test guard stays in place and reads the scrutinee itself, for the reason given below.
`a_match_arm_binds_its_payload_once` in `tests/it/compilation_pipeline/transactions.rs` checks that
the decision projects the payload in one place.

Every merge of an `if` reads its guards: each variable's `Case`, each commit path and each slot of
`__merge` holds them, and an `if` inside a branch holds the outer branch's arm predicate in each of
its own merges. The walk binds each guard once before the branches (`bind_guard`), so those copies
are reads of one binder and the decision grows with the variables a branch changes rather than with
their product with the guards' size. Binding evaluates the guard wherever the `if` is reached, as
the merges' union of restricts already does. A guard that tests a tag (`variant_is`) stays in
place, because a checked read in the arm is typed by that test, which proves the key present. A
guard that binds a name stays in place too.

A guard bound inside a branch leaves the branch with the values that read it. A value that reads
the binder once is not substituted for it where that read is a guard before a `Case`'s last
branch (`read_by_a_guard_before_the_last`), because `lambda_elim` reads such a guard again in each
later branch's restrict. `a_nested_guarded_write_evaluates_each_guard_once` in
`tests/it/compilation_pipeline/nested_loops.rs` checks that a write under `𝑑` nested `if`s
evaluates `𝑑` comparisons.

Where two values leaving one branch read the same binding, each would take its own copy: an inner
loop in a branch would run once per variable it writes, and a value written and fed would be
evaluated twice. The walk then merges the `if` into one value instead
(`WriterWalk::merge_as_tuple`): `__merge = Case[𝑔ᵢ → (𝑣ᵢ₁, …, 𝑣ᵢₙ, 𝑟ᵢ, 𝑡ᵢ₁, …)]`, with the value a
`let`-bound `if` ends in as one more slot. `𝑣ᵢⱼ` is what branch `𝑖` leaves the `𝑗`-th changed
variable holding, and `𝑟ᵢ` is the path within the branch on which it commits. `𝑡ᵢₖ` is the `𝑘`-th
feed's tap: `` `fired(𝑤) `` in the branch that makes the feed, gated by the feed's own condition
within the branch, and `` `idle `` in the others, which hold no value of the fed type. Each arm's
tuple takes the branch's bindings once, and each variable, the commit gate and the bound value read
their slot. A feed into a feed the block declares stays in that feed's binding, and a feed whose
tap type names a binding of the branch cannot be stated outside it, so both take their own copies.

The slot is the feed's tap from then on (`FeedSite::tap`). The tap is `` `fired `` exactly where
the feed fires, so the levels above carry the slot as it stands, and an enclosing arm's predicate
gates it as ``Case[π̂ → 𝑡; true → `idle]`` where the enclosing `if` merges one variable at a time.
The feed's value and path are reads of the slot, ``variant_project(`fired)`` and
``variant_is(`fired)``, for the rules that read them: a lookup resolved through an edit
(`overlay_lookup`) and a block that commits only on a tag (`commit_only_on`). The decision never
rebuilds a tap from its value and path, so no `Bool` beside a tap repeats its tag, and the decision
constructs each tap once, where its feed is fed. A variable held as its tap (`held_as_taps`) is
`` `fired `` exactly on the paths that write it, and the decision writes the tap as it stands.
Each merge checks the tag against the writes of each branch in debug builds. A branch that
inherits a tap passes it through unchanged. When the transaction commits only on a tag,
`commit_only_on` gates the held taps as well as the other writes' paths.

A merge carries a commit path only for a variable whose commit it can change. A projected root's
writes are its edits, each with its own tap, so the walk records no path for one. A variable
already written on every path the `if` is reached on commits there whatever a branch does, and its
branches' paths are dropped. `a_feed_under_nested_ifs_leaves_each_level_as_its_tap` in
`tests/it/compilation_pipeline/transactions.rs` checks that a merge holds no `Bool` and that the
decision constructs one `` `fired `` per feed and write at any depth.

A variable's merged value, in a `Case` or in a slot of `__merge`, is typed at the variable's value
type, the `𝑉` of its `Mut(𝑉, 𝐷)` binder, refinements included. The write set and the snapshot slots
of the writer's parameter are typed at it too. The join of the arms' own types drops a refinement
that holds of every value the variable takes (`joined_ty`), which the write set states.

#### Reading a cell after a write in the block

The walk's environment maps each name it resolves to what the name holds where the walk stands, and
a statement after a write reads the written value in place of the variable. After `m[k] := 𝑣`, the
read `m[𝑥].unwrap_or(0)` reads `((m, k, 𝑣) ▷ insert, 𝑥) ▷ lookup?`. A segment snapshot the walk
inlines puts its definiens in place of its binder, such as `empty_map` for the binding of a call
that returns one, and a read through a `Ref` reads a `match` on the reference.

The block's types state the names the walk discharges: `unwrap_or`'s `match` refines its result by
facts about the lookup it matches. A type may state an `insert` of terms it may state, and may
not state a builtin constant or a `match`, so the discharge drops each refinement that states a
chain holding such a term under `≡` or in a constructor observer's argument, and keeps the rest
([type-inference.md](type-inference.md#a-discharge-of-a-term-a-type-may-not-state)). The check
after the phase derives the same type: the lookup's `match` states nothing of a scrutinee a type
may not state. `a_block_reads_an_entry_of_a_map_it_wrote` in
`tests/it/compilation_pipeline/transactions.rs` covers the shapes.

A tap carries a feed's value at the feed's row, the type inference records on the `Feed`
([A contribution crosses the binders after its target](type-inference.md#a-contribution-crosses-the-binders-after-its-target)).
The row reads the loops around the feed and no read of a mutable variable, so it states the value
without the snapshot the writer reads it through. A type reading the snapshot would read `__prev`,
the write set the history holds before the position, once the decision is read at a position: the
tap would then read the history that holds it, which `read_at_position` refuses. An inner loop's tap
collection is typed by that loop's fold. A feed-only inner loop's collection is typed from each
feed's row, lifted through one collection level per loop between the feed and the writer
(`channelize::loop_contributions`), so it holds no read of the writer's snapshot either
(`refined_read_fed_from_a_nested_loop` in `tests/it/compilation_pipeline/feeds_cases.rs`).

`FeedValue` (`feed_nest.rs`) carries a feed's fed value and its row together through writer
environments, branch merges, contribution extraction and nested-loop views. Each operation applies
the same binders, substitutions and scope exits to both. A lambda or loop level lifts each type
over the same binder. Closing over a scope keeps every binding that either reads
(`mut_elim::close_in_place`). Indexing keeps the row's type, and flattening rebuilds the row's
outer collection levels with the same keys as the fed value's. The fed value keeps its own type,
including a payload collection's domain read from the bindings around the feed.

A tap stores the row. The induction writer's tap field (`mut_elim::fold_induction_loop`) and the
commit log's (`transact_phase::plan_store`) are typed from it, and so is the view each builds over
its history, from the history's domain and the row. Channel assembly consumes the fed value
(`channelize::channelize_cluster`), and a feed hoisted back into the tree keeps both
(`mut_elim::feed_each`). No pass derives a row from a fed value's type.

A `let` bound to an `if` or a `match` whose branches write is walked the same way, and the value
it binds merges as a variable does: `Case[𝑔ᵢ → 𝑣ᵢ]` over the values the branches end in, each
taking its branch's bindings. Nothing pushes such a binding, or the statements after a statement
`if`, into the branches (`mut_elim::push_writing_cases` and `flatten_spine`): a copy of the
continuation per branch doubles the body at every `if`.

Outside a writer body, at the top level and in a function body, `mut_elim::rewrite` merges a
writing `if` or `match` the same way, into one value (`merge_writing_case`). Each branch is rewritten
into shadowing `let`s and ends in a tuple of the value it binds and what each variable a branch
writes holds there; a binding of the value and a fresh binder of each variable read the tuple back,
and the statements after the `Case` read those. A branch that feeds, defines, runs a loop or a
transaction, or writes a key is not merged, since those statements have no reading in value
position: `push_binding_into_case` and `push_continuation_into_case` push the continuation into
its branches.

A branch records its commit and fire paths relative to itself. A path `𝑝` leaving branch `𝑖` becomes
`Case[π̂ᵢ → 𝑝; true → false]` (`mut_elim::conjoin_path`), with `𝑝` closed over the branch's
bindings. `lambda_elim` compiles the `Case` to restricts, so the branch's bindings and its nested
guards are evaluated only where `π̂ᵢ` holds: `if i != 0: if 10 // i > 3: …` never divides by zero.

A binding is read where it stands. Op-conversion compiles a `let`'s bound expression at the domain
of the `let` and shares that one producer with every read. A read after a step that drops keys,
such as the `filter_values(π̂) ≫ 𝑒` a value-`Case` arm compiles to, takes the producer's values at
the reader's keys only. A read under a comprehension's map, one level deeper than the binding, takes
them paired with the keys beneath each of the binding's rows
([Let-bindings and `BindingKind`](../../interpreter/design-operators.md#let-bindings-and-bindingkind)).
So a `Case` arm, a lambda, an aggregate and a cast all read the shared producer, and `sink_prefix`
leaves the binding in place for them. A binding no read is left of is dropped.

An inner loop's writer is the exception: it takes a copy of the bindings it reads
(`copy_bindings_into`), because a binding of the enclosing writer that combines one of the writer
around it with the enclosing loop's own position (`v = t + j`), read in the inner loop, never
completes when op-conversion lifts it through both iterations. Each lambda, aggregate and cast in
the inner loop's history takes one `let` for each binding it reads as a value, and for each binding
those read in turn, and its reads are renamed to the copies. A binding that the writer's type
reads stays in place. For example, the domain of a loop over `keys(o.items)` refers to `o`
outside the writer. The type of an index inside the writer must name that same `o`. A binding
whose definition contains a
recurrence stays at its enclosing position. A later writer reads its result there, just as it reads
a history bound by a `letrec` there. In particular, when a branch merges the results of a loop,
copying the merge into the next loop would give the earlier loop a second history. A copy is
bounded by the number of bindings, whatever the number of reads. Each copied `let` binds a fresh
name, since two copies in sibling positions of one writer body reach the same scope, where two
bindings of one name shadow.

The inner loop's history lambda (`λ __pos → let __prev = … ▷ get_prev_seq in …`) takes no copy.
`sink_prefix` descends into it and gives copies to the lambdas, aggregates and casts beneath it, the
inner writer among them. Its seed is the value entering the inner loop, evaluated at the enclosing
position, where the binding stands. `lambda_elim` lifts a `let` out of the lambda that encloses it,
to a function of the lambda's parameter, so a copy placed in the seed would make the seed read
`__pos`, which letrec recognition refuses.

The walk inlines five kinds of binding rather than keeping them:

- An **opaque** binding (`x ^= 𝑒`), the read segment's snapshot `mut_read` mints. A refined mutable
  variable's contribution predicate names that binder — `{Int | __elem == __anf + 1}` on the value
  the next segment writes — so keeping the binder leaves the predicate pointing at a `let` the
  point-free rebuild turns into a function of the writer parameter, whose codomain then references
  an enclosing function with no binder to open at (`subst::open_codomain`).
- A value whose **type names a term**, such as that refined contribution, because a binder of that
  type carries the name out of the value, into the tap type of a feed that reads it.
- A value that **is a lambda or a cast**: bound at the writer's domain, a comprehension's collection
  has a type reading the writer's parameter, which `lambda_elim` does not eliminate the parameter
  from. An aggregate is kept, since its type is its result's.
- A **literal**: it costs nothing to copy, and a list literal bound to a name reaches op-conversion
  without the `iterate` planning puts before one it meets in place.
- A **boxed** value, a sum `Σ (σ : 𝐾). 𝐶`, whose type's kind binds witnesses: bound, it is read
  through a narrowed `zip`, which never completes.

## Worked example

A root cell and an induction counter shared across two HTTP endpoints:

```python
import std::http
param render_int: Int => String
run std::http::serve(port="8080", method="POST", path="/incr") as incr
run std::http::serve(port="8080", method="GET", path="/get") as get
incr_reqs = incr::requests
get_reqs = get::requests
incr_replies: Feed(http::Response)
get_replies: Feed(http::Response)

balance: Cell(Int) := 0
cnt: Mut(Int) := 0

for req in incr_reqs:
    with begin():
        balance += 1
        cnt += 1
    incr_replies << http::ok_text("ok " + render_int(cnt) + "\n")

for req in get_reqs:
    with begin():
        get_replies << http::ok_text(render_int(balance))

incr::respond(incr_replies)
get::respond(get_replies)
```

Note the mix: `balance` is transactional; `cnt` is a plain induction accumulator whose write here
sits *inside* the transaction block. **In the model** this is legal — `cnt`'s writes sequence on the
incr loop's induction domain, independent of the commit order, so `cnt` does not join `balance` in
the atomic commit (it is absent from `incr_commits` below). Writing an induction accumulator inside
a `with begin():` block **is implemented for a bare, top-level write**: the transaction phase
partitions the transaction by mutable variable domain, lifting each top-level-spine induction
`MutWrite` onto the enclosing loop as its own recurrence while the mutable variable writes form the
commit decision. Because the write is lifted out entirely, its placement inside a transaction is
*inert* — a bare induction write inside a transaction is **exactly the form outside one** (it fires
once per iteration unconditionally, independent of whether the co-located transaction commits). A
**guarded** induction write inside a transaction (`if q: cnt += 1`) is a different matter:
committing it only when the transaction commits needs commit-gated carry-forward (the value-`Case`
machinery upstack), so today it is **rejected** (`check_no_guarded_induction_write_in_txn`) rather
than silently lifted with the wrong (unconditional) semantics. The lift also constrains where the
written value is bound: it leaves the block carrying the block `let` definientia it names, so a
definiens bound before a write the lift crosses would report that write's value rather than the one
it took, and that block is rejected too (`check_no_induction_write_reading_past_a_write`). A value
bound after the write it reads travels unchanged, since the lift preserves the relative order of the
writes it moves. A binding the lift takes the last consumer of leaves with it: what stays behind is
the transaction's footprint and the set of accumulators its decision reads, so a read-binding left
standing would claim a read the transaction no longer makes. A commit *decision* that reads an
induction accumulator (`balance += cnt`) **is also implemented** — the accumulator is threaded
through the writer source and the commit engine co-iterates it (see [Reading an induction
accumulator in a commit decision](#reading-an-induction-accumulator-in-a-commit-decision)). (A write
to `balance` *outside* a `with begin():` block is rejected in both the model and the
implementation.)

After mut_elim (with `IncrIdx`/`GetIdx` the two request-source domains):

```
letrec
    balance: Txn ⤇ Int =
        λ t → get_prev_txn(incr_commits, t, 0)

    cnt: IncrIdx ⤇ Int =
        λ r → get_prev_seq(cnt, r, 0) + 1

    incr_commits: IncrIdx ⤇ {time: Txn, write: Int} =
        λ r → let t = begin_incr(r) in
              (time: t, write: balance(t) + 1)

    get_commits: GetIdx ⤇ {time: Txn, reply: Int} =
        λ r → let t = begin_get(r) in
              (time: t, reply: balance(t))
in
    ( incr_resps: λ r → incr_commits(r) ▷ (λ c → "ok " + cnt(r) + "\n"),
      get_resps:  get_commits ≫ .reply )
```

Reading it off:

- **`incr_commits`** — one commit record per POST. `begin_incr(𝑟)` is where request `𝑟`'s
  transaction lands in the commit order; `balance(𝑡)` reads the snapshot (resolving, via `balance`'s own
  definition, to the latest commit *strictly before* `𝑡` — no self-reference), and `+ 1` is the
  write.
- **`balance`** — the mutable variable's history: at any `𝑡`, the latest earlier commit's write, else the
  initializer. The `balance ↔ incr_commits` cycle is well-founded — the trip around it crosses
  `get_prev_txn` once, so position strictly decreases.
- **`cnt`** — the induction recurrence, self-referential through `get_prev_seq` (causal); its domain is `IncrIdx`, not
  `Txn`, because its annotation said so.
- **`incr_resps`** — the reply for `𝑟` depends on `incr_commits(𝑟)` (then discards it): the reply is
  sequenced after the commit.
- **`get_commits`** — one commit record per GET. The GET block only reads, and it is a transaction
  all the same: `begin_get(𝑟)` places request `𝑟`'s read in the commit order, and `balance(𝑡)` reads
  the snapshot there. Its record writes nothing, so `balance`'s history skips it.
- **`get_resps`** — the reply for `𝑟` is `get_commits(𝑟)`'s, keyed by the GET request, as every
  reply inside a transaction is ([Replies ride their transaction](#replies-ride-their-transaction)).
  **External consistency** follows from the commit order and the arrival edge of
  [8.5 Ordering and concurrency](../../../docs/chl-spec.md#85-ordering-and-concurrency): a GET
  issued once a POST's `ok`-reply
  has landed takes a later time than that POST's commit, so a client that sees `ok 2` then GETs
  observes `≥ 2`. A GET with no such causal ordering reads at whatever time the engine places it
  among concurrent commits.

## Semantics

The observable guarantees are the spec's (see the CHL spec,
["Mutability, transactions, and feeds"](../../../docs/chl-spec.md#8-mutability-transactions-and-feeds));
this section states how the letrec model *delivers* them.

- **Serial denotation, concurrent engine.** The letrec denotes a *serial* execution: `Txn` is a
  total order, and each transaction reads exactly the prefix strictly before its own time.
  Optimistic concurrency — snapshots, backward validation, retry — is engine implementation,
  correct iff observationally equivalent to the serial denotation.
- **Atomicity is representational**: one commit record per transaction. There is no partially
  visible commit because no term denotes one.
- **Read-your-writes** within a transaction is `let` shadowing inside the record body.
- **Deny** (`if` around a write, no path taken) leaves every write of the decision `` `idle ``;
  `get_prev_txn` skips it. A denied transaction takes a tick and contributes no visible write and
  no reply. A write is `` `fired(𝑣) `` exactly where the transaction writes `𝑣`, so a write the
  transaction did not make carries no value to read.
- **Induction and transaction domains are independent.** In the worked example's model form `cnt`
  advances per request even though its write sits inside the block (a mix the current lowering
  rejects — see the caveat there); only `Txn`-domain variables participate in the atomic commit. A
  program that needs the counter transactionally consistent with the mutable variable declares it
  `Cell(Int)`.
- **Liveness.** Induction domains are finite or stream-complete; a `Txn` history completes when the
  writers of its key do. Only [`await_final`](#await_final) waits for that completion; every other
  read is a transaction's snapshot read.

### Every transaction takes a tick

Each transaction a site runs takes the next tick of its store's commit clock, whatever it writes: a
grant, a deny, a grant that writes nothing, and an aborted transaction. The transaction at
tick `𝑇` read the store through `𝑇−1`. `begin_<site>` is injective over the site's iterations, and
the engine realizes it by allocating each validated proposal a tick, so the place a transaction
reads at is the engine's decision, keyed by the site and the iteration, and never a writer's pull
timing.

A transaction's decision depends on what it read, a deny's included, so every proposal carries its
read set and the engine validates it before allocating the tick. A stale proposal takes no tick and
retries at the moved frontier, where the body may decide otherwise. A tick whose write set is empty
is one of the store's decided positions that no key's changelog holds, so every key's value carries
across it.

## Ordering and concurrency

The observable ordering contract — maximum parallelism subject to dependency edges rooted at **events**
(program start, source arrivals, forced data dependencies, `await_final`), and the guarantees a program
may rely on — is specified in the
[CHL spec, "Ordering and concurrency"](../../../docs/chl-spec.md#85-ordering-and-concurrency). This
section records the **realization** side: how the engines deliver that contract, and which points
remain open in the model.

**Engine freedom, stated symmetrically.** The two loop engines sit at opposite ends, and the contrast
is why dispatch on the sequencing domain is load-bearing (not an optimization):

- **Induction (`InductionStore`)** reads position `𝑖-1`, so it is a *strict total-order data-dependence
  chain*: necessarily sequential, with independent iterations left in order.
- **`Txn` (commit operator)** has a *serial denotation* (a total commit order, each transaction reading
  the prefix strictly before its time) but a *concurrent engine* (optimistic concurrency), correct iff
  observationally equivalent to that denotation. Disjoint footprints commit concurrently.

**How the program-start-anchored case is realized.** A standalone `with begin():` or a literal-list
loop depends only on program start, which — being a single event — imposes no order among the
transactions it triggers (the spec's ordering model), so their commit order is unconstrained. The
engine realizes that freedom through its serialization choice (`drain_start`); any serialization the
model admits is a correct outcome. This is why the batch programs in
`tests/it/compilation_pipeline/transactions.rs` pass only because their bodies are commutative —
they add no edge that distinguishes their commit order, so they are effectively engine tests.

**Open / under-specified.** Two genuine model questions remain: the merge order of a feed `++`-union
across multiple feeders (or several feeds in one body), and the multi-writer commit-stream merge order
for one mutable variable.

**A loop of transactions over a feed carries no producer commit order.** A feed's elements are
keyed by their feeding site and by the positions of the loops around that site's `<<`. The `time`
of the commit that sent an element stays in the producer's decision record, and no CHL expression
reads it. The consumer's transactions are ordered among themselves by the variables they share, in
the order the consumer's commit operator serializes them. Nothing relates that order to the
producer's commits. The engine serializes a consumer in its source's domain order: every element
of one feeding site before the next site's, and each site's elements in its loop's position order
(`a_feed_carries_no_commit_order`). A consumer that installs each element can therefore end on an
element that the producer did not commit last. A consumer whose result depends on the producer's
commit order reads that order from the element. The producer feeds a counter cell that each of its
transactions increments and reads, and the consumer keeps the element of the highest count.
[`history(𝑥)`](#history-and-await_final) carries commit order in its keys.

A transaction loop over a history consumes its positions in commit order. Before attempting a
position it must know that each smaller position has committed at the consumer or is absent
from the source. The source states those gaps by its progress. A failed attempt retries the
same position before the next one can start. A position ordered by `Txn(𝑅)` carries this
obligation through a projection or a restriction of the history.

## Loop planning (`plan_loops`): letrec patterns → `Transact`

`plan_loops` (in `planning/loops.rs`) recognizes point-free `LetRec` groups after `lambda_elim`.
The causal accessors `get_prev_seq` and `get_prev_txn` and the commit-time oracle `begin_<site>`
identify the recurrence. The accessors' defaults carry the key initial values. An induction
decision's snapshot tuple carries its source in its trailing slot.

For transactions, `factor_txn_decision` recovers the writer inputs from the decision's
compositions and zips. A read `__t ≫ hist_k` contributes one snapshot of key `k`. Further
computation using that snapshot remains in the decision. An oracle-independent input morphism
runs at the source position, and a constant capture outside the group remains in the decision.
A read of another writer's tap runs in the source, where `fed_back` binds the tap. If there
are several source morphisms, a zip combines them; if there are none, the identity over the
site's declared extent supplies the positions. The same extent rule recovers an induction
writer whose decision is constant. A refinement on the extent restricts the positions.

The remaining transaction decision reads a `WriterParam` tuple of snapshots and source item.
Substitution restates the recovered input names as projections of the tuple, and lambda
elimination returns the point-free body. Neither the body nor the source reads the commit-time
oracle. A collection-valued key initial value is an unfed value component and receives an
iteration marker.

Decision planning substitutes a nondependent compute function at its only free read when
the definition and the read are outside loops, its definition contains no final read and
substitution cannot capture a name. The read count includes held terms in types. The
planner visits children first and carries evidence of up to two free term reads per name.
It removes a name where its binder scopes over that child, so a let definition can still
read an outer binding of the same name. Two such reads suffice to keep a binding without
searching its body again. Fewer trigger the ordinary count, since a type or a loop can
supply another read. A substitution discards the evidence for the changed subtree before
returning to its parent.

Both recurrence kinds use the [`Transact`
node](ir.md#transact--the-domain-parameterized-recurrence-carrier) `Transact { keys, writers,
domain, parameter }`. For an inner induction loop, the enclosing parameter makes each component a
morphism of that parameter. Planning inserts iteration markers in the writer sources, and operator
conversion builds the engine selected by the domain. `letrec::check_letrec_causal` checks causality
again at recognition.

The engine does not evaluate a causal accessor's history argument: a store reads each key's latest
write itself. Recognition checks that the argument is that history, so the letrec states the
recurrence the engine runs. An accumulator's guard reads its own writes,
``__hist ≫ .writes ≫ .acc ≫ variant_project(`fired)``, which an inner loop's family reads at the
enclosing position (`check_induction_view`). A transactional key's history unions the
`{time, write}` views of exactly the sites whose `write_targets` hold it, each reading the key's
writes off the site's decision, and a key no site writes reads its own history
(`check_txn_view`). A view that reads another key, idle positions, or another set of sites stops
recognition.

| Letrec pattern | Engine |
|---|---|
| a binding referenced only via `get_prev_seq(𝑏, …)`, over a finite/stream induction domain | `InductionStore` — the position-driven changelog loop engine (read densely via `StoreDenseRead`) |
| commit-record bindings + `begin_<site>` oracles + `Txn` histories read via `get_prev_txn` | the commit operator (`CommitOperator`, `TransactDriver`, `TransactWriter`, cyclic `FanOut`) |
| a non-causal cycle, or a causal shape loop planning does not know | compile error (no silent fallback) |

### The runtime engines

- **`InductionDriver` + `InductionStore` (+ `StoreDenseRead`)** — the induction loop, as a cycle
  through a `FanOut::new_cyclic`. The store consumes the body's decisions into a `Tile::Store`
  changelog (a position whose writes are all `` `idle `` is a carry, holding the prior value, and
  the init is the store's seed rather than a change); the driver reads the changelog back to produce
  the body's `(prev…, item)` input, taking the next position from the decided frontier and the
  previous accumulator from the value at it. The accumulator crosses between them as a tile, one
  position per pull. `StoreDenseRead` folds the changelog at every decided position into the dense
  `𝐷 ⇀ 𝑉` history a co-iterated read consumes; the trailing read is `StoreFinalRead`, one per
  enclosing position under a nest. One writer, over a finite or async domain.
- **The commit operator** — the concurrent generalization of the induction accumulator, for the `Txn` domain. The
  store is an MVCC commit log `Txn ⇀ {key: value}`, one changelog per key. A writer reads a snapshot of its footprint,
  runs its pure body, and proposes `{reads, writes}`; the operator validates the read set against
  the current store (backward / optimistic concurrency) ahead of allocating a timestamp — a valid
  proposal commits and consumes a tick, a stale one is skipped and retries against the advanced
  snapshot. Disjoint footprints commit concurrently; overlapping ones serialize. The store
  releases a decision to its writer once the decision commits, and only then does the drive
  release the item from its source. A stale decision is released to nobody, so the drive emits its
  item again at the advanced frontier. The store compacts by the MVCC law and GCs the released
  prefix.
- **`TransactDriver`** reads each cell at the transaction's snapshot with `store_value_at`.
  Each reply has its own collection keyed by source item. The terminal read
  [`await_final`](#await_final) compiles to `StoreFinalRead` and samples a key once its writers drain.

The two loop engines are **not interchangeable**: the commit operator is built for an open commit
clock and mis-drives an incremental/live source, while the induction accumulator is the ordered loop recurrence.
Dispatch on the sequencing domain is load-bearing, not an optimization.

### Watermarks

A consumer reading "as of `𝑡`" must know no further commits will land at `≤ 𝑡`. The runtime already
carries this: function tiles hold a `domain_predicate` marking the complete region of the domain. A
watermark is a `domain_predicate` advancing over `Txn`. Conflict validation — which depends on
which value combinations were observed — is engine-level, above the tiling algebra,
because that is exactly what domain predicates cannot express.

## Concurrency and distribution

The transactional case is the concurrent sequencing domain, and most of it falls out of the
algebra: out-of-order commits are fine (`⊕` is commutative; writes at distinct timestamps are
compatible tiles), and watermarks are `domain_predicate`s over `Txn`. What the algebra lacks
is conflict validation (read-set dependence), which is the engine's job. The design generalizes to
distributed execution with no model change: the compiler knows the full set of writes a transaction
*could* perform, so distributed commit can be decided from complete local knowledge rather than a
two-phase handshake. Serializable is the default (working hypothesis: the only level needed), made
affordable by that complete compile-time knowledge.

## Reading an induction accumulator in a commit decision

A commit decision may read an induction accumulator at its request position
(`with begin(): balance += cnt` — the mutable variable write folds in `cnt(r)`). The intended letrec is the
[worked example](#worked-example)'s: `𝑐𝑛𝑡` (induction, `IncrIdx`) and `balance`/`incr_commits`
(transaction, `Txn`) mutually in scope, so `incr_commits(𝑟)` reads `𝑐𝑛𝑡(𝑟)`.

**CCL — outer induction letrec, accumulator threaded through the writer source.** The transaction
phase folds the entangled induction loop (via `fold_induction_loop`, shared with `transform_loop`)
into its own **outer** single-binding induction letrec wrapping the transaction letrec — dependency
order, since `incr_commits` reads `𝑐𝑛𝑡` and `𝑐𝑛𝑡` is self-guarded — so `recognize` nests the two
`Transact`s (`InductionStore` outer, commit engine inner) with **no** cross-domain group logic. The read itself
rides the **writer source**: an accumulator the decision reads is zipped into the source,
`source ↦ λ 𝑟 → (reqs(𝑟), 𝑐𝑛𝑡-view(𝑟)) : 𝐼 ⤇ (item, 𝑉)`, and the decision body reads it off the item
tuple's slot. Recognition retains the oracle-independent source, including the accumulator view.

**Engine — co-iterating the accumulator with the loop source.** Two small changes carry it:

- *`zip` conversion.* An arm of a `zip` that reads a mutable variable (`__cnt.acc`) is a **leaf** source over its own
  domain, not an iteration-driven morphism. The generic `zip` path converts such an arm with *no*
  input (rather than fanning the shared iteration input into it, which it would reject);
  `zip_arms_at` then co-aligns the leaf accumulator stream with the input-driven request stream by
  domain position.
- *Source decoding.* The co-iterated source's codomain is a `Record` (the `(item, acc(𝑟))` tuple);
  `decode_source_positioned` decodes each position into a `Value::Record` (`source_value_at`
  descends the record's scalar columns), which the writer body reads off its `._0` / `._𝑖` slots.

The accumulator stream is on the writer's own request domain, so it is position-aligned and needs no
latch. The `balance ↔ incr_commits` cycle is unchanged (`get_prev_txn`-guarded); `𝑐𝑛𝑡` sits
outside it, read-only to the transaction, so guardedness is unaffected. No new operator — the
existing `zip`/`zip_arms_at` co-iteration plus a wider source decode.

### Co-indexed vs. cross-loop (broadcast)

The above is the **co-indexed** case: `𝑐𝑛𝑡` is written by the transaction's *own* loop, so its value
is request-indexed and threads through the writer source. When the decision instead reads an
accumulator written by a **different, already-completed loop** (`for i in xs: cnt += 1` *then*
`for r in reqs: with begin(): balance -= cnt`), there is no per-request correspondence between the two
loops' domains — the read is that accumulator's **final** value, the same scalar broadcast into every
transaction. The phase distinguishes the two by the site's *enclosing-loop write set*
(`RawSite::enclosing_writes`, from `loop_induction_writes`): an accumulator in it is co-indexed
(zipped into the source); one not in it is broadcast — its read is bound to the loop's
`final_read` final (`cross.reads`, in scope in the writer body), which op-conversion compiles to
a `Constant` broadcast (via `MapResultToConst`) over the transaction domain.

A co-indexed accumulator's view holds its value at the end of each position. That is its value at
the block only where the loop writes nothing to it after the block in the iteration, so
`snapshot_accumulator_reads` gives every other read a site takes, in its block, in a branch's test
around it or in a binding of the body it copies, a variable of its own: `𝑛′ := 𝑛` just before the
read, `𝑛′` declared around the loop, and the read renamed to `𝑛′`. `𝑛′` is written there and
nowhere else, so its view holds the value at the read, before the loop's later writes, between two
of them, or after them all.

A block that writes the accumulator itself takes the snapshot inside the block, just before the
read. A read in a block sees the writes the block makes before it and none made after it, in the
block or later in the iteration:

```
n := 0
for r in [1, 2, 3]:
    with begin():
        n := n + r          # n is 1, 13, 26
        pool := pool - n    # reads 1, 13, 26
    n := n + 10             # n is 11, 23, 36 at the end of each iteration
```

Without the snapshot the read would see 11, 23, 36. A read that only feeds one of the block's
writes of a loop variable, such as the `n` in `n := n + r`, needs no snapshot:
`partition_txn_by_domain` moves that write out of the block, onto the loop just after it, and the
read moves with it.

The writer pipeline waits for the pipelines that produce the broadcast value. Dispatcher morsels
advance the sibling loop and publish its final value before the transaction body reads it. A live
sibling source leaves the dependent work pending until that source decides the required region.
No read advances the sibling store, and no deferred wakeup schedules another attempt.

(The asymmetry: the broadcast **source** — the sibling induction loop's accumulator — has a final,
read via `StoreFinalRead`, because an induction loop terminates and its final value is denotable. A
read of the result **mutable variable** is a transaction's snapshot read; its final exists only as
an explicit [`await_final`](#await_final).)

## Replies

### Replies ride their transaction

A `<<` inside a block rides the writer decision as a `__to_<defer>` tap, committed atomically with
the transaction's writes. It is **sequenced after the commit** and **gated**: a denied transaction
(`if 𝑝:` false) writes nothing and emits no tap, replying nothing. A block that only reads replies
the same way: `with begin(): resp << balance` is a transaction whose decision writes nothing and
fires the tap. The tap may read an induction accumulator (`resp << cnt`), which composes with the
commit-decision co-iteration above.

A reply is keyed by the item its transaction ran for, the key the site's commit records carry:
`plan_store` binds ``tap = commits_j ≫ .decision ≫ .field : 𝐼 ⤇
{`fired{𝑉} | `idle}``, and `channelize` routes the fired values. A request's reply therefore answers
that request, which is what an HTTP route's response sink dispatches on. The commit order decides
what each transaction read, and the key says which iteration replied.

At runtime a proposal carries its source position and each fired tap value. The commit
producer publishes these values at their source positions only after accepting the proposal.
A site commits each item once. The item is complete across the site's taps at that commit,
including taps that did not fire. Rejection leaves the position open. Source completion proves
absence after subtracting pending items, even if a filter removes every item in a delivery.
A key alone proves no prefix. A concatenation retains the branch tag with each offset
([design-operators.md](../../interpreter/design-operators.md#the-commit-operator-interpretercommit_operatorrs),
`TransactionReplies`).

A sibling reply outside the transaction (`resp << cnt`) rides the induction domain and fires every
iteration regardless of commit: request-indexed and value-correct, but not commit-ordered. To gate
or commit-order a reply, put it inside the transaction.

### A block in value position

`x = with begin(): …` lowers to `let x = Begin{block} in rest`, whose block ends in its value
rather than in `unit` (CHL spec, [A block is also the value it
computes](../../../docs/chl-spec.md#a-block-is-also-the-value-it-computes)).
`transact_phase::strip_valued_block` makes the block a commit site whose spine ends in a feed of
that value to a defer no channel declares, `let __v = tail in __block_value << 𝑝`. The writer walk
merges a tail `Case` that writes as it merges a bound one, so the feed sits on the spine. Every
path feeds it, so every path commits: a path that writes nothing proposes an empty write set and
its read set, which the commit engine validates like any other proposal.

`plan_store` binds the feed's tap keyed by item, as every tap ([Replies ride their
transaction](#replies-ride-their-transaction)), and does not hoist it into a channel. The block's
values are `__values = tap ≫ variant_project(`fired) : 𝐼 ⤇
𝑉`:

- **Outside a loop** the site runs over the singleton `[unit]`, as a standalone statement block
  does, and the continuation binds `x = sole(__values)`, the one value the site commits.
- **Inside a loop** the block's value is read at the loop's position where the block stands,
  `let x = 𝜉 ▷ __values in rest`, for the loop's position `𝜉`. The site runs at exactly the
  positions that reach the block, so the read finds a value at each. `mut_elim` carries a
  position a loop's body reads in the loop's item, `λ 𝜉 → (source(𝜉), 𝜉)`, so the body stays a
  function of its item (`carry_position`): a writer body is one of its snapshot and its item
  alone.

An item's value is final at its commit
([design-operators.md](../../interpreter/design-operators.md#the-commit-operator-interpretercommit_operatorrs),
`TransactionReplies`).

A block that mentions no root cell has nothing to commit: it is unwrapped to
`let x = block in rest`.

`strip` keys a block by the `For` around it, and a lambda's body runs once per application rather
than once per position of that loop. A block in value position under a lambda is refused before the
phase (`refuse_valued_blocks_under_lambdas`): one in a loop lowering compiles as a function over its
items, which a loop that only feeds and the outer loop of a nest are, or one a call inlined into a
feed's value or a comprehension.

A block in value position in a loop that reads an induction accumulator the loop writes, or a
binding computed from one, is refused at the block before the phase
(`refuse_valued_blocks_reading_their_loop`): its store reads what the loop's iterations compute
while the loop reads the values the store commits, and no place for the store follows both. A block
reading an earlier block's value compiles, as [A block reading another block's
value](#a-block-reading-another-blocks-value) describes.

A feed under a condition reading a block's value reads a value the store computes. Its channel
gates its values ([A condition the channel's type cannot
state](#a-condition-the-channels-type-cannot-state)).

### A block in a branch

A block that reads or writes a root cell, a site, in a branch of an `if` or a `match`
runs at the positions of its loop where the branch's condition holds, or outside a loop at the
singleton when it holds there. Exception elimination puts a block after a statement that may raise
in the branch where nothing raised, so that block is one too. `transact_phase::strip` tracks the
path to each block: the condition of each branch around it, first-match
(`synthesize_arm_predicate`), and the bindings ahead of it in its loop's body and its branches.
`restrict_to_path` builds the site from the path:

- The site's source is gated on `λ 𝑟 → 𝑐`, where `𝑐` is the conjunction of the branch conditions
  and `𝑟` the loop's item binder: ``source ≫ (λ 𝑟 → {𝑐 → `fired(𝑟); true → `idle}) ≫
  variant_project(`fired)``, over the source's unrefined domain (`gated_source`). Positions where
  `𝑐` fails make no proposal and take no commit time. A refinement of the source's domain would
  state `𝑐` in the site's type, and so in every type its store exports, its commit records, taps
  and block values. `𝑐` reads the bindings around the branch, which those types would then name
  wherever the store's outputs are read, beyond the branch and ahead of the declaration of a
  channel they feed.
- The block and the condition each take fresh copies of the bindings they read, through one another,
  with a `match` arm's payload bound to its projection of the scrutinee. Types and terms both
  refer to the copied binders by their fresh names. A store is placed on the
  top-level spine, outside every loop body and branch, so a block that reads a binding of its
  loop's body takes a copy whether it is in a branch or not.
- A block in value position is read where it stands, at the loop's position ([A block in value
  position](#a-block-in-value-position)). That position is one the branch runs at, so the site
  committed a value there, and the code outside the branch reads none.

A loop under a branch runs at all of its positions or at none, so a block in the loop keeps the
conditions of the branches around the loop, which read nothing of the loop's item, and the
bindings ahead of the loop they read; the loop's source takes copies of the bindings it reads.

A condition on an induction accumulator of the block's own loop reads the value the loop computes
at each position. That value reaches the site only once its source is zipped with the
accumulator's per-position view, which `build_writer` does for an accumulator the block reads, so
`restrict_to_path` hands such a condition back on the site (`RawSite::gate`) and `build_writer`
gates the zipped source on it. A block in value position under such a condition is refused: the
loop reads the values its store commits while the store reads the loop's accumulator
(`refuse_valued_blocks_reading_their_loop`).

A condition cannot read a root cell: a `Txn` variable is read only inside a `with
begin():` block (the CHL spec, [reads](../../../docs/chl-spec.md#83-reads)). A check against a
variable is written inside the block, where the snapshot it reads is the one the transaction commits
on.

`refuse_conditional_sites` refuses, before the phase and at the block:

- A block under a condition that reads an induction accumulator of another loop or the value of a
  block that mentions no root cell. No source the site could carry holds either; a
  site's value is carried, as [A block reading another block's
  value](#a-block-reading-another-blocks-value) describes. The accumulator exception elimination gives a loop an exception escapes is one, and
  the refusal names the escaping exception rather than the accumulator.
- A loop holding a site, under a branch whose condition reads the value of a site outside the
  loop. That value is over the singleton, which a source over the loop's positions cannot carry.
- A block or condition reading a binding whose value writes, feeds, declares a channel or holds a
  loop or a block, which a copy would repeat.

### A block reading another block's value

A site whose block or condition reads the value of an earlier site in its loop's body runs at a
position once the earlier site's transaction has committed its value there. The value at an item is
final at that commit, so the later site's source carries it: `restrict_to_path` makes the source
`λ ξ → (source(ξ), __values(ξ), …)` and the item binder a tuple, from which the block and its
condition bind the loop's item and each value they read. Outside a loop a block's value is bound
once on the top-level spine and read where it stands.

The condition gates the source, as every branch's does ([A block in a
branch](#a-block-in-a-branch)). Where the two sites share a store, that store's `letrec`
computes the value the condition reads, so no type of the site could name it. A feed's channel
gates its values on similar grounds ([A condition the channel's type cannot
state](#a-condition-the-channels-type-cannot-state)).

A block in another store reads the earlier block's `__values` from the store placed outside its
own. A block in the same store reads them inside the store's `letrec`, where `plan_store` binds the
earlier site's tap: the later site's source reads ``tap ≫ variant_project(`fired)``. Recognition
records the tap on the reading writer (`WriterSite::fed_back`), which binds its name in the
writer's source. The feedback slot shares the tap's fan-out with external readers and identifies
the enclosing store by ID. It reads no commit ticks. A writer reads only an earlier writer's tap: its
own would be a cycle `check_letrec_causal` refuses.

An exception escaping a block is this shape too: the code after the block reads its outcome, so a
block after it in the same `try` runs where the first block's transaction committed `` `__ok ``.

### A block an exception escapes

Exception elimination makes a `Begin` whose body may raise the outcome of its body,
``{`__ok{𝑇} | `__raise𝑖{𝐸𝑖} …}``, with `commits_on` set to `` `__ok ``, and the code after the
block matches that outcome: `let __outcome = Begin{block} in match __outcome {…}`. A block in
statement position is then in value position too, and compiles as [A block in value
position](#a-block-in-value-position) describes, with the decision gated on the outcome
(`WriterWalk::commit_only_on`):

- `committed = __v ▷ variant_is(`__ok)`, over the value the block feeds to its `__block_value`
  defer.
- Each write fires on `committed` and its own path, so an aborted transaction writes nothing.
- Each tap other than the value's fires on `committed` and its own path, so an aborted transaction
  sends no output. The value's tap fires on every path, so the code after the block reads every
  outcome.

An aborted transaction takes a tick like any other, at which it writes nothing.

In a loop, the block's outcome is a value the loop iterates, so a clause that feeds is a feed under
a condition reading a block's value, whose channel gates its values as [A block in value
position](#a-block-in-value-position) describes. A site in a loop an exception escapes runs where
no earlier iteration raised, a condition on the accumulator exception elimination gives
the loop (`Name::exception_loop`), refused at the block as [A block in a
branch](#a-block-in-a-branch) describes.

Two shapes are refused at the block before the phase. An induction write in such a block is
lifted onto the enclosing loop, and a block that mentions no root cell is unwrapped
onto it, so their writes and outputs would stand whatever the block decides
(`refuse_uncompiled_aborting_blocks`). Such a block in a branch is refused as [A block in a
branch](#a-block-in-a-branch) describes.

### A reply's domain overstates its keys

**[Interim]** — a commit-gated reply is typed `𝐼 ⤇ 𝑉` over its site's source domain, but it holds a
value only at the items whose transaction fired the tap: a denied item and an idle tap leave no key.
The type names the domain the keys are drawn from rather than the keys present, so a reader iterates
the tile's keys rather than the domain. Typing a reply at its image, `{𝐼 | __elem ▷ ((commits_j ≫
.decision ≫ fired) ▷ collection_contains)}`, makes its domain its key set.

## `await_final`

The **terminal read of a root cell**. Surface, semantics, and the
unreferenceable-after rule are specified in the
[CHL spec, "`await_final`"](../../../docs/chl-spec.md#86-await_final); in the [ordering
model](../../../docs/chl-spec.md#85-ordering-and-concurrency) it is the commit-domain analog of
loop completion — a **completeness** edge on the `Txn` domain.

**A sample, not a reduction.** A `Txn` read takes the key's carried value at some commit
position, and this read's position is where `𝑥`'s writers finish. `await_final(𝑥)` becomes
`final_read(𝑥.history)`, which op-conversion compiles to `StoreFinalRead` over the store slot.
That operator samples through `store_current` at the store's own closure. The term carries no seed
operand, because every store carries its keys' seeds.

**Completion is per key, not per store.** A store closes a key once every writer whose *static*
write footprint contains it has drained — `Tile::Store`'s `closed_keys`, computed over the store's
own keys from the per-writer write sets `CommitOperator` is built with. That is never later than the
store's own `terminal`, which waits for every writer, and earlier whenever a writer that cannot
write the key is still running. `StoreFinalRead`'s gate is that fact or the store's closure, so
`await_final(𝑥)` settles while a variable that shares a writer with `𝑥` is still committing, which
is what the contract asks for. The static footprint is the right input: a conditional write
(`if 𝑝: 𝑥 := …`) keeps `𝑥` in its writer's footprint, so a writer that may write `𝑥` keeps it open
whether or not any of its transactions writes `𝑥`.

No projection reduces on that fact. Every projection of a key's history gains a position at a tick
the store allocates, so nothing narrower than `terminal` says its positions are done. Per-key
closure is a statement about the key, which the terminal read consults directly rather than through
some stream's `domain_predicate`.

A key **no writer site writes** never reaches the operator. `resolve_writer_free_awaits` replaces
its await with its seed, its write history being statically empty. That covers a variable no
transaction mentions and a variable some transaction only reads — a footprint key under
`{reads ∪ writes}`, whose runtime completion would otherwise wait on writers that cannot write it
(`a_read_only_mentioned_key_completes_while_a_live_writer_runs`).

`resolve_await_finals` mints the read at the await's own site, and placement then needs no
await-specific logic: the resolved read names the history binding, which is already how a statement
is carried into its store (["How many commit stores a program
has"](#how-many-commit-stores-a-program-has)).

The operand is the mutable variable's **place** — the third position alongside a borrowed
argument and a write target (["A mutable variable read is an explicit
operation"](#a-mutable-variable-read-is-an-explicit-operation)). `Builtin::AwaitFinal`'s scheme
`∀ν. Mut(ν, Txn) ⇒ ν` pins the domain, so awaiting an induction accumulator is a type error; and
lowering resolves 𝑥 by name, as it does a write target, rather than through the value-reading path,
which would make it a read requiring `Transaction` outside a block.

For a reference, the operand is an ordinary value. Given `𝑟: Ref(𝑉, 𝑅, 𝐴)`, dispatch on the
address in `𝐴` selects a direct read of the named cell. Each arm has the same result type.
Each history arm binds its own subset of the clock `Txn(𝑅)`. Dispatch selects the cell's
entire history, including commits that preceded the choice.

Lowering rejects either read inside a `with begin():` block. Inference checks the operand.
Two further rules need the inlined tree in source order — lowering folds its statement chain
right-to-left, and a callee's mention becomes a read, a write, or a `Begin` only once inlined:

- `check_await_final_linearity`, post-inline beside the other transaction pre-checks — the mutable
  variable is **consumed**: no `Var` or `MutWrite` naming it may follow its await.
- `check_store_acyclicity`, inside the phase because the rule is *store*-relative and the partition
  is what decides which awaits a given writer or seed may not depend on — **a store may not depend
  on its own await**. An await of a key in another store is an ordinary one-way edge between
  two recurrences, which is what makes **phase separation** — drain one transaction, seed the next
  from its final value — compile.

**That check is per store and the rule is per variable.** `await_final(𝑥)` completes on 𝑥's own
writers, so a block writing only a store-mate of 𝑥 is well-founded and refused anyway: one
store is one recurrence, and `final_read` is not a causal accessor into it. Reaching the stated rule
through 𝑥 itself is what `check_await_final_linearity` forbids first, so every program this check
rejects is one the stated rule permits. Narrowing it means splitting a store at a key's closure
point; until then the refusal is a compile error rather than a wrong answer
(`a_block_writing_only_a_read_only_store_mate_of_an_await_rejected`).

**A mutable variable no transaction mentions** is a key of no store, so it has no history binding to
read and its await resolves to the seed directly (`resolve_writer_free_awaits`) — the empty-history
case, known empty statically. An all-deny history is the other case: it does build a store, and its
`final_read` reports the seed, since nothing was written over it.

## Conditionals in loops and transactions

A conditional selects a value, writes, or feeds, in a loop body or in a transaction. Every form
compiles to a union of restricts, so an arm off the path its guard selects is never evaluated.

### Value-selecting `Case` and conditional induction writes

These forms compile:

- **A scalar or compute ternary** (the C-form): `x // y if y != 0 else 0`.
- **A selection between data collections** (the gate fan-out): `xs if c else ys`. Its subtyping
  rule reconciles the arms to a Σ.
- **A conditional feed outside a loop**, which has no iteration source: `if c: out << e`.
- **A conditional element in a comprehension**: `[a if g(x) else b for x in xs]`, a value `Case` in
  the element's lambda.
- **A comprehension over a conditional collection**: `[f(x) for x in (xs if c else ys)]`. The
  comprehension consumes the sum by opening it, as it consumes any other.
- **A conditional between standalone comprehensions**: `([…]) if c else ([…])`. The maps carry
  `Data` after kind inference, so their arms join into a Σ.
- **A conditional induction write**: `if 𝑝: total += x`, one commit-gated writer over the changelog
  (below).
- **An `if`/`else` that writes both arms of one accumulator**: `if 𝑝: acc += a else: acc += b`. The
  per-accumulator value-`Case` write set compiles through the value-preserving `filter_values` union
  of restricts inside the writer lambda (below, and `../../interpreter/design-operators.md`).
- **A value-selecting `Case` inside a lambda with no visible iteration source**: a UDF body such as
  `a if g(x) else b`, or a comprehension `if`-filter beside the element `Case`. It compiles through
  the same `filter_values` union of restricts.
- **A conditional feed on an induction path**: `if 𝑝: out << e` in a loop body. It rides the same
  decision as a tap whose value is `` `fired `` on its own path (below).

The *filter* `Case` (`[𝑔 → action; true → unit]` → `Restrict`), the value-selecting `Case`, and the
conditional induction write all compile. The value-`Case` compilation is a **literal union of
restricts** — the CCL algebra stays restricts + unions — and an **off-path arm is never evaluated**,
so a guard-protected partial expression (`x // y if y != 0 else 0`) never faults on the path its guard
excludes. A **data-collection** fan-out is lazy structurally: an arm whose gate is false restricts to
an empty extent, and an empty extent is never iterated. The **scalar** value-`Case` C-form gates a
`Units(1)` driver and swaps in each arm's constant via `MapResultToConst`; when a false gate empties
the driver (all rows deleted), `MapResultToConst` returns a terminal-empty tile *without* pulling the
arm's constant — so the off-path value (a `//`, `%`, or index that the gate guards) is never computed.
Every fan-out shares one first-match encoding, `πᵢ = 𝑔ᵢ ∧ ¬⋁ⱼ˂ᵢ 𝑔ⱼ` (`synthesize_arm_predicate` in
`ccl_utils`, shared between channelize, the value fan-outs, and the transaction path walk).

A **conditional induction write** takes a different, simpler route than the value fan-out: it rides
the induction accumulator's own **decision** rather than a union of restricted sources.
`lower_loop_body_chain` lowers `if 𝑝: acc += e` to a statement-position `Case`
(`[𝑝 → acc += e; true → unit]`), and the writer walk (`mut_elim::WriterWalk`, which builds a
`with begin():` block's decision the same way) merges its branches into **one writer decision over
the full loop source**: each accumulator's write is `` `fired(𝑣) `` on the disjunction of the paths
that write it and `` `idle `` elsewhere (`ccl_utils::writer_decision`). The value it fires with
merges to `Case[𝑔ⱼ → wⱼᵢ; …; true → 𝑣ᵢ]`, a value-`Case` whose trailing `true` arm is the value
before the `if`, which later reads in the body see. An `` `idle `` write appends nothing to the
changelog store (`InductionStore`, see `../../interpreter/design-operators.md`), so it is sparse,
and the recurrence reads each accumulator's previous value off its own writes,
`get_prev_seq(__hist ≫ .writes ≫ .acc ≫ variant_project(`fired), 𝑟, init)`. So the
`Overwrite`/`Feed` distinction and the carry-forward live *inside one decision on one writer* —
no per-leg restricted source, no complement leg, and none of the cyclic-convergence hazard a
restricted-source multi-leg realization carried. Recognition packages it as an ordinary
single-writer `Transact`; op-conversion routes it to the changelog store, and reads fold the
changelog densely (`StoreDenseRead`). The per-accumulator value-`Case` is value-selecting inside
the writer lambda, compiled to the **value-preserving `filter_values` union-of-restricts**
(`⧺ᵢ filter_values(π̂ᵢ) ≫ eᵢ`; `Builtin::FilterValues` → the `Filter` tile op, flat-merged with
`UnionOperator::new_flat`) — an off-path arm is never evaluated, so a **partial op** (`//`) in a
written value never faults at a guard-rejected position. See
`../../interpreter/design-operators.md`.

Both a **finite** loop and an **async** (streaming) source drive an induction accumulator — the
model treats a finite domain as a stream that terminates (§Liveness) — and every induction accumulator
uses one realization: the changelog `InductionStore`. Plain, conditional, and feed-carrying loops
over finite or async extents all route through it. The
driver reads its source by absolute domain position (async domains arrive unordered), reclaims the
consumed prefix as it advances, and carries reply feeds as taps tagged `` `fired ``/`` `idle `` — see
[*Induction stores as a changelog*](../../interpreter/design-operators.md#induction-stores-as-a-changelog-inductionstore-and-storedenseread).

The value-`Case` positions ride the same union-of-restricts:

- **Scalar / compute-typed selection** (a ternary, a per-key merge inside a decision body)
  — *implemented* (`lambda_elim::build_value_case_cform`): restricts of gated one-shot lifts over
  the `UIntRange(1)` driver, extracted by the rewrite itself —
  `((unit | π̂₀ ≫ const 𝑒₀) ⧺ … ⧺ (unit | π̂ₙ ≫ const 𝑒ₙ), 𝑒ₙ) ▷ final_or_default` — exhaustive by
  the trailing `true` arm, so the union has exactly one element and the outer type is unchanged.
  The gate is constant in the driver element; the existing `Restrict` masks the extent by the
  constant boolean directly (no new runtime capability).
- **Data-typed selection** (`zs = xs if c else ys`) — *implemented*
  (`planning::conditionals`, after `lambda_elim` leaves the `Case` standing): each arm's whole
  collection restricted by a constant-in-element gate, unioned. Which union depends on whether
  the site names a witness. Arms over **distinct** domains do — the `Case` is a Σ (see
  [type-inference.md §4.6](type-inference.md#46-data-vs-compute-functions))
  — so the legs live over different index sets, and the union is a `Realized` node typed as the
  sum, each leg the sum's body at one candidate, so no mention of it has to be rewritten. Arms
  over **one** domain 𝐷 name none: first-match keeps the legs' supports disjoint, so the union is
  a `DisjointJoin` at `𝐷 ⤇ 𝑉`, and a coproduct domain there would be a claim every consumer's
  𝐷-shaped demand had to undo
  ([ir.md](ir.md), "`Copair` and `DisjointJoin` — two collection-combining operations, not one").
  `elif` chains flatten to one N-choice partition first. A conditional collection is consumed —
  aggregate, program result, or comprehension — by one rule: the sum pins the consumer's kind
  variable, so the result is a sum over the same witness
  (type-inference.md, "Consuming a sum: pinning the consumer's kind").
- **Source-less conditional feeds** (`if c: o << 1 else: o << 2` outside any loop) — *implemented*
  (`channelize`): each feeding guard arm becomes a gated one-shot lift
  `λ __unused : {Unit | π̂ᵢ} → 𝑣ᵢ`, one channel per arm. A feeding `match` arm becomes
  `` (λ __unused : Unit → 𝑠) ≫ variant_project(`𝑡ᵢ) ≫ (λ 𝑥ᵢ → 𝑣ᵢ) ``: the scrutinee as a one-row
  collection, restricted to the row carrying the arm's tag, so the arm's payload binder reads the
  projection over a domain rather than a scalar. A `case _` arm is the gated lift, on the
  complement of the tag tests before it. A gate reading a value the channel's type cannot state
  gates the fed value instead ([A condition the channel's type cannot
  state](#a-condition-the-channels-type-cannot-state)).
- **Loop-sourced conditional feeds** (`if c: good << i else: bad << i` in a `for` body) —
  *implemented* (`channelize`): each feeding arm becomes a channel over the iteration source
  restricted to that arm's first-match predicate, rather than the gated `Unit` lift above. One
  `Case` fans out once per deferred collection it feeds, and each pass leaves the arms it did
  not take (`channelize`'s `residual_after_fanout`), so two defers fed from complementary arms
  are two channels over one conditional. An arm is a statement spine: a feed's value and its
  restriction each take the `let`s ahead of the feed they read, each feed is a site of its own, and a conditional inside the arm adds its
  first-match predicate to the restriction of each feed in it. The fan-out reads a pattern arm
  through the tag-to-guard rewrite, which puts `variant_is` in the arm's refinement predicate
  and `variant_project` in its channel value; the rewrite runs on a copy, so the arm in the
  tree keeps its scrutinee and its pattern for the next defer's pass to read. A restriction
  reading a value the channel's type cannot state gates the arm's values over the unrestricted
  source instead ([A condition the channel's type cannot
  state](#a-condition-the-channels-type-cannot-state)).

  A conditional feed in a loop has **two representations**, chosen by whether the loop carries a
  mutable variable. A loop that does reaches `mut_elim`, where a feed becomes a `__to_<defer>_<n>`
  tap on the writer's decision record whose `fire` is the arm's guard conjunction
  (`Name::defer_tap_field`), and the `Case` is never fanned out. A loop that does not has only the
  per-arm channels above. Extending one leaves the other's cases uncovered.
- **Comprehension over / with a conditional** — *implemented*. A conditional **element**
  (`[a if g(x) else b for x in xs]`) stays a value `Case` in the element's lambda, and lambda
  elimination compiles it as it compiles every per-element conditional:
  `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)`, a disjoint join over the element stream. Under an enclosing
  comprehension or loop, the element stream is the pair of the enclosing and the inner binder, so
  a gate may read either.

  A conditional **source** (`[e for x in (xs if c else ys)]`) needs no lowering rule at all: it is
  an ordinary consumption, and the comprehension's result is the sum bound back over the witness
  it named. What makes that work is the witness carrying its own binder
  (type-inference.md, "A binder is minted where a scope needs one"), which is what lets the
  index term and its collection name one witness consistently; a source `Case` therefore needs
  no floating out of the map, and a let-bound or UDF-parameter conditional works like a literal
  one.
- **Bound-then-used values in a loop feed** (`x = 𝑒₁ if 𝑝 else 𝑒₂; o << f(x)`) — **not implemented**
  (case-float in the loop-body / feed path, distinct from the comprehension forms above):
  `𝐶[Case{[𝑔ᵢ → 𝑒ᵢ]}] → Case{[𝑔ᵢ → 𝐶[𝑒ᵢ]]}` (sound by purity) then the channel fan-out generalized
  from feed-arms to value-arms — only the fed context duplicates, never the loop.

### General in-transaction conditionals (and conditional writes)

A `with begin():` block admits `if`/`elif`/`else`, multiple sibling `if` guards, and `match`
dispatch, compiled by a uniform **path-based** walk (`mut_elim::WriterWalk`, the walk a mutation
loop's body takes too). A `match` reaches the walk as a guard-`Case`: the phase rewrites its arms to
`variant_is` tests at the strip (`ccl_utils::statement_tag_cases_to_guards`), so an arm is a path
like any other.

A **path** is one straight-line route through the block's branch structure: the statements a single
execution runs, given a choice of arm at every branch it passes through. Nested and sibling
conditionals multiply, so a block with two independent `if`s has four paths. Each path
carries a **path condition** — the conjunction of the guards it took, each `elif` guard first-match
adjusted (`π̂ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁`). A path condition is a `Bool` expression over the
transaction's *snapshot* alone — resolved through whatever the path has already written
(read-your-writes), but never reading a later commit tick, which is what keeps the whole transaction
one serialization point. The block's **spine** — the statements outside every
`if` — is the path condition `true`; descending into an arm narrows it to `path ∧ π̂`. The walk
builds the conjunction from the inside out: a path `𝑝` within the arm leaves it as
`Case[π̂ → 𝑝; true → false]`, so `𝑝` is evaluated only where `π̂` holds. Paths are
mutually exclusive and, taken together with the implicit empty arm of a guard that matches nothing,
exhaustive: exactly one path runs per transaction.

Paths are a *compile-time* enumeration, not a runtime branch: the walk visits every path and emits
one decision, whose per-key write and per-tap `` `fired ``/`` `idle `` tags are each that write's
or tap's own path condition — so every path is evaluated in one straight-line writer body and one
transaction is still one decision. Walking a block threads the read-your-writes environment, each
arm recording its paths relative to itself, and the block denotes
`snapshot ⇒ {writes: {𝑘: …}, __to_<defer>*}` (`ccl_utils::writer_decision`) where:

- **each written key fires on the disjunction of the path-conditions of its writes**
  (`ccl_utils::disjoin`). A spine write's path is `true`, so a write beside a guard writes
  unconditionally: **a guard scopes only its own arm's writes**, not the whole transaction. A
  deny, `if 𝑝: x := 𝑒` with `𝑝` false, writes nothing, and takes its tick all the same
  ([Every transaction takes a tick](#every-transaction-takes-a-tick)).
- **each written key's value is rejoined as a `Case`** over the branch structure, for the reads
  after it (read-your-writes; a branch that does not write a key contributes its snapshot value).
  The write itself fires only on the paths that write the key, so a key a path leaves alone is
  not written for it. A key the block never reads has no snapshot to contribute, and none is
  needed: it is rejoined as its tap, `` `fired(𝑣) `` from a branch that writes `𝑣` and `` `idle ``
  from one that does not (`WriterWalk::held_as_taps`), and the write reads its value off the tap.
  An unconditional write never enters a `Case` (it stays a bare write); cross-key routing
  (`if 𝑝: a := … else: b := …`) routes each key per path.

The per-key merges are value-selecting `Case`s over the snapshot inside the writer lambda, compiled
to the **value-preserving `filter_values` union-of-restricts** (`⧺ᵢ filter_values(π̂ᵢ) ≫ eᵢ`; the
retired eager `FunctionDef::Select` is gone) — so a **partial op** (`//`, `%`) in a merge value is
evaluated only where its guard holds, never at a rejected position. The walk emits **one decision
variant per writer site**, and a site runs any number of transactions. The walk does not split a
block's paths into writer sites of their own: per-path writer sites are unsound (a path predicate
reads the snapshot, which exists only at the commit tick; one `begin()` is one serialization point;
multi-key read-your-writes needs one snapshot and one write-set).

A conditional feed under genuine cross-key *routing* fires only on its own route. A feed under one
arm would otherwise ride the transaction's (broader) commit and over-fire on a sibling route's
commit, so a tap's value is `` {`fired{𝑉} | `idle} `` (`V_FIRED`): the fed value on the positions its
own control-flow path admits, `` `idle `` on the rest. The commit engine (`body_decision_at`) reads
the tag and appends the tap only where it is `` `fired ``. A single-guard feed (`if 𝑝: w; out << 𝑒`,
path == commit) and a spine feed wrap unconditionally, since every position the decision exists at is
one they fire at.

The tag rather than a companion `Bool` is what lets a tap value be **domain-restricted**. A gate
beside a same-position value obliges the value to answer wherever the record commits; a `match` arm's
payload is a `variant_project`, which restricts the domain rather than answering over it, so a fed
value reading the payload answers on its own arm's positions only. Under the tag those are the
`` `fired `` positions and the value is asked for nowhere else, so `` out << v `` inside
`` case `data(v): `` compiles beside an accumulator the other arms write.

A writer waits for the initial value of every cell in its static read and write sets, including
a cell it replaces without reading. This startup dependency adds no conflict during validation.
See [Writer startup](../../interpreter/design-operators.md#ready-transaction-decisions).

A key joins the read set when the block reads it or needs its snapshot to reconstruct a
projected write (`transact_phase::txn_keys`). A read after a write can still use the snapshot
on a path that skipped that write. A conditional whole assignment that never reads the key
can stay write-only because
a path that leaves it alone writes nothing to it, so a commit to it by another transaction does not
make this one stale.

**A leading deny is ordinary.** When a site's first transaction denies (matches no writing/feeding
guard), the store's first write falls to a later tick, which no read has to accommodate: a
transaction that reads may take its tick before any write and see the seed, and `await_final`
reduces the whole history whatever order the commits land in
(`tx_if_elif_leading_deny`).

**An off-path partial op cannot fault.** Both induction and transaction value-`Case`s compile through
the lazy `filter_values` union-of-restricts, so a guard-protected `//`/`%` is never evaluated on the
path its guard excludes.

## Not yet implemented

The accepted design that the compiler does not build yet, in the order it is to land. Each item is
marked where this document describes it, and the spec marks its rules **[Decided]**.

1. **`OnceMap`**, on the representation feeds use, with each key defined once, totality proved from
   the declaring scope's code, and a lookup typed `𝑉` ([Deferred
   collections](#deferred-collections)). `std::http::serve`'s `respond` then takes the map
   ([Sinks](#sinks)).
2. **Transaction deadlines**, raising `std::txn::GaveUp`
   ([Transaction outcomes](#transaction-outcomes)).
3. **Allocated cells**: `Ref::new`, `Pin`, reference counting, and the rejection of a cycle in the
   type graph of cells ([Cells](#cells), [Unvalidated keys](#unvalidated-keys),
   [Garbage collection](#garbage-collection)). Footprints then name allocation sites, and a
   transaction that reads a `Ref` from a cell needs a reconnaissance step
   ([References read from cells](#references-read-from-cells)).
4. **Deferred materialized views**, maintained after commit from `history(𝑥)`
   ([Deferred materialized views](#deferred-materialized-views),
   [history and await_final](#history-and-await_final)).
5. **In-transaction materialized views outside the implemented fragment**: the views
   [Where it departs](incremental.md#where-it-departs) lists, including a maximum over a whole
   cell and an unkeyed product ([Rejected views and writes](#rejected-views-and-writes)).
6. **Validated keys**: version-indexed type declarations, the cast out of a transaction, and the
   obligations a write puts on dependent cells, module-local keys first ([Versions and
   version-indexed types](#versions-and-version-indexed-types), [Validated keys](#validated-keys),
   [Invariants over cell contents](#invariants-over-cell-contents), and the plan in [Future
   work](#validated-keys-1)).

Outside that order:

- The paths the spec's **[Interim]** notes exclude from [projected
  writes](../../../docs/chl-spec.md#projected-writes) and
  [loans](../../../docs/chl-spec.md#places-and-values).
- Footprint elisions beyond the store partition and entry validation ([Elisions](#elisions)).
- In-place update under native code generation
  ([Performance under native code generation](#performance-under-native-code-generation)).
- A bound-then-used conditional value in a loop feed ([Value-selecting `Case` and conditional
  induction writes](#value-selecting-case-and-conditional-induction-writes)).
- Inferring a written realm, `Transaction(_)`. The clause takes the one realm that the
  definition's transaction requirements name, or that the requirements of the function supplied at
  a written function type name ([Realms](#realms)). The compiler resolves a capability where it
  reads one, so a requirement's realm never reaches the clause. Building it needs capabilities
  pushed along their edges, as type bounds are.
- Naming a transaction, below.

### `with t = begin():` transaction handle

**Not implemented.** `with t = begin():` names the block's transaction, and `requires t:
Transaction` names a caller's ([8.7 Transactions as contextual
parameters](../../../docs/chl-spec.md#87-transactions-as-contextual-parameters)). Lowering rejects
both today. The name is the position term a mutable collection's type would need to name its key set
at a position ([A mutable collection's key set varies with the
position](#a-mutable-collections-key-set-varies-with-the-position)).

## Future work

The design leaves these out. Each is a candidate for a later revision.

- **`while` loops** — a letrec binding over a condition-bounded prefix of `Nat`; the self-ceiling
  domain is a new *domain*, not a new construct.
- **Append-only mutable collections** — an `Appendable` collection as a letrec binding, its
  commit stream being the collection's history. A keyed write overwrites; an append needs the
  domain to grow with the history.
- **History access at chosen positions** — `get_prev_*` generalized to user-facing reads at an
  explicit position, which the transaction handle names. `history(𝑥)` gives a cell's whole history
  ([history and await_final](#history-and-await_final)).
- **Recursively-defined values** generally — the `LetRec` node and causality check are the general
  mechanism; only loop-planning patterns need to grow.

### Validated keys

Refinements that read cells, through version-indexed types, and the obligations they put on writes
([Versions and version-indexed types](#versions-and-version-indexed-types), [Validated
keys](#validated-keys), [Invariants over cell contents](#invariants-over-cell-contents)). They land
in two parts. Module-local validated keys come first: a refinement mentions only its module's cells,
and each obligation is discharged by the commit point of the transaction that creates it, by a
compensating write, a guard, the transaction's own writes or an index, or the program is rejected.
No runtime check is inserted. Cross-module validated keys follow. A deletion can no longer see every
dependent, so the program reads a system-maintained reference count, `refs(𝑆)`, built on the
reference counting of allocated cells ([Garbage collection](#garbage-collection)), as an explicit
guard, or the deletion is rejected. The required cast out of a transaction ([Leaving a
transaction](#leaving-a-transaction)) lands with the first part.

### Tracing garbage collection

Reference counting reclaims no cell on a cycle, so the compiler rejects every cycle in the type
graph of cells. A tracing collector admits them. Tracing is confined to the cyclic components of the
type graph, starting from cells whose count decreased without reaching zero, and `@NoTrace` asserts
that a cell lies in no cyclic component ([Cycle collection](#cycle-collection)).

### User-defined projections

Field access `.f`, lookup `[k]` and `to_mut` (`*`) are the built-in projections: each yields a
place rather than returning a value. Programs will define projections, as Hylo's subscripts do, and
the design of the form is not written. A definition would map a place to a place, as in
`proj f_at(xs, i): xs[i].f`, used as `ys.f_at[i]` on `ys: Mut(List({f: Int}))`. A projection might
instead be a function with an effect or a capability, which would make it an ordinary function
rather than a separate concept.

### Materialized views with parameters

A view takes no parameters (`() ⇒ 𝑉 requires Transaction`), so a materialized view holds one value.
A view with parameters, such as `orders_for(u: UserId)`, could be materialized only for the
arguments that are read, as Noria does: the value for an argument is computed by an upquery on its
first read, maintained incrementally after that, and can be evicted. With it, `@Materialize`
applies to functions that take parameters as well as to views, and the names for the two need
choosing.

### Termination checking

A read of the final value of a history or a deferred collection whose contributors never finish,
and a cell write of a value that is never final (`c := stdin::lines()`), never complete. A check
that rejects them waits until the system is more mature.

### Other merge laws

Feeds and `OnceMap`s are instances of LVars: contributions are joins in a lattice, and a pointwise
read is a threshold read ([Reads](#reads)). Other laws, such as a maximum or the Z-sets of DBSP,
could join them, and a materialized view could then be a value.

### Borrowing a point of a deferred collection

`&m[k]` would lend one entry of a `OnceMap` for its callee to define, as `&xs[i]` lends one element
of a `Mut`. The parameter needs a type that `Mut` does not supply, such as `Defer(𝑉)`, a place that
holds a `𝑉` defined once:

```python
def set_to_1(v: Defer(Int)):
    v = 1

m: OnceMap(Int, Int)
set_to_1(&m[0])
```

With `Defer`, `OnceMap(𝐾, 𝑉)` could be `FullMap(𝐾, Defer(𝑉))`, and `Feed(𝑇)` could be
`_ ⤇ Defer(𝑇)`, where `_` is a domain that inference fixes per feed, neither universally quantified
nor a `Σ`. Whether the model is useful, and whether it is the right one, is not settled.

### Keys of captured contributions called from another module

A `def` that appends to a feed its module declares, called from another module, contributes at the
caller's call site ([Which contributions participate](#which-contributions-participate)). How those
keys are formed, and what a reload that adds or removes such a call does to them, is not written.

### Classifying writes

Membership in a key set is the one predicate the compiler classifies as monotone in its read set
without a solver query ([Which writes create an obligation](#which-writes-create-an-obligation)).
Built-in rules for further shapes, such as negated membership or a comparison against a numeric
cell, would replace z3 queries with checks of predictable cost.

### Declared invariants

Cell contents could carry invariants beyond refinements and views, letting the compiler check
explicit boundaries and admit more elisions (Bailis et al., VLDB 2015; Gotsman et al., POPL 2016).

### Prior work on static restrict

Branded indices (Kiselyov & Shan) and GhostCell prove validity for one collection over one scope,
without deletion against persistent dependents. A literature search for statically checked
referential integrity waits for the full design and implementation of validated keys.

### Lowering `Ref`

Native code might lower `heap_𝜌[r]` to a pointer dereference, with `Addr_𝜌` as the address and no
materialized index, under MVCC versioning of the cells.

### Reloads that widen footprints

A reload may re-plan other modules, or stay within declared footprints
([Across modules](#across-modules)). The rule is not written.

## References

The review walkthrough of the design half of this document, with the notes taken during it, is a
page in Cambra's claude.ai organization: <https://claude.ai/artifact/Fu13L3Jr1Dhn7c7ULjoqQu>.

Citations are from memory. Confirm venue and year before quoting.

- Racordon, Shabalin, Zheng, Abrahams, Saeta. "Implementation Strategies for Mutable Value
  Semantics." *Journal of Object Technology*, 2022.
- Reinking, Xie, de Moura, Leijen. "Perceus: Garbage Free Reference Counting with Reuse." PLDI
  2021.
- Bacon, Rajan. "Concurrent Cycle Collection in Reference Counted Systems." ECOOP 2001.
- Hirzel, Diwan, Hertz. "Connectivity-Based Garbage Collection." OOPSLA 2003.
- Deutsch, Bobrow. "An Efficient, Incremental, Automatic Garbage Collector." CACM 1976.
- Arvind, Nikhil, Pingali. "I-Structures: Data Structures for Parallel Computing." TOPLAS 1989.
- Kuper, Newton. "LVars: Lattice-Based Data Structures for Deterministic Parallelism." FHPC 2013.
- Budiu, McSherry, Ryzhyk, Tannen. "DBSP: Automatic Incremental View Maintenance for Rich Query
  Languages." VLDB 2023.
- Kiselyov, Shan. "Lightweight Static Capabilities." PLPV 2006.
- Yanovski, Dang, Jung, Dreyer. "GhostCell: Separating Permissions from Data in Rust." ICFP 2021.
- Thomson, Diamond, Weng, Ren, Shao, Abadi. "Calvin: Fast Distributed Transactions for
  Partitioned Database Systems." SIGMOD 2012.
- Shasha, Llirbat, Simon, Valduriez. "Transaction Chopping: Algorithms and Performance Studies."
  TODS 1995.
- Bailis, Fekete, Franklin, Ghodsi, Hellerstein, Stoica. "Coordination Avoidance in Database
  Systems." VLDB 2015.
- Gotsman, Yang, Ferreira, Najafzadeh, Shapiro. "'Cause I'm Strong Enough: Reasoning about
  Consistency Choices in Distributed Systems." POPL 2016.
- Gjengset, Schwarzkopf, Behrens, Araújo, Ek, Kohler, Kaashoek, Morris. "Noria: Dynamic,
  Partially-Stateful Data-Flow for High-Performance Web Applications." OSDI 2018.
- Warszawski, Bailis. "ACIDRain: Concurrency-Related Attacks on Database-Backed Web
  Applications." SIGMOD 2017.
