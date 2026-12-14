# Cambra

Cambra is a programming language that implements a new programming paradigm.
It abstracts over concepts like memory, threads, connections, filesystems, and databases, enabling programmers to focus on the logic of their program, non-functional requirements, and high-level architectural decisions.

This document is the guided tour: the language's important features, the architecture underneath them, and how the two connect. It sits between the [README](../README.md) (what Cambra is and why it exists) and the deep documents — the [CHL specification](chl-spec.md), the [operational semantics](operational-semantics/summary.md), and the per-module design docs indexed in [src/design.md](../src/design.md).

## How to read this document

**Unmarked text describes what the compiler implements today.** Everything aspirational carries a marker:

- **[Planned]** — well-understood, near-term work.
- **[Decided]** — a recorded design decision, not yet implemented.
- **[Sketched]** — an in-progress sketch; expect it to change. (The [spec](chl-spec.md) spells this marker **[Tentative]**.)
- **[Open]** — a known question with no answer yet.

When in doubt, [demo-programs.md](demo-programs.md) is the ground truth: every claim about "what runs" is pinned there by an executable program and a test.

## The shape of Cambra

A Cambra program passes through three layers:

1. **CHL** (Cambra High-level Language) — the surface syntax a programmer writes.
    - The syntax is inspired by Python.
    - The language has a powerful, structural type system.
    - Formal verification is supported through SMT-checked static assertions. *[Sketched]*
    - Collections and functions are first class (lambdas, comprehensions, generators).
    - Concurrency and parallelism are the default. *[Decided]*
    - Durable state *[Sketched]* and transactions are built in.
2. **CCL** (Cambra Core Language) — the small core CHL lowers into: literals, variables, tuples, records, collections, lambdas, let-bindings, application, aggregates, and recursion. CCL is pure and referentially transparent — CHL's impure surface forms (`:=` mutation, `<<` feeds) are compiled away into pure recursion over time domains, so every CCL node denotes a value. After inference every node carries a type. This is the language's reasoning surface: type checking, optimization, planning, and program comparison all happen here.
3. **Dataflow runtime** — CCL is converted into a graph of _operators_ implementing a producer/consumer interface; a scheduler drives the graph with streaming dataflow semantics. Parallelization *[Sketched]*, vectorization, pipelining, transactionality, and durability *[Sketched]* ([durability.md](durability.md)) are properties of the execution model rather than features provided in libraries.

Programs are run on the Cambra engine, which compiles and executes CHL programs. This engine provides the operational tooling to interact with a CHL program:
- An **Inspector** to observe and debug running programs.
- Commands to run and kill programs. *[Open]*
- The ability to create a **branch** of a running program, cloning its state and running a new program version using that cloned state. *[Open]*

## The language

### Types: inference and refinement

CHL supports full type inference, so all type annotations are optional. Its type system brings together **structural subtyping** ("if it has the right shape, it works"), [**nominal types**](../src/ccl/design/nominal-types.md) ("types are the same only if they're the same-named thing"), and **refinement types** ("a type such that its terms satisfy a given predicate"). The type checker is a constraint-based inference engine over the whole program — emission, solving, and coalescing are described in [src/ccl/design/type-inference.md](../src/ccl/design/type-inference.md). Base vocabulary: `Int`, `Bool`, `String`, unit, `List(T)`, tuples, records, variants (AKA "sum types" or "enums" — written `` {`some{Int} | `none} ``, constructed `` `tag(payload) ``, matched with `match` — [docs/chl-spec.md](chl-spec.md#65-variants)), and functions. A capitalized `=` binding is a **type alias** — `Cents = Int` — which names an existing type rather than making a new one, so it is interchangeable with what it names in every position ([docs/chl-spec.md](chl-spec.md#67-type-alias-statements)).

**Refinement types** look like this: `{𝑥: 𝑇 | 𝑝(𝑥)}` — a value of the base type for which a
predicate holds. The CHL spelling is `{T where p(_)}`, which drops the named binder in favour of
`_` for the refined value ([docs/chl-spec.md](chl-spec.md#64-refinement-syntax)). It parses,
lowers, and is checked against the value it annotates. The checker discharges a predicate over a
literal: `x: {Int where _ >= 0} = 7` compiles and `= -7` does not. A parameter's refinement is
discharged at each call (`tests/programs/refinement/`). Arithmetic carries no refinement, so
`a + 1` is an `Int` whatever `a`'s refinement is, and an annotation that needs a predicate of it
fails (`pi_type_scope` in `tests/it/compilation_pipeline/type_annotations.rs`). Built-ins like
`groupby` produce refined types internally. Verifiable, whole-application contracts expressed
through refinements are the driving design direction rather than a current capability. The
`{𝑥: 𝑇 | 𝑝(𝑥)}` form above is the internal notation, because a dependent codomain refinement names
the binder it closes over, so compiler output and the CCL design docs show it.

### Functions

Functions are defined like in Python, with optional type annotations. They are first-class, and capture their environment lexically. Every function takes exactly **one** argument (*[Decided]*) whose product structure carries the arity: an n-parameter function is a function on a tuple, and a keyword-argument function is a function on a record — `f(x=1, y=2)` *is* `f` applied to the record `(x=1, y=2)`. Curried functions are supported, but not considered best practice.

For example:

```python
def repeat(xs, y: String) => String:
    z := ""
    for x in xs:
        z += y
    z  # the body's last expression is its value; `return` is [Planned]

repeat([1, 2, 3], "ab")  # "ababab"
```

A `Mut(_)` parameter gives a function access to its caller's mutable variable. Mutable variables
flow into calls but cannot be returned or stored in data structures
([mutability](../src/ccl/design/mutability.md)). A function may capture a root cell and
write it inside a `with begin():` block, or require the transaction of its caller.

### Function requirements and effects

A function's type records what a call requires from its context and what it causes besides its
result. `requires Transaction` permits a function to read or write transactional state in its
caller's transaction. `causes WriteCell(stock)` names a write to `stock`; `Raise(NotFound)` names an
exception. Inference propagates these capabilities through calls and discharges them at the
construct that supplies the context or handles the effect. They determine transaction footprints,
whether a module can be imported, and whether loop iterations need an order. The [capability
rules](chl-spec.md#69-capabilities) define written bounds and polymorphism over an argument's
capabilities.

### Collections are unordered

In CHL, collections have no inherent ordering. By default, a `for` loop's iterations may run in **any order, including in parallel**. The only way to sequence iterations is to create data dependencies between them. For example, using a mutable variable in a loop (`acc += i`) creates a data dependency from one iteration to the next, and that dependency serializes the loop according to its natural ordering. Transactions allow different iterations of a loop to operate on the same state without imposing a predefined order on them. This contract lets the runtime parallelize by default instead of by annotation.

Lists do carry an integer *addressing* structure (`xs[i]` is well-defined), but ordering is only observable when program logic depends on it. Similarly, sources have a real *arrival* order, which is the natural ordering when iterating them. 

> **Direction [Decided].** The target collections model is more nuanced: `Array` and `List` are genuinely ordered — their domain *is* a range, a sequencing domain totally ordered by construction — while `Set`, `Map`, and `Collection` stay unordered, and an order-dependent operation over them takes its ordering explicitly as a contextual `Ord` instance rather than fabricating one. Ordering is therefore derived from the domain's species, not stored per collection. Design of record: [src/ccl/design/collections.md](../src/ccl/design/collections.md).

> **Direction [Decided] — sequential and concurrent contexts.** Under
> [chl-proposal-sequencing.md](chl-proposal-sequencing.md#sequential-and-concurrent-contexts), a
> write to a `Mut` no longer orders a loop by itself. The context decides whether statements and
> loop iterations written one after another run in written order or concurrently. A module's top
> level is a concurrent context, and a function body is a sequential one.
> `with concurrency::sequential():` and `with concurrency::unlimited():` change the context of their
> bodies. A loop that writes a `Mut` declared outside it is an error in a concurrent context.

### Comprehensions and generators are the query language

Comprehensions and generators are CHL's primary collection-level construct — what `SELECT … FROM … WHERE …` is to SQL:

```python
[ (customer=u.name, total=o.amount)
  for u in users
  for o in orders
  if u.id == o.user_id ]
```

A comprehension denotes the bag of element evaluations over the cross-product of its `for` clauses, filtered by its `if` guards. A guard that depends only on outer variables *prunes* the inner product — a semantic requirement, not an optimization. Over an unbounded source the comprehension is streaming: it produces elements as inputs arrive.

A `def` whose body contains `yield` is a **generator function**: calling it produces the bag of yielded values, lazily, so a generator over `stdin::lines()` is an unbounded stream. Today the compiler restricts generator bodies to a single top-level `for` loop (general shapes are **[Planned]**).

The compiler recognises comprehension shapes and emits specialised dataflow: an equality guard between two clauses compiles to a **hash join** rather than a nested loop, and `for g in groupby(c, key)` produces a **keyed aggregate** dispatch. Users get query-planner behaviour from ordinary language constructs — there is no embedded query DSL to switch into.


### Sources, sinks, and feeds

Programs interact with the world through **sources** (`std::io::stdin`, `std::http` requests) and
through **sinks** (`std::io::stdout`, http responses).

Sources are simply collections of data that comes in from outside of the program.
As more data comes in to a source, its corresponding collection grows, and expressions defined over that collection can proceed with their computation.

Sinks are collections of data that go out of the program. They are defined as expressions over sources, and eventually compiled into terminal nodes in the program's dataflow graph.

CHL provides a primitive called **feeds** to make it ergonomic to define append-only collections
(such as sinks). Given a feed variable `d`, you can append data to it using `d << data`. Generators
(`yield`) are syntax sugar over feeds: a function with `yield`s has a hidden result-collection
variable, and each `yield` translates exactly to a feed append into that collection — so the
compiler query-plans generators and feeds uniformly. A feed is declared with no value,
`out: Feed(_)`. Place declarations are private; a module exports an ordinary read explicitly,
`pub values = out`. Feed and Mut are places. Places do not move or occur in stored data. Ordinary
value positions read their contents. `&` borrows a place for a call, and parameter modes infer from
writes, contributions and forwarding. Mutable borrows are exclusive; deferred borrows are shared. A
callback cannot outlive a captured place. The compiler checks this discipline before inlining
([Places](../src/ccl/design/mutability.md#feed-is-a-ccl-type)).

The APIs of library sources and sinks are **[Open]**.

### Mutability, time, and transactions

Cambra's model of state is **temporal functional mutation**: a mutable variable *is* a total function from a **sequencing domain** (a time axis) to a value — its **history**. "Mutation" is the incremental revelation of that function as the domain advances; "reading" is lookup at a time. Conceptually, nothing is ever overwritten — there is no concept of a mutable cell in CCL: the compiler eliminates every mutable write into a pure, well-founded recursive definition whose cycles all pass through *causal accessors* (values at a position depend only on strictly earlier positions). This model is documented in [src/ccl/design/mutability.md](../src/ccl/design/mutability.md); [mutability-walkthrough.md](mutability-walkthrough.md) is a conceptual tour of the same ground, following two programs from CHL to operators.

Mutability has two forms:
- **Inductive** mutability is an exclusive mutable variable over a statically-determined time domain. The time domain is all of the writes to that variable.
- **Transactional** mutability is the _only_ mechanism for shared, mutable state. The time domain is defined by an external oracle (the transaction engine), which establishes an atomic, serializable order of transactions at runtime.

At the CCL boundary, [places](../src/ccl/design/ir.md#borrow--a-place-argument) distinguish
references to mutable declarations from reads of the values they hold. A write or a call-duration
borrow carries a declaration root and a path of projections. Ordinary arguments read values.

The implemented surface:

```python
cnt := 0                       # mutable by the introducing operator; := writes, += is shorthand
cnt: Mut(Int) := 0             # optional annotation; value type inferred if omitted
balance: Cell(Int) := 0         # transactional storage over the commit order
```

`:=` is imperative assignment (in the Algol tradition); plain `=` is an immutable binding and never
mutates. Transactions are `with begin():` blocks: writes to root cells are legal only inside one,
all writes in a transaction commit atomically on exit, and reads inside a transaction see one
snapshot-consistent view. Sharing state across concurrent writers is a semantic commitment the
program must spell (`Cell(V)`). It's never inferred.

Mutability is still being implemented. See the [not-yet-implemented list](../src/ccl/design/mutability.md#not-yet-implemented) for the authoritative list.

Time domains are also what make **time-pinned views** meaningful: an aggregate over a live stream, restricted to elements before the reading transaction's time, is a well-defined "as of now" value (the README's rolling-revenue example) — and a materializable one, which the runtime may maintain incrementally. The substrate is in; the handle form it reads from is on the not-yet list above.

### Recursion

Cambra currently does not support recursion, but both function and collection recursion are **[Decided]**.

Self-referential *function* definitions have well-established semantics, and CHL will implement them accordingly.

Self-referential *collection* definitions solve an equation as a least fixpoint in the tradition of Datalog. The compiler's fixpoint substrate already exists: the mutability stack compiles histories and feed channels into guarded, causally-well-founded `letrec` groups. The north-star `reachability` program pins both fixpoint forms. See the spec for more details.

### Pattern matching and conditionals

`if`/`elif`/`else` (statement) and `e₁ if cond else e₂` (ternary) are implemented, with semantic non-strictness: a non-taken branch contributes nothing and need not be defined. `match`/`case` tag dispatch over a variant, or over a nominal type's constructors, is implemented too, and is the *same* first-match rule over the same IR node — an arm carries a tag pattern where an `if` carries a guard, which is why a tag test and a boolean guard will eventually sit on one arm with no new structure. Patterns are shallow: one tag per arm, no nesting, no literal patterns, no per-arm guard, and no expression form. Mechanism: [src/ccl/design/lowering.md](../src/ccl/design/lowering.md), "Variants and match".

### Currently omitted

`while` loops, floats, `%`/bit-shifts, classes, identity (`is`), and membership operators are omitted while we focus on the areas of highest technical risk. The spec's [reserved-for-future-work section](chl-spec.md) is the authoritative list. CHL resembles Python; it does not promise Python.

## Program Execution Pipeline

The phase order is implemented by `run_frontend` and `run_passes` in
[`ccl/context.rs`](../src/ccl/context.rs). This table is the navigation reference for the
pipeline; individual pass contracts belong to the linked design documents.

| Stage | Transformation |
| --- | --- |
| Load | `LoadedProgram::load`, before `run_frontend`: read the root and every module it imports or runs, parse each file to a recoverable CHL AST, and refuse module-graph cycles; see [loading](modules.md#loading) and [parser design](../chl-parser/design-chl-parser.md#stage-2--parser-parserrs). |
| Lower | CHL AST to CCL, with annotations and source attribution; see [lowering](../src/ccl/design/lowering.md). Each module lowers once, to a chain of its top-level statements; linking creates each shared import and each run as its own uniquified copy of its module's chain, the shared imports around the root and each run at its `run` statement; see [a module lowers once](modules.md#a-module-lowers-once). |
| Uniquify | Give term binders distinct identities so later passes substitute without capture; see [structured names](../src/ccl/design/ir.md#structured-names-and-α-uniquification-barendregt-convention). |
| A-normalize | `anf::run` names compound operands before inference. |
| Name mutable reads | `mut_read::run` gives mutable reads immutable names that refinements can reference. |
| Lower comprehensions | `comprehension::run` lowers each comprehension to its `cast`/`λ`/`▷` encoding. |
| Bind opaque outputs | `opaque_output::run` binds the body of each lambda that binds an opaque variable to `__output` under a barrier-variable annotation, and gives a `=> T` result's binding the same binder. |
| Infer | Infer types, specialize uses and validate the typed tree; see [type inference](../src/ccl/design/type-inference.md). Each module's check tree is inferred first, alone, and a failed check stops the compile; see [checking a module on its own](modules.md#checking-a-module-on-its-own). Every expression keeps its capabilities; read naming is undone before the post-inference pane. |
| Inline | Inline compute-function bindings, beta-reduce calls, and eliminate `raise` and `try` into outcomes and matches; see [inlining](../src/ccl/design/optimization.md#inlining-pass-cclinliners). |
| Eliminate transactions | `transact_phase::run` constructs transaction histories after keyed-write desugaring and value-type views. |
| Eliminate induction mutation | `mut_elim::run` constructs induction histories. |
| Erase refinements | `erase_refinements::run` drops every refinement except those on data function domains; see [refinement erasure](../src/ccl/design/optimization.md#refinement-erasure-cclerase_refinementsrs). |
| Channelize | `channelize::run` resolves deferred collections and feeds; see [mutability compilation](../src/ccl/design/mutability.md#compilation-pipeline). |
| Eliminate lambdas | Convert to point-free combinators; see [lambda elimination](../src/ccl/design/optimization.md#lambda-elimination-ccllambda_elimrs). |
| Plan | `planning::plan_loops` recognizes causal histories as `Transact`, then `planning::run` plans joins and iteration; see [planning](../src/ccl/design/optimization.md#planning-cclplanning). |
| Convert and subscribe | Build tile operators and subscribe output consumers; see [compilation](../src/ccl/design/optimization.md#compilation). |

Inference precedes inlining and mutability elimination, but follows A-normalization and mutable-read
naming. Diagnostics therefore refer to a tree that has already been rewritten, using the lowering
projection to recover source spans. Inlining exposes called writers before the mutability passes
process them. Channelization follows induction elimination so it can route feeds lifted from loops.

Loop recognition runs after lambda elimination and is part of `Phase::Planning`, not
a separate phase boundary. The recognized transaction or induction domain determines the runtime
engine during operator conversion. The detailed history contracts are owned by
[the mutability reference](../src/ccl/design/mutability.md#compilation-pipeline).

`compile_to` stops at a requested frontend phase and returns CCL; it does not build or subscribe
an operator graph. `compile_program` continues through planning, converts outputs and subscribes
their consumers. The scheduler then drives execution. The compiler's `Phase` names also identify
capture boundaries, so a named phase need not correspond to exactly one function call.

## The execution model

The runtime's formal model (in full: [operational-semantics/summary.md](operational-semantics/summary.md), definitions in [semantics.md](operational-semantics/semantics.md), a worked example in [example.md](operational-semantics/example.md)) rests on three concepts:

- **Extent** — the plain set of final values a term can take. No structure; just the answer space.
- **Tiling** — a *progress algebra* over a term's computation: every intermediate state is a **tile**, tiles combine when they cover non-overlapping parts of the computation, and combination only ever adds information. Tiles therefore have a natural progress order with a bottom element `⊥`.
- **Operator** — the runtime counterpart of a CCL function: a monotone map from input tiles to output tiles whose behaviour on terminal inputs matches the function's denotation.

A running program assigns each term a tile, starting at `⊥` and growing monotonically as dependencies deliver new tiles; the program terminates when no tile can be extended. **Guards** decompose tilings structurally — a consumer requests a portion of a producer's tile (projection), declares the region it will ever need (intent), and releases regions it is done with (obsolete), letting the producer **compact** released history into a summary. A **scheduler** orchestrates the graph, triggering sources and coordinating operators.

The headline properties fall out rather than being bolted on. Operators that are homomorphisms **stream**: each input tile transforms independently and merges into the output. Monotone growth is **incrementality**: a new order flowing into a revenue view extends tiles; nothing recomputes from scratch. Unordered-bag semantics plus data-dependency-only ordering is **parallelism**: the scheduler may run any non-dependent work concurrently. And early termination (an operator producing terminal output before its input completes) is what makes short-circuit semantics real at runtime rather than a source-level fiction.

## What the architecture buys

The connections between the layers above and the capabilities Cambra claims:

- **Query-planner behaviour for whole programs.** Because the entire application lives in one typed core with no component boundaries, the planner sees everything — a filter can be pushed across what would be an API boundary in a conventional stack, because there is no boundary.
- **Incremental views by construction.** Monotone tilings mean live aggregates are maintained, not recomputed. The materializable time-pinned view is the decided form of this — the history substrate is implemented, the transaction-handle read it needs is not yet (the ledger's `txn_kv` pins it).
- **Verification [Sketched].** A small referentially-transparent core plus a refinement-typed checker means a semantic predicate established at one point composes across the whole program. The machinery exists today; whole-application contracts on top of it are the driving direction.
- **Validation and program branching [Open].** Referential transparency makes program versions *syntactically comparable with well-defined semantics*, and temporal functional mutation makes state a value over time domains — *branchable and pinnable by construction*. Together they are the substrate for branching a running application — logic and state — exercising the branch under a realistic workload, and diffing behaviour. The design of record for that model is [/src/ccl/design/program-evolution.md](/src/ccl/design/program-evolution.md).
- **Hot reload [Partial].** A running program can be replaced by a new version of its source over the control port (`--control`): `/diff` reports how the two versions differ, at a pipeline phase the caller picks, and `/reload` swaps the program. The new version inherits the running one's sources and sinks, may add to them, and retires a route it stops serving, and keeps the operator behind every `Let` binding, store and iteration input whose computation is unchanged — the structural diff of the two versions' trees says which node of the new one stands where each node of the old one did, so a fold caught partway through a collection keeps its place; a variable whose logic the edit did touch resumes from the value it held. A variable that moves to another loop, or into or out of a transaction, keeps its value and counts positions in whatever it now iterates. The one refused reload is one that cannot take over the state: a variable the new version neither declares nor loads with `@LoadFrom`, one it declares or loads at a type the held value does not fit, one that would move a value between two declarations the source tells apart only by position, and the two load-specific cases — a spelling the running program declares more than once under one chain, and a spelling nothing holds. See [program-evolution.md](../src/ccl/design/program-evolution.md#state-takeover). Running two versions at once is not implemented.
- **Observability.** The compilation pipeline preserves a legible chain from source to running state. The program inspector (`--inspect-only`, `src/inspector_model/` and `src/inspector_server/`) serves one pane per compiler stage, and the operator graph as a terminal pane, for a program it compiles and does not run; under `--inspect` it serves those same panes for a program it runs, streams the values flowing through the operators over a `/api/live` websocket, and draws them in a `Values` pane.

## Feature status at a glance

| Feature | Status |
| --- | --- |
| Comprehensions, with hash-join and keyed-aggregate planning | Implemented |
| Streaming sources and sinks (`std::io::stdin`, `std::http`) | Implemented |
| Generator functions | Implemented (single-`for` bodies; general shapes **[Planned]**) |
| `:=` mutation and loop accumulators (induction histories) | Implemented |
| Transactions: `with begin():` over `Cell(V)` variables | Implemented; naming a transaction, `with t = begin():`, **[Decided]** |
| Aggregates | `sum`, `max`, `min` implemented; `count`/`avg`/`len` **[Planned]** |
| Refinement typing | `{T where p(_)}` annotations implemented; `assert` contracts **[Decided]** |
| Feed channels | `Feed(_)` declarations, `Feed(_)` parameters and `std::http` implemented |
| Function requirements and effects (`requires` / `causes`) | Implemented |
| Nominal types (`type`, constructors, methods), traits and instances | Implemented; recursive types, `@RenamedFrom` and nominal state across a reload **[Decided]** |
| Exceptions (`raise`, `try`/`except`) | Implemented |
| Modules (`import`, `run`, `param`, `pub`) and the std root | Implemented |
| `rec` fixpoint bindings | **[Decided]** |
| Collections-as-functions model | **[Decided]** — one representation (the data function `D ⤇ V`), five surface kinds; `Array`/`List`/`Collection` types implemented, `Map`/`Set` types and the operation layer landing (see [src/ccl/design/collections.md](../src/ccl/design/collections.md)) |
| `match` / `case` | Tag dispatch implemented; deeper patterns **[Tentative]** |
| Hot reload of a running program (`--control`) | Implemented for logic, endpoint changes, and state resume; running two versions at once is **[Open]** |
| `while`, floats, classes | Absent (see the spec) |

The [spec](chl-spec.md) carries the authoritative per-construct markers; [demo-programs.md](demo-programs.md) maps them to runnable programs and their blockers.

## Notation conventions

Design docs that mix CCL syntax with meta-theoretic variables (placeholders for any specific term, type, or predicate) italicize the placeholders using Unicode mathematical italic characters:

- Single-letter term/value metas: `𝑎` `𝑏` `𝑐` `𝑑` `𝑒` `𝑓` `𝑔` `ℎ` `𝑖` `𝑗` `𝑘` `𝑙` `𝑚` `𝑛` `𝑜` `𝑝` `𝑞` `𝑟` `𝑠` `𝑡` `𝑢` `𝑣` `𝑤` `𝑥` `𝑦` `𝑧` (U+1D44E–U+1D467, with `ℎ` at the legacy U+210E).
- Single-letter type metas: `𝐴` `𝐵` `𝐶` `𝐷` `𝐸` `𝐹` `𝐺` `𝐻` `𝐼` `𝐽` `𝐾` `𝐿` `𝑀` `𝑁` `𝑂` `𝑃` `𝑄` `𝑅` `𝑆` `𝑇` `𝑈` `𝑉` `𝑊` `𝑋` `𝑌` `𝑍` (U+1D434–U+1D44D).
- Digit subscripts: `₀` `₁` `₂` `₃` `₄` `₅` `₆` `₇` `₈` `₉` (U+2080–U+2089) for indexed variants like `𝐷₁`, `𝐶₂`.

Multi-character placeholders (`body`, `arg`, `param`, `predicate`, ...) and concrete identifiers (`xs`, `__gb_k`, `key_fn`, ...) stay upright. The convention applies to inline pseudo-code in backticks and to prose mentions; fenced code blocks (which represent literal source) stay in regular characters.

### Function types and terms

Cambra's `Type::Fun` has an optional binder name; the symbolic form distinguishes the two cases:

- `(𝑥: 𝐴) ⇒ 𝐵` — function type with named binder. `𝑥` is bound in `𝐵` and may be referenced by refinements or other types nested there.
- `𝐴 ⇒ 𝐵` — function type with no named binder. The codomain is independent of the argument value.

Refinement types use the standard subset-type notation `{𝑥: 𝑇 | 𝑝(𝑥)}`. The function-type arrow `⇒` is right-associative: `𝐴 ⇒ 𝐵 ⇒ 𝐶` parses as `𝐴 ⇒ (𝐵 ⇒ 𝐶)`.

At the term level: `λ 𝑥 → body` is a lambda (the `→` separates the binder from the body); `𝑎 ▷ 𝑓` is forward apply (`𝑓(𝑎)` with the argument first); `𝑓 ≫ 𝑔` is forward compose (`λ 𝑥 → 𝑔(𝑓(𝑥))`).

The two arrows are deliberately distinct: `⇒` is the type arrow, `→` is the term-level lambda separator. Don't mix them.

## Where to go next

- [chl-spec.md](chl-spec.md) — the surface language, construct by construct, with the full status-marker discipline.
- [operational-semantics/summary.md](operational-semantics/summary.md) — the runtime model in two pages; [semantics.md](operational-semantics/semantics.md) for the formal definitions.
- [demo-programs.md](demo-programs.md) — runnable programs mapped to status: what works, what's blocked, and on what.
- [configuration.md](configuration.md) — how configuration and secrets reach a program, as keys in a config realm that every version reads and only the control port writes. *[Sketched]*
- [src/design.md](../src/design.md) — source layout and the index of per-module design docs.
- [editors/README.md](../editors/README.md) — syntax highlighting for `.cambra` files in VS Code
  and Neovim.
