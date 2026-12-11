# Guarded work

Status: open. This document records an investigation and the discussion around it. It decides
nothing, and nothing in it is built.

A program that the checker accepts can fail at run time in work that a condition guards. The
checker proves a partial operation, such as `//` by a divisor that a guard proves nonzero, only on
the paths that the semantics evaluates. The compiled program also computes some guarded work on
other paths. Where that work holds a partial operation, the run fails in an evaluation that the
semantics never performs.

The spec states a definedness rule, not an evaluation order. Operands after the prefix that decides
`and` or `or` need not be defined
([3.5 Short-circuit `not`, `and`, `or`](../../docs/chl-spec.md#35-short-circuit-not-and-or)).
Guards after the selected branch need not be defined, and unselected blocks contribute no effects
([4.5 `if` / `elif` / `else`](../../docs/chl-spec.md#45-if--elif--else)). The order in which pure
subexpressions evaluate is not specified
([Evaluation order is unspecified](../../docs/chl-spec.md#evaluation-order-is-unspecified)). So the
spec permits computing untaken work, and it forbids failing because of it. Untaken work also costs
time, and over a live source it retains that source's input while the source stays open.

The question that decides between the options below is open: must guarded work on a path that the
semantics does not take only never fail, or must it also never run?

## Context

The observations are at the head of the partiality stack, commit `466d3cf0`, which is not on main.
These pull requests bear on it:

| PR | Change |
|---|---|
| #1064 | `Int` holds an integer of any size. |
| #1070 | A fused program reads values computed outside it as inputs (`Parser::outside`, `operator_conversion::with_outside_values`). |
| #1068 | The checker types a branch under its guard. A right operand of `and` or `or` that may fail is computed only where the left operand leaves the result open. The failure this document is about is pinned as `bug_a_comprehension_reading_no_row_is_computed_where_no_row_takes_its_arm` in `tests/it/compilation_pipeline/conditionals.rs`. |
| #1069 | `//` requires a provably nonzero divisor, so a division by zero at run time comes from an evaluation that the semantics does not perform. |
| #1090 | Writes and feeds in guards and in `and`/`or` operands happen only where the semantics evaluates them. |
| #1066 | The faults design, not built: a fault stalls its region rather than ending the process, and "any other evaluation of an unselected operand discards its faults". |

## What the compiled program computes

### A conditional's value

A value-selecting `if`/`elif`/`else` compiles in one of two shapes
([Conditional expressions and filters](../ccl/design/optimization.md#conditional-expressions-and-filters)).
Inside a lambda it becomes a `DisjointJoin` of arms. Each arm filters the rows by the arm's
first-match predicate `π̂ᵢ` with `filter_values`, then computes the arm's value. In value position
outside a lambda, `lambda_elim::build_value_case_cform` compiles it to the C-form:

```
(⧺ᵢ const(eᵢ) : {UIntRange(1) | π̂ᵢ} ⤇ V,  eₙ) ▷ final_or_default
```

`flatten_trailing_value_case` first flattens a ternary nested in an `else` into the same chain.
Arm 𝑖 restricts a one-row driver by its predicate `π̂ᵢ`. `MapResultToConst` does not pull the arm's
constant `eᵢ` where the restriction leaves no live row (its `apply`, "Laziness — do not evaluate an
off-path arm"). `ExtractFinal` pulls the default `eₙ` only when its source finishes with no live
position (`ExtractFinal::pull_default`), which the exhaustive partition rules out.

A `DisjointJoin` whose arms are element-wise chains fuses into the enclosing program as a `Case`
instruction
([A conditional in an element-wise chain](../ccl/design/optimization.md#a-conditional-in-an-element-wise-chain)).
Its arms are tried in order, and each runs only on the rows that no earlier arm took
([Conditional programs](design-operators.md#conditional-programs)).

So the work of a branch body that reads the row runs only where the branch is taken.

### Work that reads no row

Lambda elimination lifts a computation that reads no row of its branch out of the branch as
`𝑋 ▷ const`. When `𝑋` holds an aggregation, operator conversion gives it a pipeline of its own. A
pipeline runs when its sources deliver, whether or not any reader pulls its output. So `𝑋` runs
even where `MapResultToConst` never pulls it.

A fused program reads a value computed outside it, such as `xs ▷ sum`, as one more input (#1070).
`with_outside_values` pairs that value with every row of the program's input through a
`MapResultToConst` in `ZipRight` mode. An expression with no input reads it through
`MapResult(MakeRecord{o0: …}, …)`. Either way the value is computed before the program runs, even
where only an untaken arm of the program reads it.

### `and` and `or`

Three rules compile a right operand so that it is computed only where the left operand leaves the
result open:

- In a fused program, `Parser::short_circuit` (#1068) moves a right operand that may fail into a
  `Case` instruction: `[𝑎 → 𝑏; else → false]` for `and` and `[𝑎 → true; else → 𝑏]` for `or`.
- Outside a program, `operator_conversion::short_circuit_as_arms` (#1068) compiles
  `(𝑓, 𝑔) ▷ zip ≫ and` as
  `(𝑓 ▷ filter_values ≫ 𝑔) ⊔ ((𝑓 ≫ not_fn) ▷ filter_values ≫ false ▷ const)`, and `or` with the
  arms' values swapped.
- In a tree that raises, `anf::short_circuits_as_branches` rewrites an operator whose right
  operand is compound into an `if`.

A right operand that reads no row is an outside value of the program, and none of the three rules
confines it.

### `elif` guards

`synthesize_arm_predicate` builds arm 𝑖's predicate as `((gᵢ ∧ ¬g₀) ∧ ¬g₁) ∧ … ∧ ¬gᵢ₋₁`. The later
guard `gᵢ` is the left operand, so no short-circuit rule confines it. The C-form's driver row is
always live, so the C-form computes every arm's predicate, and with it every guard, whatever the
earlier guards decide. An unfused `DisjointJoin` computes each arm's predicate at every row in the
same way. A fused `Case` instruction tries its arms in order, so there a guard runs only on the
rows that no earlier arm took.

### Observations

Each program runs through `check_scalar` at `466d3cf0`. These divide by zero, with the expected
answer in the comment before each:

```python
# 0: a branch body
n: Int = 0
sum([k // n for k in [10, 20]]) if n != 0 else 0

# 0: an `else` body
n: Int = 0
0 if n == 0 else sum([k // n for k in [10, 20]])

# 0: a branch body in a function
def f(n: Int) => Int:
    sum([k // n for k in [10, 20]]) if n != 0 else 0

f(0)

# 0: the right operand of `and`
n: Int = 0
1 if n != 0 and sum([k // n for k in [10, 20]]) > 1 else 0

# 1: the right operand of `or`
n = 0
1 if n == 0 or sum([10 // n for _ in [1]]) > 1 else 0

# 1: an `elif` guard that reads no row; the nested ternary
#    `1 if n == 0 else (2 if sum([10 // n for _ in [1]]) > 1 else 3)` fails the same way
def f(n: Int) => Int:
    if n == 0:
        1
    elif sum([10 // n for _ in [1]]) > 1:
        2
    else:
        3
f(0)

# 1: an `elif` guard that divides inline; the nested ternary fails the same way
def f(n: Int) => Int:
    if n == 0:
        1
    elif 10 // n > 1:
        2
    else:
        3
f(0)
```

These answer as expected:

```python
# 1: the right operand of `and` in a comprehension's filter
xs = [0, 2]
sum([1 for x in xs if x != 0 and sum([10 // x for _ in [1]]) > 1])

# 6: an `elif` guard that divides inline, in a comprehension
sum([(1 if d == 0 else (2 if 10 // d > 1 else 3)) for d in [0, 2, 20]])

# 0: a branch body that reads no row, in a comprehension
n: Int = 0
sum([(sum([k // n for k in [10, 20]]) if n != 0 and d > 5 else 0) for d in [1, 7]])

# 3: a branch body that reads no row, in a loop
n = 0
t := 0
for i in [1, 2]:
    if n != 0:
        t := t + sum([10 // n for _ in [1]])
    else:
        t := t + i
t
```

Why the last two answer as expected has not been analyzed.

## Options

### Computing it per row of the branch

This option was rejected. A fallible computation that reads no row would be computed per row of
its branch, as a computation that reads the row is. It uses existing operators only. Inside a loop
it runs once per kept row instead of once: `[(sum(ys) if d > 5 else 0) for d in xs]` goes from
|xs| + |ys| work to |xs| × |ys|. The rule that decides "may fail" counts every aggregate, so the
cost reaches almost every such branch.

### Pipelines that wait for a pull

When every read of a pipeline lies beneath an input that is pulled only for a live row, the pipeline
runs only once a pull reaches it. Untaken work then never runs, and a pipeline that no pull reaches
finishes without running. This was the agreed direction. A prototype on the stack's top, not pushed,
found the problems in this section.

#### The deadlock with aligned inputs

`notifications::AlignedInputs` sits in front of the inputs of an operator whose row exists once
every input has it: `Zip`, `Filter`, a flat `Union`, `MapResult`, `MapResultToConst` at the
outermost level, and `CheckedLookup`. It records the rows that each input has delivered
(`AlignedDelivered`). When input 𝑖 delivers a region `Δ`, it announces `Δ ∩ ⋂ⱼ≠ᵢ 𝑅ⱼ`, where `𝑅ⱼ` is
what input 𝑗 has delivered, so the delivery that completes a row announces it. An input that no
push reaches holds every row from the start (`TileOperator::keys_arrive_by_push`). Pairing
(`Delivered`) does the same for a collection constant beneath the outermost level.

A reader pulls only the rows that a notification names, a waiting pipeline delivers only after a
pull, and an aligned operator announces a row only after every input has delivered it. Together
these form a cycle: pull ← announcement ← the waiting input's delivery ← pull. The cycle closes at
every aligned operator above a waiting pipeline, not only at the operator that reads it.

The case `and_in_a_guard` of
`a_write_or_feed_in_a_condition_happens_only_where_the_condition_is_evaluated`
(`tests/it/compilation_pipeline/mutability.rs`, #1090) shows the cycle. Its conditional
`if n > 2 and bump(&x) > 3: x else: x * 10` compiles to

```
ExtractFinal
├─ source: Union
│   ├─ MRTC₁(input: Restrict(MRTCₚ(input: IterateExtent 0..1, constant: guard)), constant: x)
│   └─ MRTC₂(input: Restrict(MRTCₚ′(input: IterateExtent 0..1, constant: ¬guard)), constant: x * 10)
└─ default: x * 10
```

where `MRTC` is `MapResultToConst`. With every `MapResultToConst` constant waiting:

1. The guard's pipeline waits behind `MRTCₚ`, whose input is a range and never delivers.
2. `x` does not wait, because `ExtractFinal`'s default also reads it. Its delivery reaches
   `MRTC₁`'s constant.
3. `MRTC₁`'s aligned inputs hold nothing for the `Restrict`, whose guard waits, so it announces
   nothing.
4. `ExtractFinal` is never notified and never pulls, so the guard never runs.
5. At quiescence the waiting pipeline finishes unrun, the union is empty, and `ExtractFinal`
   answers its default: `f(3)` is 40 instead of 4.

`a_response_waits_for_its_complete_header_list` (`tests/it/http_server.rs`) closes the same cycle
through pairing. A request row waits in the outer `MapResultToConst` for its header list. The
header list waits on a value that waits behind an inner `MapResultToConst` over the range `[0]`.

The prototype broke the cycle with three workarounds, and all three were rejected:

- `while_holding` passed a `MapResultToConst` input's deliveries around the aligned inputs while
  the constant waited. It covers only the operator that reads the waiting pipeline.
- A reader whose start would wait on a waiting pipeline read its whole input at the start. In a
  live run that pull reached a request before its header list existed
  ([The `Projection::of` gap](#the-projectionof-gap)).
- Waiting applied only to constants beneath a filter, and pipelines over live sources, stores and
  loop scopes were left out. Whether untaken work runs must not depend on a pipeline's sources or
  its kind.

#### The protocol under discussion

1. **Which pipelines wait.** A pipeline waits for a pull when every read of it lies beneath an
   input that its operator reads whole at every row (`InputRows::Whole`) or beneath
   `ExtractFinal`'s default. A pipeline that only waiting pipelines read also waits. A pipeline
   waits behind the innermost such input on its path.
2. **One rule everywhere.** The rule is the same in every dispatcher, the run's and each loop
   scope's, for every kind of pipeline and every source.
3. **Alignment.** While an input's pipelines wait, the input counts as having delivered every row,
   as an input that no push reaches does. A delivery on another input then passes through. The
   reader pulls, finds a live row and pulls the waiting input, which ends the wait. From then on
   the input aligns as any pushed input does. Each row announced before the wait ended gets one
   more pull, when the waiting pipeline delivers it.
4. **Start.** A reader's start does not count a waiting pipeline's pushes, which happen only after
   a pull.
5. **Finishing unrun.** A waiting pipeline finishes without running once no pull can reach it: its
   dispatcher is quiescent and no source can deliver. A batch run's sources are closed from the
   start.

On main, four inputs are read whole: `MapResultToConst`'s constant, `MapResult`'s function operand
when it is not a lookup at the rows' own keys, `CheckedLookup`'s collection, and `Filter`'s side
when that side is not a collection. `MapResultToConst` pulls its constant only for a live row.
Whether the other three pull only for a live row has not been checked.

No cycle forms. An input that waits counts as delivered, so no other input's announcement waits on
it. The outermost operators get their rows from pushes that do not wait or from the start, and
their pulls end the waits one level down. Those pipelines deliver, their rows are announced again,
and the next level's pulls end the next waits. An untaken branch has no live row, so nothing pulls
its constant.

The protocol costs one extra pull for each row announced before a wait ended, and nothing where no
pipeline waits. A waiting pipeline over a live source keeps that source's arrivals until it runs or
the source closes.

Two variants were dropped:

- **`Whole` inputs out of alignment.** A delivery of a `Whole` input would announce every row that
  exists. Every row is then pulled twice when its row input delivers first, even where nothing
  waits.
- **Starting on a notification.** The first notification from the row side would start the waiting
  side, and the notification would be held back until the waiting side delivers. A notification
  names a region, not whether a row in it is live. A `Restrict`'s delivery says that its predicate
  is known for those rows, and a taken arm and an untaken arm deliver the same region, so starting
  on the notification runs the untaken arm. Testing for a live row first needs a dispatcher task
  that pulls one operator in the middle of a chain, outside the package flow. That variant still
  pulls the row side twice.

#### What the protocol does not cover

- **Outside values.** A fused program's input pairs an outside value with every live row, so the
  pull for a live row pulls the outside value, even where only an untaken arm or an undecided right
  operand reads it. The observations for `and`, `or` and the `elif` guard that reads no row fail
  this way.
- **`elif` guards.** Each guard is the left operand of its arm's predicate, and the predicate runs
  at the C-form's live driver row. Both `elif` observations fail this way.
- **Loop scopes and stores.** When a waiting pipeline inside a loop's scope starts and finishes,
  round by round, has not been worked out
  ([A loop in rounds](design-dispatcher.md#a-loop-in-rounds)).

[Pairing an outside value beneath its arm's filter](#pairing-an-outside-value-beneath-its-arms-filter)
covers the first two.

### Poison values

A partial operation whose precondition fails produces poison instead of failing. A strict operation
given poison produces poison. A choice point discards poison: an untaken arm, a right operand where
the left operand decides, a guard after the selected one, and an unused default. A poisoned value
that reaches an output or a sink fails the run. The checker's guarantee says that this never
happens in an accepted program.

Poison covers `elif` guards, short-circuit operands and outside values without changing how they
compile, since `false and poison` is `false`. Its costs:

- Every untaken branch is computed in full, including one over a large table. An untaken branch over
  a live source consumes it for as long as the run lasts.
- Every column type needs a poison cell, and every operator propagates it.
- A filter whose predicate is poison makes the existence of its rows poison, so collections need
  poisoned rows as well as poisoned values.

### No row

A partial operation whose precondition fails produces no row at that position, stated complete, as
a filter answers for a row it drops. In a fused program, the failing instruction drops its row from
the program's output.

No row is harmless where the program discards the position before combining it with a value on the
taken path:

- **Branch bodies.** An untaken arm's rows never reach the `Union` of arms, which does not require
  every arm to have a row.
- **`and` and `or`** under `short_circuit` and `short_circuit_as_arms`. The right operand sits in
  the arm that the left operand does not select.
- **`elif` guards.** The semantics evaluates `gⱼ` only where every earlier guard fails, so the
  checker admits a failure of `gⱼ` only where some earlier `gₖ` holds. Arm 𝑘 takes that row, and
  its predicate does not read `gⱼ`. Every later predicate is false there. A predicate with no row
  filters the row out, which has the same effect as false.
- **Aggregates.** An aggregate over elements that have no row has a value:
  `sum([10 // n for _ in [1]])` with `n` zero is 0. The value is wrong, and the choice that does not
  select it discards it.

No row is harmful for an outside value. The pairing in `with_outside_values` has a row only where
the outside value has one. Suppose an untaken arm or an undecided right operand reads an outside
value that has no row. The pairing then drops every row of the program, including rows that another
arm takes. The program answers with a missing row, or with a guard that has no row. No arm takes a
row whose guard has none, so the C-form's default answers. Both are wrong answers with no error.
This needs an outside value that fails with no row, not an aggregate with a wrong value. No probe
reaches it, and which outside values can do so has not been established.

The costs of no row:

- A defect that computes a partial operation on a taken path fails loudly today. With no row it
  drops the row silently.
- Untaken work still runs, including over live sources. A wrong value from an untaken path can size
  more work, such as a `range`.

### Pairing an outside value beneath its arm's filter

Waiting pipelines and no row both need one compile-time rule. An outside value that only one arm or
one right operand reads is paired beneath that arm's filter, as `short_circuit_as_arms` pairs a
right operand that does not fuse. Under waiting pipelines, the outside value's pipeline then waits
until a row passes the filter. Under no row, an outside value with no row drops only the rows its
arm takes, and the checker rules those out.

Waiting pipelines also need each `elif` guard evaluated only after the guards before it. Either
`synthesize_arm_predicate` builds `¬g₀ ∧ … ∧ ¬gᵢ₋₁ ∧ gᵢ` under the short-circuit rules, or the chain
stays nested. No row does not need the guard order, since a guard with no row filters as false
([No row](#no-row)).

| | Waiting pipelines | Poison | No row |
|---|---|---|---|
| Untaken work runs | no | yes | yes |
| `elif` guards | the guard order above | covered | covered |
| Outside values | paired beneath the arm's filter | covered | paired beneath the arm's filter |
| A defect on a taken path | fails | fails | drops the row silently |
| Where the change lies | dispatcher, notifications, outside-value pairing, the `elif` guard order | every column and operator | partial operations, outside-value pairing |

## Effects

A write or a feed compiles to data keyed by its site (`mut_elim`, `channelize`). Whether it happens
is a condition that the compiler attaches. Computing guarded work early does not perform its writes,
so effects are a compile-time question, separate from the options above.

On main at `3ea36f6a`, a feed in an `and`/`or` right operand or an `elif` guard fails in one of
three ways. It fires where the operand is not evaluated, compilation fails with `deferred binding
'out' has no feed or define`, or `mut_elim` panics with `a write off the statement spine`. Of nine
probes that feed through one function, `note(&out, v)`, eight fail on main; the ninth feeds in a
branch body. All nine pass at `466d3cf0`, where #1090 fixes them.

## The `Projection::of` gap

When a reader pulls a row before all of it is known, a breaker such as `Memo` pushes a region in
which some of a row's cells are final and others are not. Every option that lets rows stream does
this. The prototype's whole-input start pull did it in
`a_response_waits_for_its_complete_header_list`. The region was request 0's status and body plus
the header list's keys from 1 on, while header 0 was still unknown.

`Projection` spells that region, as `Within` with `Arms` and `Fields` beneath it
([Representation](design-path-projections.md#representation)). `Projection::of`
(`src/interpreter/tiling/projection.rs`) does not read it back. Beneath a collection's keys it
accepts a `TileGuard::Record` or a `TileGuard::Scalar` but not a `TileGuard::Union`, although
`Projection::released_keys_at` handles `Union` and `Record` alike. The resulting panic is that
missing case. It is on main, independent of this design.

## Open questions

1. Must guarded work on an untaken path only never fail, or must it also never run? The spec's
   definedness rule permits running it. Running it costs time, and over a live source it costs
   retained input. Of the options, only waiting pipelines never run it.
2. Under waiting pipelines: the round-by-round rule for loop scopes and stores, and whether
   `MapResult`, `CheckedLookup` and `Filter` pull their `Whole` inputs only for a live row.
3. How the faults design (#1066) meets untaken work. Its stall withholds a region: a reader that
   pairs with the region waits, and a pipeline that holds a stall does not finish. A failure in
   untaken work that the program still computes would stall the selection that does not select it.
   That contradicts "any other evaluation of an unselected operand discards its faults", unless
   poison or no row discards the failure first.
4. Naming. `gate` already names the arm predicate `π̂ᵢ` in `lambda_elim` and the arm selector
   `CaseGate` in fused programs. The prototype's `InputGate` and `TileProducer::input_gate` need
   another name.
