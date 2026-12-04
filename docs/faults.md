# Faults

A Cambra process runs one program: a root module and the runs it declares, all in one `LiveProgram`
([9.3 Runs](chl-spec.md#93-runs)). Each run is a workload with its own state, routes and sources,
and every run shares the process's dispatcher, worker pool and operator graph. A **fault** is a
failure at run time that the program's text gives no answer to: a value or retained state larger
than the runtime allows the run, or a defect in Cambra itself. Today any fault ends the process, and
with it every run. A partial operation is not a fault: each is made total or refused by the checker
([Partial operations are fixed in the language](#partial-operations-are-fixed-in-the-language)).

This document turns a fault into a **stall**. A stalled position has no value in the running
version. Its readers wait for it as they wait for input that has not arrived, and every position
that does not read it keeps advancing, in its own run and in every other. A reload or a new Cambra
binary resumes the stalled position. Restarting the process is the last resort, and a run that keeps
crashing the process is stalled whole until a reload or a new binary.

**Status.** Nothing here is implemented, and the design is [Tentative]. Today a panic on any worker
ends the dispatched run and the process with it
([Failure and pause](../src/interpreter/design-dispatcher.md#failure-and-pause)).

## Terms

- **Home.** The run or shared import an operator belongs to (`Home` in `src/ccl/names.rs`,
  [Names carry their home](modules.md#names-carry-their-home)). Runs, run paths and shared imports
  are as [9.1 Vocabulary](chl-spec.md#91-vocabulary) defines them, and the root's run path is
  empty. A shared import reads nothing from outside the program
  ([9.7 Importing asserts a shareable module](chl-spec.md#97-importing-asserts-a-shareable-module)),
  so every source belongs to a run.
- **Version.** One revision of the program's source and the operator graph built from it. Each
  branch runs one version, and a reload replaces it
  ([Vocabulary](../src/ccl/design/program-evolution.md#vocabulary)).
- **Breaker.** An operator that consumes its input in packages and keeps state between them, as a
  memo, an aggregate and a store do
  ([Pipeline breakers](../src/interpreter/design-operators.md#pipeline-breakers)).
- **Pipeline.** The operators that feed one input of a breaker, back to the breakers and sources
  they read ([The dispatcher](../src/interpreter/design-dispatcher.md#the-dispatcher)).
- **Package.** A region of one pipeline's input that its breaker consumes in one step, which the
  dispatcher's documents also call a work package
  ([The dispatcher](../src/interpreter/design-dispatcher.md#the-dispatcher)). A pusher cuts what it
  pushes into packages of at most the morsel size, called morsels
  ([Morsels of a live source](../src/interpreter/design-dispatcher.md#morsels-of-a-live-source)).
- **Claim.** A worker's turn at one unit of dispatcher work, from taking it to acknowledging it: a
  package's consume, a pipeline's finish, or a scope's visit (`ScopeVisit`)
  ([A worker's claim](../src/interpreter/design-dispatcher.md#a-workers-claim),
  [Who claims what](../src/interpreter/design-dispatcher.md#who-claims-what)). One claim consumes
  each package. A finish and a scope's visit are claims with no package. The claim-memory limit
  applies per claim, and a reload cancels the claims in flight
  ([A claim that runs long](#a-claim-that-runs-long)).
- **Dispatched run.** One execution of the operator graph by the dispatcher, from its start to a
  drained boundary or its end
  ([Running a compiled program](../src/interpreter/design-dispatcher.md#running-a-compiled-program)).
  Every run of the program takes part in every dispatched run. The dispatcher's own documents call
  this a run, and they take this name
  ([Consequences for other documents](#consequences-for-other-documents)).
- **Pause.** The end of a live dispatched run at a drained boundary, so that the process can serve a
  control request, a reload among them (`Ended::Paused`, through `Driver::drained` in
  `src/cli.rs`). The operators keep their state, and the next dispatched run starts from it
  ([Pause and reload](../src/interpreter/design-dispatcher.md#pause-and-reload)).
- **Starting a dispatched run.** Building, from the operator graph, the pipeline graph of a
  dispatched run (its pipelines, their dependencies and routes, and which run in order) and its
  starting queues, from what each source and retained breaker still holds (`run_targets`,
  `src/interpreter/dispatcher/plan.rs`). The dispatcher's documents and code call this planning,
  which this document keeps for the compiler's phase (`src/ccl/planning/`), and the documents take
  this name ([Consequences for other documents](#consequences-for-other-documents)). A new
  dispatched run starts after every pause.
- **Position.** Where an evaluation stands in its loops, as durability.md's
  [Terms](durability.md#terms) define it: the iteration of each enclosing loop, outermost first,
  ending with the attempt index inside a transaction body. The runtime holds a fault's position as
  the key of the faulting row in its operator's domain, which in a transaction body is the drive's
  attempt counter.
- **Sequential positions.** An operator's positions are sequential where each depends on the one
  before it, and independent otherwise
  ([Positions are independent or sequential](#positions-are-independent-or-sequential)).
- **Stall.** A position with no value in the running version, because of a fault.
- **Set aside.** A stalled region that a breaker answers as withheld, without computing it again,
  until a reload or a change of limits
  ([A stalled position is set aside](#a-stalled-position-is-set-aside)).
- **Stalled whole.** A home whose positions are all stalled, because starting it alone panicked
  ([Starting a dispatched run](#starting-a-dispatched-run)) or because it is quarantined
  ([Attribution and quarantine](#attribution-and-quarantine)). Only a reload or a new binary
  resumes it.
- **Admission stopped.** A home whose live sources admit no new input while its claims drain
  (`Dispatcher::limit`). None of its positions is stalled. Its sources admit again without a reload
  once the cause clears: its retained state falls under its limit
  ([Retained state](#retained-state)), or the supervisor lets it admit after a restart
  ([Attribution and quarantine](#attribution-and-quarantine)).
- **Parked position.** A transaction position whose attempts made no progress and that waits for
  input
  ([Transaction requests and attempts](../src/interpreter/design-dispatcher.md#transaction-requests-and-attempts)).
  `PARKS` in `transaction_scope.rs` counts the requests that park.

## Partial operations are fixed in the language

Every operation that is partial today gets a language fix, and none of them stalls by design.
`Int` arithmetic already has its fix: an `Int` holds every integer
([6. Types](chl-spec.md#6-types-informal-sketch)), so `+`, `-`, `*`, `**`, unary `-` and `sum`
always have a result, and so does `//` by any divisor but zero. A result too large for one claim,
or an operand too large for a kernel slower than linear, is a resource limit and stalls its row
([Claim memory](#claim-memory), [Kernels slower than linear](#kernels-slower-than-linear)). The
other partial operations get these fixes, each decided by a Direction note in the section of the
spec that its row cites:

| Partial today | Fix |
|---|---|
| `//` by zero | The divisor is refined to be nonzero, `{Int where _ != 0}`, as `**` already refines its exponent to be non-negative (`pow_with_checked_exponent` in `src/ccl/lower/exprs.rs`). The checker discharges the refinement from an `if` guard or a ternary's condition, so `x // y if y != 0 else 0` checks ([3.3 Arithmetic and logical operators](chl-spec.md#33-arithmetic-and-logical-operators)). |
| `UInt` `+` and `*` above `u64::MAX`, `//` by zero, and `int_to_uint` of an `Int` outside `0..=u64::MAX` | `UInt` goes with `int_to_uint`, which is temporary: once list lookups take `Int` keys, a program no longer writes or builds a `UInt`, and these go with it ([7.6 `int_to_uint` (temporary)](chl-spec.md#76-int_to_uint-temporary)). |
| `max`, `min` of an empty collection | Each returns an `Option` ([7.1 Aggregates](chl-spec.md#71-aggregates)). |
| `map(entries)` with two entries under one key | `map` requires its entries' keys to be unique. How the requirement is stated and checked is open ([Keyed constructors](chl-spec.md#keyed-constructors)). |
| A stdin line that is not UTF-8 | A bytes type, not yet designed, which stdin can yield, so a line is a value whatever its bytes ([7.3 Sources](chl-spec.md#73-sources)). |

A lookup is not partial: `c[k]` returns an `Option` for an absent key
([3.9 Subscript and attribute access](chl-spec.md#39-subscript-and-attribute-access)). None of the
fixes makes an operation raise, so the rule that an escaping exception orders a loop stands without
ordering every loop that divides ([Exceptions](chl-spec.md#exceptions)).

Until its fix lands, a partial operation panics, as it does today
([Partial operations](#partial-operations)), and none answers a wrong value. The claim that panics
on one is contained as any defect's panic is ([Caught panics](#caught-panics)): it is cut down as
far as the dispatcher can cut it, and that region stalls.

## Stalls

### A stalled position has no value in this version

A stall is not an outcome of the language: no CHL operation is defined to stall. A stall depends on
the run's limits or on a defect in the running Cambra binary, so the stalled position has no value
in that version. An expression that reads a stalled value is stalled, and one that does not read it
is not. An operand that a selection (`and`, `or`, a ternary, `if`) does not select does not stall
the selection. Fused conditional arms compute only their gate's rows
([Conditional programs](../src/interpreter/design-operators.md#conditional-programs)), and any other
evaluation of an unselected operand discards its faults. The spec states this rule in a Direction
note under [Exceptions](chl-spec.md#exceptions).

A reload computes the position again under the new version's code and limits, and a new binary
computes it under its own kernels. No output depends on a stalled position, since it has no value,
so resuming it changes when an output appears and never what it is. A stall is not an observation:
durability records none, and recovery after a crash computes the position again
([Recovery catch-up](durability.md#recovery-catch-up)).

### A stall is a withheld region

The runtime already has one way to say "no value yet": an answer that leaves a row out and does not
state it complete
([The completeness contract](../src/interpreter/design-operators.md#the-completeness-contract)). A
stall uses it and adds nothing to the tile algebra. The operator where the fault happens leaves
the faulted rows out of its answer and subtracts their keys from what the answer states complete
(`Predicate::minus` on the level's `domain_predicate`). A root scalar that faults leaves its column
empty, which already states nothing.

Each breaker releases only what its input stated complete
([The release contract](../src/interpreter/design-operators.md#the-release-contract)), and a `Memo`
releases exactly what it merges, so a stalled region stays unreleased in every input upstream of the
fault. A reload resumes it from there. The reconstruction after a reload re-announces every
unreleased region
([Pause and reload](../src/interpreter/design-dispatcher.md#pause-and-reload)), and a rebuilt
reader starts at its predecessor's exact release, holes included
([Where a rebuilt reader picks up](../src/ccl/design/program-evolution.md#where-a-rebuilt-reader-picks-up)).

Readers downstream see the region as not yet arrived: an aggregate over it stays open, a pairing
waits for it, and a sink sends nothing for it. Rows that do not depend on it are released and sent
as usual. One stalled row therefore keeps every aggregate over its collection open until a reload or
a change of its home's limits resumes the row ([Resuming a stall](#resuming-a-stall)). An HTTP
request whose response reads a stalled row gets no response until its client stops waiting, and how
to bound the requests that wait this way is an [open question](#open-questions). Data flows between
runs only through arguments and members, so a run that reads no member of a stalled run is
unaffected, and one that does waits on that member alone.

### Positions are independent or sequential

A stall reaches as far within its operator as the operator's positions depend on each other. An
operator's positions are **independent** where each is computed from its own inputs alone: the rows
of a scalar program, the keys of a memo, the groups of an aggregate, the items of a transaction.
A stall there withholds the stalled position and what reads it, and every other position proceeds.
Positions are **sequential** where each depends on the one before it, as an induction loop's do
through its accumulator ([4.6 `for` — iteration](chl-spec.md#46-for--iteration)). A stall there
withholds the stalled position and every later position of the operator.

Sequential positions are a property of the program, not of how the dispatcher runs it.
`Breaker::requires_ordered_input` marks a breaker whose input must arrive in position order, and
both stores set it, but only an induction store's positions are sequential: a commit store takes
its requests in order while its items stay independent
([Ready transaction decisions](../src/interpreter/design-operators.md#ready-transaction-decisions)).
Loop planning already decides which positions are sequential when it builds a `Transact`: one over a
concrete iteration extent is an induction, and one over `Txn` attempts independent items that commit
ticks serialize. Operator conversion records the decision on each breaker it builds, beside
`requires_ordered_input`. The rules below read that record, never the breaker's kind.

### A stalled position is set aside

A stalled position would otherwise be computed again whenever something asks for it, and fail
again. A later pull at an enclosing key covers it. A loop scope retries the positions a round could
not decide as waiting for inputs (`Offered::retry`,
[Waiting for input completion](../src/interpreter/design-dispatcher.md#waiting-for-input-completion)).

So every stalled region is **set aside**. The breaker at the end of the pipeline where the fault
happened keeps the region, as a guard over its input. It subtracts the region from every guard it
pulls its input at, answers that part as withheld, and leaves it unreleased upstream. A breaker
whose positions are sequential sets aside everything from the stalled position to the end of its
input.

Scopes and ordered pipelines read the set-aside regions of the breakers they run, restated to their
own positions:

- A loop scope treats a set-aside position as neither decided nor waiting for inputs. It leaves the
  position out of its retries, and an induction loop goes no further than it.
- A transaction drive never attempts a stalled attempt again, since each attempt is a position of
  its own. It attempts the stalled item again only after the store progresses
  ([A transaction retries a stalled item after progress](#a-transaction-retries-a-stalled-item-after-progress)).
- An ordered pipeline whose breaker's positions are independent claims its next package past a
  set-aside one. One whose positions are sequential claims nothing past it.

A pause keeps every set-aside region, as it keeps the rest of a breaker's state
([What a pause and a reload keep](../src/interpreter/design-dispatcher.md#what-a-pause-and-a-reload-keep)).
Only a reload or a change of the home's limits clears one ([Resuming a stall](#resuming-a-stall)).

### A transaction retries a stalled item after progress

A transaction's item is not fixed the way a dataflow position is. Each attempt reads the store at
the frontier its drive sampled
([Ready transaction decisions](../src/interpreter/design-operators.md#ready-transaction-decisions)),
so another item's commit can change what the next attempt reads, and with it whether the attempt
reaches the fault. A stalled attempt is therefore handled as an attempt that made no progress, which
main already parks
([Transaction requests and attempts](../src/interpreter/design-dispatcher.md#transaction-requests-and-attempts)):

- The attempt has committed nothing, so stalling it undoes nothing. The writer abandons it as it
  abandons a superseded attempt. The release that abandons it clears its set-aside regions in the
  body, since no later attempt takes its position, and frees its row in the drive's window. The
  drive emits its next item, so later items of the transaction do not wait behind the stalled
  one.
- The item stays unreleased in the drive's source, a hole in its release, which the drive's release
  already admits ("the set of items whose decisions committed, plus the positions it decided
  absent").
- The item parks with the request's other undecided positions, and progress by a peer reoffers it as
  it reoffers each of them. The drive emits it again at the frontier that progress moved. An attempt
  before the next progress would read the store the stalled attempt read, so a stalled item is
  attempted at most once per progress epoch and never spins.

### A pipeline holding a stall does not finish

A breaker must release every consumed input region before its pipeline finishes
([One finish per pipeline](../src/interpreter/design-dispatcher.md#one-finish-per-pipeline)), and a
stalled region stays unreleased, so a pipeline that holds a stall does not finish.

A batch dispatched run ends once nothing is claimable and every unfinished pipeline holds a stall.
It ends with a new `Ended::Stalled`, beside `Done` and `Paused`
(`src/interpreter/dispatcher/plan.rs`), and the binary reports its stalls
([Reporting a stall](#reporting-a-stall)) and exits with a nonzero status. A live run continues:
the stalled pipeline stays unfinished and every other pipeline runs as before.

### The stall record

Each branch keeps a **stall record** for its running version: one entry per stalled region, keyed by
home, operator and position. The operator is the one the fault happened in, named by the `NodeId`
its `OperatorBase` carries
([Operator identity and the graph the inspector reads](../src/interpreter/design-operators.md#operator-identity-and-the-graph-the-inspector-reads)).
An entry holds the fault's kind (retained-state limit, claim memory, kernel operand, panic, poisoned
state, start, quarantine), the span of the operation that faulted, the time it happened, and a
detail bounded in size: the operands rendered to at most 256 bytes, or the panic message and
backtrace. Entries are capped per operator (1,024 positions by default), beyond which the record
keeps the count and the first and last positions only, so an operator with a million faulting rows
holds one bounded entry. A home stalled whole has one entry keyed by the home alone.

Operators report entries through `ProducerBase`, as they report probe observations
([Producer attribution and probes](../src/interpreter/design-operators.md#producer-attribution-and-probes)).
Conversion records each operator's home from `RunSites::nodes`
(`src/ccl/lower/modules/link.rs`), and the span of each operation its scalar program computes
([Operator conversion](../src/ccl/design/provenance.md#operator-conversion)), so an entry names the
faulting source without the operator knowing its program.

A stalled region is set aside, so its fault is recorded once per version
([A stalled position is set aside](#a-stalled-position-is-set-aside)). A transaction item's stalled
attempts share one entry, keyed by the item's position without its attempt index, which holds the
latest attempt's fault. The entry goes once the item's decision commits.

### Reporting a stall

Which surfaces report a stall is not decided. Each of these options reads the stall record:

- A log warning when an entry is created, rate-limited per operator.
- A control-port endpoint, such as `GET /stalls`, that answers each branch's record as JSON,
  filtered by run path
  ([The control port](../src/ccl/design/program-evolution.md#the-control-port)).
- The inspector's live model, marking each stalled operator in the graph it reads
  ([The live model is a separate path](../src/inspector_model/design.md#the-live-model-is-a-separate-path)).
- A batch run's diagnostics, one per operator at the faulting operation's span, with its first
  position and its count.

### Resuming a stall

A reload discards the branch's stall record and every set-aside region, and lets the reconstruction
re-announce every unreleased region, stalled ones included. A position whose cause the new version
removed computes; one whose cause remains faults again and is recorded again. A reload that changes
nothing resumes every stall once, which is how a transient fault, a retained-state stall that other
runs' releases have since made room for, for example, is retried.

A change of a home's limits ([Setting limits](#setting-limits)) discards that home's entries and
set-aside regions at a drained boundary and re-announces their regions, as a reload does, without
compiling. A new Cambra binary starts with an empty record and resumes every stall the restart's
recovery reaches. Within a version, a stalled transaction item resumes once its store progresses
([A transaction retries a stalled item after progress](#a-transaction-retries-a-stalled-item-after-progress)).

## Containing a fault

### Containment levels

A fault is contained at the smallest level that holds everything it may have left inconsistent:

| Level | Holds | Stalled by | Region withheld |
|---|---|---|---|
| Row | one row of one kernel | a check in the kernel | the row's position |
| Package | one claim's region of a pipeline | a caught panic that poisoned no lock | the package's region, cut as small as the dispatcher can cut it |
| Operator | one operator's retained state | a poisoned state lock | every position not yet released through the operator |
| Scope | a loop's or transaction store's schedule | a poisoned `LoopSchedule` or `WriterPhase` lock | every undecided position of the scope |
| Pipeline | one pipeline's queue and `pushed` region | a poisoned queue or `pushed` lock | every position the pipeline has not finished |
| Home | one run's part of the operator graph | a panic starting it alone, or quarantine after repeated crashes | every position of the home, until a reload or a new binary |
| Process | everything | a fault no catch reaches | everything, until the restart |

Nothing below the process ends the dispatched run, since every run of the program shares it. A level
is charged to the homes of its operators: a pipeline that holds operators of two runs stalls both
there, and each run's other pipelines keep running.

### Kernel faults

A kernel that can build a value larger than its operands checks each row's bound against the claim's
memory before it allocates ([Claim memory](#claim-memory)), and a kernel slower than linear checks
each operand against the kernel operand limit
([Kernels slower than linear](#kernels-slower-than-linear)). A kernel records each row that passes a
limit in a fault mask beside its output. A faulted row holds a placeholder, `0` or the empty string,
through the rest of the scalar program. Each later step ORs its own mask into the row's, so a fault
is recorded once, at the step where it happened. A masked row that an unselected operand computed
is dropped from the mask
([A stalled position has no value in this version](#a-stalled-position-has-no-value-in-this-version)).

After the program, the operator leaves the masked rows out of its answer, subtracts their keys from
its statement and reports one stall entry per faulted row
([A stall is a withheld region](#a-stall-is-a-withheld-region)). The kernels that check are those of
[Large values](#large-values).

### Caught panics

Every claim runs under `catch_unwind`: a package's consume with the pushes it lands, a pipeline's
finish, and a scope visit (a seed, a step, a settlement). A panic that reaches the claim's catch is
a defect in Cambra, and the claim handles it in four steps:

1. **Find what it poisoned.** The claim checks the state lock of each operator in its pipeline, its
   pipeline's queue and `pushed` locks, and the schedule lock of its scope (`Mutex::is_poisoned`).
2. **Stall a poisoned owner.** With a lock poisoned, the lock's owner stalls at its level
   ([Poisoned locks mark poisoned state](#poisoned-locks-mark-poisoned-state)), and the package
   stalls with it.
3. **Cut, then withhold.** With nothing poisoned, a package of many rows that panicked at one of
   them would stall more than it must. Where the dispatcher can cut the region, as
   `CAMBRA_MORSEL_ROWS` cuts it, the claim re-queues the two halves, and a half that panics again is
   cut again. A panic at one row costs two claims per halving of the package. A region that cannot
   be cut stalls: the claim acknowledges it to the dispatcher as consumed, merges nothing and
   releases nothing upstream. The integration rules below guarantee that a panic before the
   package's integration ends leaves the breaker holding none of it. The breaker sets the region
   aside ([A stalled position is set aside](#a-stalled-position-is-set-aside)). A panic after the
   integration ends resumes the package instead of cutting it
   ([A panic after integration](#a-panic-after-integration)).
4. **Record.** The stall entry holds the panic's message and backtrace. It names the breaker whose
   package panicked and the homes of its pipeline, since the operation that panicked is unknown.

The coordinator's own work runs under the same catch, one call at a time: its claims, each source's
`check_for_new_data`, each live pipeline's poll (`LivePipeline::poll`), each static source's start
(`Dispatcher::start_source`), and each scope check it runs inline (`WorkerPool::start_scopes`,
`wake_scopes`). A panic in an inline scope check is contained as one in a scope visit. A panic in a
source's check or a live pipeline's poll stalls the source at its next position. The arrivals it had
not yet announced stay unreleased, and a reload announces them again, since a live source announces
its whole extent when a dispatched run starts
([Running a compiled program](../src/interpreter/design-dispatcher.md#running-a-compiled-program)).
A panic in a static source's start stalls that source's pipeline.

### Starting a dispatched run

Starting a dispatched run calls operator code outside any claim: it walks each target's producers,
probes routes through their `notify`, installs each scope's run, calls each breaker's `begin_run`,
and has each retained breaker publish what it holds (`Execution::replay_retained`). Main already
undoes on unwind what the start places and installs: `SinksUnplacedOnUnwind` and `Planner`'s `Drop`
unplace what it placed, and `ScopeRuns`' `Drop` clears the scope runs it installed. `begin_run`
prepares only what every start prepares again. A panic caught around the start therefore leaves the
operators ready for another start.

- A retained breaker publishes under a catch of its own, and a panic there stalls that breaker at
  the operator level ([Containment levels](#containment-levels)).
- At a reload's first start, a panic refuses the reload, and the previous version is installed
  again ([Reload and branches](#reload-and-branches)).
- At any later start, after any other control request, there is no older version to return to. The
  dispatcher then starts each home's targets alone, one home at a time, and discards each trial
  start as an unwind discards a start that panics. Every home whose trial panics is stalled whole,
  with the kind "start". The dispatcher then starts the other homes together. A home's targets
  reach every pipeline it reads, so a home that reads a member whose pipeline panics is stalled
  whole with it.

### Poisoned locks mark poisoned state

A std `Mutex` or `RwLock` is poisoned when a thread panics while holding it, and the poison is the
signal that its state may be half changed. Today most of the runtime's locks read past the poison,
taken with `unwrap_or_else(PoisonError::into_inner)`. Others panic again at the next lock, taken
with `lock().unwrap()`, as `routes` and `pending` in `http_server.rs` are. Under this design, every
runtime lock is taken through one helper that, on poison, unwinds with a typed payload naming the
lock's owner (`std::panic::panic_any(Poisoned(owner))`). The claim's catch recognizes the payload,
marks the owner poisoned, and withholds its own package as stalled behind that owner. Every later
claim that reaches the owner does the same, so no thread reads the half-changed state.

A poisoned operator answers no pull: its pipeline's claims are withheld, and its readers see
everything it has not released as not arrived. A poisoned scope decides nothing more. A poisoned
pipeline takes no package and does not finish. Each is recorded once, with the first panic's
message.

Three kinds of state are still read after a panic, and none of them stalls anything:

- Probe observations
  ([Producer attribution and probes](../src/interpreter/design-operators.md#producer-attribution-and-probes))
  keep reading past poison. A panic can leave one observation wrong, and no value of the program
  reads it.
- A lock whose owner restores its state inside the lock before the panic escapes calls
  `clear_poison` (the integration rules below).
- Atomics do not poison: `Dispatcher::unfinished`, `holds` and `run_state`. Each is changed after
  the pipeline state it summarizes, so a panic leaves the summary behind its state and never ahead.
  A poisoned pipeline counts as holding a stall for the end of a batch run.

An operator that takes two locks in one operation (a breaker handle and a store, a scope's schedule
and its store) is poisoned through either. The audit of every multi-lock operation belongs to the
change that adds the helper.

### What clears poisoned state

A poisoned scope or pipeline lives only as long as its dispatched run. `Scope`
(`src/interpreter/dispatcher/scope.rs`) holds a scope's schedule lock, and `PipelineState`
(`src/interpreter/dispatcher.rs`) holds a pipeline's queue and `pushed` locks. The next dispatched
run builds both again. What their stall withheld stays set aside at its breakers until a reload
([Resuming a stall](#resuming-a-stall)).

A poisoned operator or store keeps its state from one dispatched run to the next, and that state was
built from input its upstream has already released. A reload re-announces only unreleased regions
([Pause and reload](../src/interpreter/design-dispatcher.md#pause-and-reload)), so no reload
computes that state again. A reload therefore keeps the poison wherever it keeps the state. An
operator the new version keeps stays poisoned. A store the new version builds is poisoned when it
inherits or loads a value from a poisoned store
([State takeover](../src/ccl/design/program-evolution.md#state-takeover)). An operator the new
version builds from its term takes no state from the poisoned one, and it starts unpoisoned.

Only a restart clears the poison from state that a reload keeps. Before durability, a restart starts
every source at position 0 and every store at its declared initializer
([Before durability](#before-durability)), so it clears the poison by discarding every run's state.
Once recovery catch-up exists, a restart computes the state again from the observation log
([Recovery catch-up](durability.md#recovery-catch-up)).

### Integration that cannot be half done

A breaker computes a package's contribution from its input and then integrates it into its state
([Pipeline breakers](../src/interpreter/design-operators.md#pipeline-breakers)). A panic while
computing leaves the state untouched. A panic while integrating must too, or the breaker is
poisoned. Each breaker integrates so that a panic leaves its state whole:

| Breaker | A panic in integration could leave | Rule |
|---|---|---|
| `Memo` | the package merged in part | Merge under the cache lock. On a panic, remove the package's region from the cache (`Tile::remove_guarded`) and clear the poison. The memo releases its input after the merge, so the input still holds the region. |
| `Aggregate`, `MapAggregate` | an accumulator folded in part | Fold the package into a fresh accumulator, then combine it with the held one. A panic in the fold leaves the held accumulator as it was. |
| Commit engine | a decision without its writes: `CommitEngine::attempt` sets `decided` and pushes `decided_positions` before `write_at` | Stage the writes, then allocate the tick and publish the decision and its writes together. A panic before the tick leaves no decision, so the attempt stalls and its item parks. A panic after it poisons the store. |
| Induction store | a step appended in part | Compute the step's value, then append it. |
| Sink | a row sent but not marked as sent | Mark the row as sending when the claim hands it over, and as sent once its write ends ([A sink writes outside its claim](#a-sink-writes-outside-its-claim)). A row a panic leaves between the two marks is recorded as possibly sent and not sent again ([An effect and its record are not atomic](durability.md#an-effect-and-its-record-are-not-atomic)). The HTTP sink already removes a pending request before it sends the response. |

A breaker not in the table integrates under its state lock, and a panic there poisons it at the
operator level.

### A panic after integration

After integrating a package, a claim still releases its input, pushes its delta and lands its
pushes before it acknowledges the package
([A worker's claim](../src/interpreter/design-dispatcher.md#a-workers-claim)). A panic in those
steps poisons no lock, and it leaves the breaker's state whole and holding the package. Cutting the
package then fails in two ways. A memo's `Tile::append` returns no delta for a region its cache
already holds, so the halves push nothing and the readers wait with no stall entry. An aggregate
that had not yet released its input folds the halves a second time.

So a claim marks its package integrated once the integration ends. A panic after the mark
re-queues the package whole and marked, without cutting it. The claim of a marked package skips the
consume and resumes after the integration: it releases the input, pushes what the breaker's state
completes within the package's region, and lands its pushes. A peer's claim may already have
pushed part of that region, and the dispatcher subtracts the region pushed so far from each push
(`Pushes::push_region`). A second panic in the claim of a marked package poisons the breaker at the
operator level, since a reload would re-announce the unreleased input and integrate it a second
time.

### What an unwind leaves on the thread

The runtime's thread-locals are restored on unwind: `NOTIFYING` by `Notifying`'s drop and `IN_A_RUN`
by `in_a_run`'s `Leave` guard. A worker thread that caught a panic claims again.

A reload compiles in the process, at a drained boundary, on the thread that drives the dispatched
run (the driver's `drained`, `src/cli.rs`). Each of the compiler's thread-locals outside tests is
restored on unwind by a guard, or holds only values that stay valid after an unwind:

| Thread-local | Where | After an unwind |
|---|---|---|
| `RECORDING_STACK`, `ACTIVE_TABLE`, `ACTIVE_PHASE`, `ACTIVE_LOWERING_LOG`, `ACTIVE_DERIVATION_LOG` | `src/ccl/provenance.rs` | restored by `RecordingGuard`, `TableSession`, `PhaseScope`, `LoweringSession` and `DerivationSession` |
| `CONVERSION_MEMO` | `src/ccl/subst.rs` | restored by its `Clear` guard |
| `BOUNDARIES` | `src/interpreter/operator_graph.rs` | restored by `BoundarySession` |
| `PROGRAM` | `src/ccl/ty.rs` | restored by `ProgramOrder` |
| `THREAD` | `src/ccl/ty.rs` | an order drawn once per thread from the seed and the thread's name |
| `TYPE_IDS` | `src/ccl/nominal.rs` | an interning table: each entry stays valid |
| `EFFECT_DECL`, `CONTEXT_DECL` | `src/ccl/nominal.rs` | constants built once per thread |
| `PLACE_VALUE`, `CONTEXT_TRAITS` | `src/ccl/infer/solver/traits.rs` | constants built once per thread |
| `NONE` | `src/ccl/capabilities.rs` | a constant built once per thread |
| `NO_BOUNDS` | `src/ccl/infer_var.rs` | a shared empty list, never written |
| `PRELUDE_NAMES` | `src/ccl/load/mod.rs` | the prelude's names, parsed once per thread |

The SMT state of a typing run is held by its `Solver` and dropped with it (`Smt` in
`src/ccl/infer/solver/smt.rs`), so an unwind leaves none behind. A thread-local added later needs a
guard or a value that stays valid, and the change that catches a compile panic checks the list
again. The compiler cannot move to its own thread instead, since a compiled program holds `Rc`s and
is not `Send`.

## Resource limits

### What a run is charged for

Each operator is charged to its home: conversion carries the home of each linked node
(`RunSites::nodes`) onto the operator. Three limits apply, each set per home with a process default
([Setting limits](#setting-limits)). Time has no limit of its own: claim memory and the kernel
operand limit keep each kernel call short, and a reload cancels a claim between calls
([A claim that runs long](#a-claim-that-runs-long)).

| Limit | Measures | Over the limit | Default |
|---|---|---|---|
| Retained state | bytes a home's producers hold between claims | the home's sources stop admitting; if that does not bring it under, the home stalls at its sources | none per home; the process cap below |
| Claim memory | bytes one claim builds: rows its operators multiply and values its kernels grow | the package is cut finer, or its rows stall | 1 GiB |
| Kernel operand | bytes of each operand of an `Int` kernel whose time grows faster than its operands | the row stalls | 1 MiB |

The process also has a retained-state cap, three quarters of the memory its cgroup or machine
allows. An even share of the cap is the cap divided among the homes that hold state. Over the cap,
the home furthest above its even share stops admitting first.

### Retained state

`TileProducer::state_info` counts the values a producer holds between pulls, not bytes
([What a producer holds](../src/interpreter/design-operators.md#what-a-producer-holds)). A count
bounds no memory, since one `String` can be any size. Each producer also keeps `state_bytes`,
maintained as it merges and releases, never by walking its state, and a home's retained state is the
sum over its producers.

A home over its limit has its admission stopped: the dispatcher sets the limit on outstanding
packages of each of its live sources to zero, so they admit no new input while its claims drain.
`Dispatcher::limit` takes that limit, which no live run sets today, and it asserts a limit of at
least one package, so a limit of zero needs a change to it. State that release reclaims falls back
under the limit, and the sources admit again. State that grows with input the home has already
taken does not fall: once the home's claims have drained and it is still over, each of its sources
stalls at its next position, with the kind "retained state". An HTTP route whose home has its
admission stopped answers 503 with `Retry-After` instead of queueing requests it cannot admit.

A reader that does not release holds its input's state in the producing home: a fan-out releases
only what every slot released
([The release contract](../src/interpreter/design-operators.md#the-release-contract)). A stalled
reader in one run can thus grow the retained state of the run it reads from. Charging that state to
the reader is an [open question](#open-questions).

### Claim memory

A claim's working memory is not measured by an allocator, since attributing an allocation to its
claim would take a thread-local. It is bounded where it grows, and before the allocation: a failed
allocation aborts the process ([Failures no catch reaches](#failures-no-catch-reaches)). Two kinds
of code grow it:

- The operators that multiply rows: `Product` (`tile_operators/combinators.rs`), cartesian
  iteration (`iterate/cartesian.rs`), `ColumnValue::cartesian_product` and `repeat_tile`. Each
  computes its output's row count, and from its columns an estimate of its bytes, before it builds
  the output.
- The kernels that can build a value larger than their operands. Each bounds a row's result from
  its operands' sizes before it allocates. `String` `+` (`zip_concat`) builds a result exactly as
  long as its operands together. `Int` arithmetic on its exact path (`zip_big_arithmetic` in
  `src/scalar_ops.rs`) bounds its results in bits: `+` and `-` one bit more than the larger
  operand, `*` the sum of the operands' bits, and `**` the base's bits times the exponent. Today
  `Int::pow` (`chl-int`) panics where it could not hold its result: an exponent above `u32::MAX`
  with a base other than `-1`, `0` or `1`. Under this design the bound stalls that row first.

The claim adds each estimate to what it has already built. Over the claim's limit, a package whose
region the dispatcher can cut goes back to its queue cut in two. A row whose own bound passes the
limit stalls, since no cut makes it fit ([Kernel faults](#kernel-faults)). A package that cannot be
cut stalls its rows. Each such stall has the kind "claim memory". A stdin line longer than the limit
stalls its position, since no claim could hold it.

### A claim that runs long

A claim has no time limit. Its answer does not depend on how long it takes, so a slow claim is not a
fault, and stalling it would hold a correct program back until a reload. A long claim still delays
every run in two ways:

- It holds a worker. A dispatched run has a fixed number of workers, `CAMBRA_LOCAL_DOP` or one where
  it is unset (`default_workers`), and with one the coordinator claims everything itself
  ([Shared native pipeline execution](../src/interpreter/design-dispatcher.md#shared-native-pipeline-execution)),
  so no other claim runs and no live source is polled until the long claim ends. How runs share
  workers is a question of scheduling, not of faults.
- It holds up every reload. A reload is served only at a drained boundary, which no claim in flight
  allows ([Pause and reload](../src/interpreter/design-dispatcher.md#pause-and-reload)), so one
  run's long claim would delay every run's reload, and with it the resumption of every stall, for
  as long as it takes.

A reload, the one that creates a branch included, therefore stops new claims, lets the claims in
flight run for a grace period (1 s by default), and then **cancels** those still running. Other
control requests wait for a drained boundary as they do today and cancel nothing. A claim checks for
its cancellation once per 1,024-row block of a scalar program (`BLOCK_ROWS` in
`scalar_expr/eval.rs`), once per block of rows any other operator builds, and between the steps of a
kernel that loops, as `**` between its squarings. It checks only while it computes, before it
integrates anything into a breaker
([Integration that cannot be half done](#integration-that-cannot-be-half-done)). A cancelled claim
stops at its next check, discards what it computed, and returns its package to the queue unclaimed,
so the reconstruction after the boundary re-announces the package as it does any package no claim
took. A claim that outlasts the grace is computed again after each reload, so it finishes once
reloads leave it the time it needs.

### Kernels slower than linear

A single kernel call runs between two checks. Every kernel but some of `Int`'s takes time linear in
its operands and its result, whose sizes claim memory bounds. `chl-int` computes an `Int` outside
`i64` with num-bigint 0.5. Measured one call at a time with it, `*` of two 16 MiB integers takes
13 s, `//` of a 32 MiB integer by a 16 MiB one takes 36 s, and parsing a 5-million-digit string
takes 19 s, growing with the square of its digits. Three rules keep every call short:

- `**` squares and multiplies one step at a time, with a check between steps. It checks its result's
  size before its first step (the base's bits times the exponent), so a power whose last squaring
  would pass the kernel operand limit stalls before any work.
- Decimal conversion works by halves. Rendering divides by a power of ten near the square root of
  the value and renders the quotient and the remainder. Parsing parses the two halves of the digits
  and combines them as `high * 10**k + low`, `k` being the low half's length. Each then takes time
  within a logarithmic factor of one multiplication of its size. Parsing matters most, since its
  text comes from outside the program, as a request body or a stdin line does.
- `Int` `*`, `//`, `mod` and decimal conversion check each operand's size against the **kernel
  operand** limit before they run. An operand over it stalls its row with the kind "kernel
  operand". The limit bounds these kernels alone: an `Int` of any size can still be built by `+`,
  compared and stored. Its default, 1 MiB, about 2.5 million decimal digits, keeps one call well
  under a second.

Each rule sits on an `Int` kernel's exact path (`zip_big_arithmetic`), which a kernel takes only
after its `i64` path overflows (`zip_int_arithmetic`) or for a value outside `i64`. The `i64` path
gains nothing, and conversion by halves applies only above a size where it beats the ordinary
conversion.

### A sink writes outside its claim

A sink writes inside its claim today: `SinkBreaker` hands the sink each answer
(`DataSink::process`), and the sink writes from there. The HTTP sink sends each response
(`send_response`), `std::io::stdout` writes each string (`StdoutSink`, `src/interpreter/stdio.rs`),
and the printed `main` output calls `println!` (`PrintedMain`, `src/cli.rs`). A client that reads a
large response slowly, or a pipe whose reader has stopped, keeps the claim in a write that no check
interrupts. Neither the grace nor a cancellation ends it, so the claim holds its worker and every
reload for as long as the reader takes.

A sink's claim therefore never waits on its reader. The claim computes what the sink sends, so
the claim's limits cover that work, and the write happens outside the claim. The claim ends once
its output is handed over. A sink still releases an answer's region only once the answer is sent.
Release and acknowledgement are already separate: a transaction drive acknowledges its packages
long before it releases an item at its decision's commit
([Ready transaction decisions](../src/interpreter/design-operators.md#ready-transaction-decisions)).
The sink's pipeline finishes only once every region it consumed is released
([One finish per pipeline](../src/interpreter/design-dispatcher.md#one-finish-per-pipeline)), so a
batch run still ends after its last output is written.

A sink marks a row as sending when its claim hands the row over, and as sent once the write ends.
The reconstruction after a control request re-announces the unreleased regions, and the sink hands
over no row it has already marked. Output waiting to be written is retained state charged to the
sink's home, so a slow reader can stop admission only in its own home
([Retained state](#retained-state)). How long a client may take to read is its protocol's timeout,
out of scope here.

### Setting limits

Limits are host configuration, not CHL: they depend on the machine and on what else runs in the
process, not on what the program means. `cambra` takes the process defaults as flags
(`--max-retained-bytes`, `--max-claim-bytes`, `--max-operand-bytes`). The control port sets a
home's limits with `POST /limits/<run path>` and reads them with `GET /limits`, served at a drained
boundary as `/reload` is. A change resumes that home's stalls
([Resuming a stall](#resuming-a-stall)).

## The process backstop

### Supervisor and crash journal

A `cambra` process that serves a control port (`--control`) runs as a supervised child: the binary
starts itself again with `--supervised`, and the parent restarts the child whenever it exits
abnormally. The parent holds no program state.

The child keeps a **crash journal**: a file it maps into memory, with one slot per worker,
coordinator and source thread. A claim writes its homes, its pipeline, its package's region and its
start time to its thread's slot when it starts, and clears the slot when it ends. Handlers for
SIGSEGV, SIGBUS, SIGABRT, SIGILL and SIGFPE find the faulting thread's slot by `gettid` and mark it
as the culprit. Each then restores the handler it replaced and re-raises, so Rust's own stack
overflow report still runs. A handler does nothing else, so it stays async-signal-safe. Allocation
failure aborts (`handle_alloc_error`), so it reaches the SIGABRT handler on the allocating thread.
An OOM kill is a SIGKILL, which no handler sees: every slot in flight is then a suspect.

### Attribution and quarantine

On restart, the parent reads the journal. The culprit's homes are the crash's homes, or, with no
culprit, every suspect's. The new child starts those homes with their admission stopped, and lets
them admit one home at a time once the other homes run. A home that is a culprit or a suspect in 3
crashes within 10 minutes is **quarantined**: it is stalled whole until a reload or a new binary,
and the stall record reports it with the kind "quarantine". A run that reads a member of a
quarantined run waits on that member, as on any stall.

### Hangs

Each claim writes the time of its latest check to its journal slot. A claim that reaches no check is
hung: deadlocked, or a defect looping inside one call. It keeps its claim in flight, so the
dispatched run never reaches a drained boundary, and no control request of any run is served again.

A **watchdog** thread reads the journal once a second. A claim that a reload cancelled and that has
reached no check within the hang limit (60 s by default) is hung: the watchdog marks its slot as the
culprit and aborts the process, which turns the hang into an attributable crash. A claim that has
reached no check for the hang limit while no reload is pending is only reported in the log: it may
be waiting on a lock that a long claim holds, which that claim's cancellation would free. The
watchdog counts the hang limit in its own ticks, so a process stopped by a signal or a debugger
finds no claim hung when it resumes. The kernel operand limit keeps every kernel call well inside
the hang limit ([Kernels slower than linear](#kernels-slower-than-linear)).

### Before durability

The runtime persists nothing yet. A restart starts every source at position 0 and every store at
its declared initializer ([The observation log](durability.md#the-observation-log)), so today the
backstop loses every run's state, and stdin cannot be read again at all. Until recovery catch-up
exists, containment is what keeps runs alive, and the backstop only keeps a crash-looping run from
taking the others down with it on every restart.

## Audit

Each table lists a failure, where it happens, what it does today, and what it does under this
design. A fault the design cannot reach is listed in
[Failures no catch reaches](#failures-no-catch-reaches).

### Partial operations

Each fix is the one in
[Partial operations are fixed in the language](#partial-operations-are-fixed-in-the-language). The
last column is what happens until it lands. `Int` arithmetic has no row, since an `Int` holds every
integer.

| Failure | Where | Today | Fix | Until the fix |
|---|---|---|---|---|
| `Int` `//` by zero | `Int::floor_div` (`chl-int`), reached through `zip_big_arithmetic` (`src/scalar_ops.rs`) | panics | a nonzero refinement on the divisor | the panic stalls its claim's region |
| `UInt` `+` and `*` above `u64::MAX`, and `//` by zero | `zip_uint_arithmetic` (`src/scalar_ops.rs`) | panics | `UInt` goes with `int_to_uint` | the panic stalls its claim's region |
| `int_to_uint` of an `Int` outside `0..=u64::MAX` | `int_to_uint` (`src/interpreter/unary_op.rs`) | panics | removed once list lookups take `Int` keys | the panic stalls its claim's region |
| `max`, `min` of an empty collection | `AggregateKind::no_value_of_nothing` (`src/ccl/aggregate.rs`) | panics | `Option` results | the panic stalls its claim's region |
| `map(entries)` with two entries under one key | `Sole`'s assert in `AggregateKind::accumulate` | panics | unique keys required | the panic stalls its claim's region |
| A stdin line that is not UTF-8 | `StdinDataSource::check_for_new_data` (`src/interpreter/stdio.rs`) | the reader reports a read error and stops, and the source panics | a bytes type | the source stalls at that line, and nothing after it is read |
| `**` with a negative exponent | `Int::pow`'s assert (`chl-int`) and `zip_int_arithmetic`'s `expect` | refused by its refinement (`pow_with_checked_exponent` in `src/ccl/lower/exprs.rs`) | already fixed; the assert is a defect check | — |

### Large values

| Failure | Where | Today | Under this design |
|---|---|---|---|
| `String` `+` | `zip_concat` (`src/scalar_ops.rs`) | allocates whatever it needs | charged to its claim's memory: cut finer, or the row stalls |
| `Int` `+`, `-`, `*`, `**` outside `i64` | `zip_big_arithmetic` (`src/scalar_ops.rs`) | allocates whatever it needs | charged to its claim's memory: cut finer, or the row stalls |
| An `Int` `**` whose result could not be held | `Int::pow` (`chl-int`) | panics | the result's bound passes the claim's memory, and the row stalls before any work |
| An over-long stdin line | `StdinDataSource` (`src/interpreter/stdio.rs`) | read whole | the line's position stalls once the line alone passes the claim's memory |
| A slow `Int` kernel on large operands | `*`, `//`, `mod`, `**` and decimal conversion on their exact paths | one call, however long | `**` steps with checks between; conversion by halves; an operand over the kernel operand limit stalls its row |

### Rows that outgrow a claim

| Failure | Where | Today | Under this design |
|---|---|---|---|
| A product of large inputs | `Product`, cartesian iteration, `ColumnValue::cartesian_product`, `repeat_tile` | allocates the whole output | cut finer, or its rows stall on claim memory |
| A claim that runs long | any operator | runs to the end, and every reload waits for it | runs to the end unless a reload cancels it after the grace; it is then computed again after the boundary |
| A package region that cannot be cut | the dispatcher | one claim, whatever its size | the region stalls at its limit |

### State that outgrows a run

Every row below is charged to its producer's home and bounded by the home's retained-state limit.
Each also needs its own reclamation to be right, or the limit only turns a leak into a stall:

| State | Where | Reclaimed | Under this design |
|---|---|---|---|
| Memo cache | `Memo` | where every reader released | charged; a stalled reader is the [open question](#open-questions) on charging |
| Accumulators | `Aggregate`, `MapAggregate` | at the key's release | charged |
| Store changelogs | `gc_released_prefix` (`commit_operator.rs`) | the prefix every slot released | charged |
| Transaction drive window | `DriverWindow`, bounded by `MAX_LIVE_ATTEMPTS` | per ack | a stalled attempt is abandoned and leaves the window |
| A stream source's buffer | `UIntStreamBuffer` (`src/interpreter/stream_buffer.rs`) | only an unbroken released prefix (`released_prefix`) | reclaims each released key, since one stalled request would otherwise hold every later request |
| Pending HTTP requests | `http_server.rs` | at the response | charged; a request whose response stalls waits as a slow response does, and how to bound such requests is an [open question](#open-questions) |
| `RekeySorted` pending rows | `tile_operators/rekey_sorted.rs` | at the next key | charged |
| Dispatcher regions | `PipelineState` (`pushed`, the queue) | with the dispatched run | unchanged: set-aside regions are kept by breakers |
| The stall record | the branch | at a reload | capped per operator |

### Sources and sinks

| Failure | Where | Today | Under this design |
|---|---|---|---|
| A stdin I/O error | `StdinDataSource::check_for_new_data` (`panic!("Error reading from stdin")`) | panics | the source stalls at its next position, recorded with the error |
| An HTTP route whose channel failed | `RouteMessage::Failed` in the route's poll (`http_server.rs`) | panics ("receives no more requests") | the route's source stalls at its next position |
| A port dispatcher thread panics | `ReportPanic` (`http_server.rs`) | fails every route of the port, whose next poll panics | the port's thread is started again; the request it was reading is dropped, and its routes keep their sources |
| The listener's accept fails | the accept loop | ends the accept thread on any error but `ConnectionAborted` | rebinds with exponential backoff, reported in the log |
| A slow request body | the port's dispatcher thread reads bodies inline | blocks the port | out of scope: a client timeout |
| A slow reader of a response or of stdout | `send_response` (`http_server.rs`), `StdoutSink::process` (`src/interpreter/stdio.rs`), `PrintedMain::process` | holds the sink's claim, its worker and every reload | waits outside the sink's claim; the output waiting to be written is charged to the home's retained state |
| A response send fails | `http_server.rs` | logged or ignored | unchanged |
| stdout closed | `StdoutSink::process` (`write_all`, `src/interpreter/stdio.rs`), `PrintedMain::process` (`println!`, `src/cli.rs`) | panics on `EPIPE` | the sink stalls at its next row, recorded with the error |
| The system refuses a thread | `thread::spawn` for the stdin reader and each port | panics | `thread::Builder::spawn`; the source stalls at position 0 with the error |

### Reload and branches

| Failure | Where | Today | Under this design |
|---|---|---|---|
| The compiler panics in the check | `LiveProgram::check`, before teardown | the panic ends the process | caught: the reload is refused as an internal error and the running version is untouched |
| The compiler panics in conversion, after teardown | `compile_replacement`'s `expect` in `LiveProgram::reload` | the process ends | caught: the previous version is installed again by compiling it against its own operators, which the offer still holds |
| Starting a dispatched run panics | `run_targets` (`dispatcher/plan.rs`) | the process ends | at a reload's first start, the reload is refused and the previous version is installed again; at a later start, the homes whose start panics alone are stalled whole and the others start ([Starting a dispatched run](#starting-a-dispatched-run)) |

The second row needs the offer to stay whole until conversion succeeds. `reload` drops its handle on
the previous operator map once it has offered it; under this design it keeps the map until the new
version installs, and on a caught panic offers it again and compiles the previous program against
it, which keeps every operator, as a reload that changes nothing does.

### Control port and inspector

| Failure | Where | Today | Under this design |
|---|---|---|---|
| Servicing a control request panics | the driver's `drained` (`src/cli.rs`), `src/control_port.rs` | the process ends | caught per request, answered 500 with the panic's message |
| The inspector's publisher thread panics | `Publisher::drop` (`src/cli.rs`) | the drop's `expect` on the join panics, which ends the process | the drop logs the panic; the inspector stops publishing and the run continues |

### Defects in the runtime

Every panic, assert, `unreachable!`, `expect` and `unwrap` outside tests is a defect check, and a
caught panic contains it at the level its state needs:

| Component | Files | Contained at |
|---|---|---|
| Value kernels | `scalar_ops.rs`, `scalar_expr/`, `unary_op.rs` | package: kernels hold no state |
| Tiles, guards and predicates | `interpreter/tiling/` | the level of their caller |
| Operators answering pulls | `tile_operators/` (combinators, fan-out, projection) | package, or operator where a state lock is poisoned |
| Breakers | `tile_operators/` (memo, aggregates, converse) | package, through the integration rules |
| Stores and transactions | `commit_operator.rs` | package through staged writes; scope where the store's lock is poisoned |
| The dispatcher | `dispatcher.rs`, `dispatcher/` | pipeline |
| Loop and transaction scopes | `dispatcher/scope.rs`, `loop_scope.rs`, `transaction_scope.rs` | scope |
| Sources and their polls | `stdio.rs`, `http_server.rs`, `LivePipeline::poll` | the source, at its next position |
| Starting a dispatched run | `run_targets` (`dispatcher/plan.rs`) | the reload's refusal at a reload's first start, the homes whose start panics at a later one, the operator for a retained breaker's publication |

`debug_assert!` checks do not run in release builds, and where one fails in a debug build it is
contained as any panic is.

### Failures no catch reaches

| Failure | Today | Under this design |
|---|---|---|
| Allocation failure | aborts the process (`handle_alloc_error`) | the backstop: SIGABRT names the allocating thread's claim as the culprit. The claim-memory limit keeps a single claim from reaching it |
| An OOM kill | kills the process | the backstop, with every claim in flight a suspect. The retained-state cap keeps the process under its cgroup's limit |
| Stack overflow | aborts the process: Rust's guard-page handler reports it and aborts | the backstop, with the overflowing thread's claim the culprit |
| A panic while unwinding | aborts the process | the backstop. `TakenMains` and `Publisher::drop` can panic in a drop today, and log instead |
| A hang or a deadlock | the process stops making progress | the watchdog aborts with the culprit marked |
| A later start that panics with its homes together and with none alone | the process ends | the backstop, with every home a suspect |

## Consequences for other documents

- [chl-spec.md](chl-spec.md) states each fix in
  [Partial operations are fixed in the language](#partial-operations-are-fixed-in-the-language), and
  the rule that a failure at run time is a wait, as Direction notes. As each fix lands, its note
  becomes the rule, and it closes its part of
  [Partiality is not yet defined](chl-spec.md#partiality-is-not-yet-defined-open), which goes once
  all of them land. The `[Open]` note on partial operations in
  [Exceptions](chl-spec.md#exceptions) then closes too, since no partial operation raises. Stalls
  and limits stay out of the spec otherwise: no CHL operation is defined to stall, and limits are
  host configuration.
- [design-dispatcher.md](../src/interpreter/design-dispatcher.md):
  [Failure and pause](../src/interpreter/design-dispatcher.md#failure-and-pause) describes the
  containment levels in place of "a worker that panics fails the run".
  [Pause and reload](../src/interpreter/design-dispatcher.md#pause-and-reload) says a reload
  cancels the claims in flight after a grace.
  [Running a compiled program](../src/interpreter/design-dispatcher.md#running-a-compiled-program)
  states the catch around a start and the trial start of each home.
  [One finish per pipeline](../src/interpreter/design-dispatcher.md#one-finish-per-pipeline) says a
  pipeline holding a stall does not finish, and the dispatched run's ends gain `Ended::Stalled`.
  [Waiting for input completion](../src/interpreter/design-dispatcher.md#waiting-for-input-completion)
  says a loop scope leaves set-aside positions out of its retries, and an ordered pipeline claims
  past a set-aside package where its breaker's positions are independent.
  [Transaction requests and attempts](../src/interpreter/design-dispatcher.md#transaction-requests-and-attempts)
  counts a stalled attempt as one that made no progress. The document's "run" becomes "dispatched
  run", since a run of the program is a workload
  ([9.3 Runs](chl-spec.md#93-runs)), and its planning of a run (`run_targets`) becomes "starting a
  dispatched run", since planning is the compiler's phase (`src/ccl/planning/`)
  ([Terms](#terms)).
- [design-operators.md](../src/interpreter/design-operators.md): the completeness contract states
  that a withheld row may stay withheld for the version; each breaker's section states its
  integration rule; `state_bytes` joins
  [What a producer holds](../src/interpreter/design-operators.md#what-a-producer-holds). Each
  breaker records whether its positions are sequential and keeps its set-aside region. A writer
  abandons a stalled attempt as it abandons a superseded one, and the drive emits its next item
  while the stalled item parks.
- [design-http-server.md](../src/interpreter/design-http-server.md): listener recovery, the 503 of a
  route whose home has its admission stopped, per-key reclamation of the stream buffer, and
  responses written outside the sink's claim.
- [program-evolution.md](../src/ccl/design/program-evolution.md): the limits endpoints join the
  control port, and a reload that fails after teardown installs its predecessor again.
- [durability.md](durability.md): a stall is not an observation, and recovery computes a stalled
  position again.

## Open questions

- **Charging a stalled reader.** A reader that stalls holds its input's fan-out slot, and the state
  that slot keeps is charged to the producing home. Charging the state a slot alone keeps to the
  reader's home would keep one run's stall from holding back the run it reads from.
- **Retrying a stalled transaction item.** Every progress of its store reoffers a stalled item, so
  an item that faults whatever the store holds costs one attempt per commit to its store. Retrying
  only after a commit that wrote what the stalled attempt read would bound that, but an attempt that
  stalled never proposed, so the engine has no read set to compare against.
- **Reporting a stall.** Which of the options in [Reporting a stall](#reporting-a-stall) to build,
  and in what form.
- **Bounding stalls from untrusted input.** A row that stalls on input from outside the program,
  such as a request body holding an `Int` over the kernel operand limit, keeps its pending request,
  its stream-buffer entry and its unreleased input charged to its home until a reload. The stall
  record is capped per operator, and this state is not. Enough such requests bring the home to its
  retained-state limit and stop its admission. How to bound them waits for a design of
  backpressure.
- **Default limits.** 1 GiB per claim, 1 MiB per kernel operand, a 1 s grace before a reload
  cancels claims, a 60 s hang limit, 1,024 recorded positions per operator, and quarantine after 3
  crashes in 10 minutes are starting points, not measurements.
