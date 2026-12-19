# Pipeline dispatch

The dispatcher schedules regions of pipeline inputs. Producers and breakers own values and release
state; the dispatcher owns work queues and progress for one run. The operator protocol is specified
in [CCL Operator Specifications](design-operators.md#the-producer-protocol).

## The dispatcher

A pipeline consumes one input of a breaker. A breaker with several inputs has several pipelines;
those pipelines share the breaker's output progress. A producer cuts its output into morsels.
Each subscription restates the region in the reader's keys. The dispatcher identifies a queued
`Morsel` by pipeline and index and records that region in its guard.

A source pipeline receives morsels from the run's source driver. A dependent pipeline receives
regions restated through its input chain. A pipeline can receive both kinds of work. Several readers
of one producer require a fan-out so one reader's release cannot reclaim another reader's input.
An induction driver reads its store through a feedback edge. Its first carry comes from its seed.

The breaker consumes the region a morsel names and releases the input it has taken. A breaker
that publishes while consuming then announces its held output and completeness before the worker
acknowledges the morsel. The driver lands those pushes after releasing its borrow of the breaker.
No tile passes through a dispatcher queue.

A breaker that does not publish while consuming acknowledges individual morsels before a later
held-output publication pass.

The morsel size controls cuts where a region has an enumerable ordered set of held keys or finite
runs of source positions. Regions that cannot be cut this way remain whole. It is not a hard limit
on all morsel sizes, bytes, or nested values. Cuts partition a region exactly; keys known absent
remain covered, and keys released whole are excluded. A reader reached along several paths queues
each region once, even when several inputs of a reader use the same source.

An ordered pipeline consumes one morsel at a time in queue order. Each nonempty admission queues
one producer morsel. An empty guard queues nothing. The opening poll queues its entire batch
before workers start, so admission cannot wait for a worker to acknowledge an earlier morsel.

## Running a compiled program

The planner walks the subscribed producer graph from its sinks and main outputs. Each consuming
breaker ends a pipeline. The nearest upstream breakers supply its dependencies; a shared breaker
has one identity across all paths that reach it. A transaction store has a pipeline for each input,
and an induction store consumes its body decisions in one pipeline.

The plan holds each ordinary breaker through its subscription's shared cell. The producer chain
holds a forwarding reader of that cell; morsel consumption and publication borrow the cell
without walking from a sink or store root. Shared paths identify a subscription by its cell.
Cyclic stores retain their existing store cells, including deferred releases at mutable borrow
boundaries, and sink breakers remain owned by the run's target list. A loop's body members hold
the same breaker cells as their readers. Run teardown drops these handles while retained producer
chains preserve subscriptions across reload.

Consumer routes describe how input regions reach a pipeline. A route can preserve or restate keys,
or widen a change to the whole input. A widened change supplies no claim that output is complete.
The planner records which dependencies can push to each reader.
Operators without their own pipeline read their inputs inside a scheduled pipeline's chain.

A route is what `Consumer::notify` does to a push. The planner walks a pushing consumer with a
routing landing (`Landing::route`) over the regions `pushes_of` builds from the pusher's output: at
each collection level the path of one key per level, and beneath the outermost level one key under
every key above it (`routes_to`). The walk records each entry a push reaches. A live range with no
route to a reader is read by pull when that reader's ranges have all closed. A probe landing
(`Landing::probe`) records the input region a notification reaches during planning.

The dispatcher records, per reader, whether the walk of each pipeline it reads reached it
(`Dispatcher::plan_route`). A push from a pipeline whose walk did not reach the reader fails the run
where it is queued (`a_push_along_a_route_its_planner_did_not_walk_fails_the_run`): the planner
recorded a pull-only dependency.

A breaker publishes only rows whose whole value it has decided, at any level of keys: a morsel
names keys, never part of a value (`spelled_part`). A record decides its
fields together, so a record row whose collection field is still growing is published once the
record is whole. A reader takes each row once. A store steps only the positions its input has
decided and leaves the rest of a morsel unreleased.

A pipeline consumes one breaker input, and an entry lands regions of its own input's tiling. A
breaker with several inputs, as an induction store with a seed, has entries of an input its pipeline
does not consume. A chain between an entry and its breaker can reshape the input, as a zip makes a
record of its arms. A region of a tiling other than the consumed input's names every row of the
consumed input (`rows_named_in`). The planner records each pipeline's consumed input
(`Dispatcher::consumes_input`) and reads arrivals by the same rule.

Compilation builds the subscribed graph without executing its outputs. A planning refusal occurs
before execution consumes anything. Refusals include an unsupported store shape,
a shared producer without the required fan-out, and a subscription whose arrivals cannot reach its
pipeline as supported regions. The store restrictions are specified in
[A store as a breaker](design-operators.md#a-store-as-a-breaker).

Once the planner has placed every entry, the coordinator polls the subscriptions before any
worker can claim a morsel. Constants and static ranges announce `Projection::Everything` across
their morsels. Live ranges announce their current yield, including keys already decided
before placement.
A region states which keys are decided, including absent keys. An empty constant therefore
announces the same region as a nonempty one. Each leaf sends the difference from its previous
announcement through its consumer. A pipeline closes its arrivals once all its leaves have
announced everything.

The first poll also publishes each breaker's retained output through its consumer. A transaction
store with concrete seeds constructs its opening snapshot when subscribed and installs it when
the fan-out attaches its cycle.
Each [transaction writer](design-operators.md#ready-transaction-decisions)
starts when its own input and output cells have their seeds.
A new plan has fresh publication records. Its leaf deliveries exclude released work and its
fan-out slots announce inherited completion even where the rows have been reclaimed.

A route that preserves source positions can admit them as they arrive. A route that widens them
names every row of the input ([A widened push](#a-widened-push)). A loop or transaction whose source
is supplied through another pipeline also waits for that pipeline to decide each admitted region.
Compound source regions are retained as regions; they are not converted into an invented ordering of
rows.

The run alternates source polling and consuming claimable work. Each publication can queue work for
downstream pipelines, including a driver reading its store. An open live source permits an idle
callback or pause once the run is quiescent. The run completes after every pipeline finishes.

A sink receives each consumed answer. Only a program a test compiles for its value has a main
output (`src/ccl/design/ir.md`, "The program's outputs are a trailing `Record`"), and the binary
plans only sinks (`run_program_sinks`). A finite main output collects its morsels and emits its
final answer at completion. A live main output emits morsel answers as they arrive and emits
completion when its sources close. Main-output morsels are not ordered. Returning several tiles
does not change the collection's value or imply an order among its elements.

A sink and a main output are handed only live rows (`sinks::live_rows`). The breaker releases the
producer at the answer's `to_guard` first, which names every key the answer marks and states
complete, and then removes the marked keys (`Tile::compact`). Removing the keys leaves whether the
answer is terminal unchanged, because an operator that marks a key it rejects also states that key
complete (`Tile::reject_keys`). `sinks::live_rows` checks this in a debug build.

Every sink reads each row it is handed. `Collected`, which `Run.main` reads in tests, would
therefore collect a marked key. `TestSink` and the HTTP sink check in a debug
build, as each tile is handed to them, that it marks no row.

The binary runs every program through the dispatcher, including under `--inspect` and `--control`.
`CAMBRA_MORSEL_ROWS` selects a positive morsel size, defaulting to 65,536. Compilation builds the
graph without executing sinks. A planning refusal reports an error before execution.

An induction driver reads the seed and source positions from one store output. A transaction
driver subscribes to its writer's decision view. Position zero announces the initial snapshot.
Each transaction attempt advances the view once, including rejected attempts. A transaction
reply retains its source position.

A transaction driver subscribes to its source and to the store. A source change exposes new
items. The store supplies the first snapshot once the cells the writer reads or writes have
their initial values. The proposal writer reads the body and driver, and the store validates
proposals under its own lock.

A live collection inside a record or a nested row reaches its reader once that row is whole
([A widened push](#a-widened-push)).

### Pause and reload

A control request is serviced at a drained boundary. The dispatcher and its run-local scheduling
metadata are then discarded. Retained breakers keep their accumulated values, snapshots and input
releases. Each plan rebuilds the outstanding feeds for every reader. A flat induction store opens when its seed is ready, so an idle version can hand its carried
value to a later version even before its first source position. A new plan starts with fresh queue and publication records.

At a drained boundary every claimed morsel and finish has completed. Each induction driver retains
its emitted cursor and window. Each store retains its seeds, decisions and frontier. A paused
driver can resume waiting for its last emitted position to be decided.

To reconstruct runnable work, retained breakers publish what they still hold and sources announce
what they have yielded. Each breaker filters input announcements by its own releases. Dispatcher
queue history is not transferred between versions. Compilation and state inheritance decide which
producers survive a reload; source retention alone does not guarantee that a rebuilt reader can
reconstruct an already reclaimed prefix. Those rules belong to
[program evolution](../ccl/design/program-evolution.md).

The inspector publishes observations without pulling producers. Its version boundary is specified
in [A reload of main is followed](../inspector_model/design.md#a-reload-of-main-is-followed).

#### What a pause and a reload keep

A pause keeps the operator graph and drops the plan. Each breaker keeps its accumulated value,
snapshot and input releases, and each fan-out keeps the release guard of every slot.

A reload also keeps what the previous version's operators hold at the nodes the new version
corresponds to. What it rebuilds starts from handovers:

- A rebuilt reader of a kept fan-out starts at its predecessor's exact release, holes included,
  read off the predecessor's slot. A reader whose predecessor held no slot of the fan-out starts at
  the intersection over the slots (`FanOutShared::released`), which decides only what the input
  reclaims. The slots of retired readers hold that intersection back until the handover settles,
  since a replacement may still start at one
  ([program-evolution.md](../ccl/design/program-evolution.md#where-a-rebuilt-reader-picks-up)).
  After placement, the plan announces the whole keys the rebuilt slot inherited and its reader
  has yet to release. Placed entries receive startup work. Those keys hold no rows, so the
  operators above the slot state them complete without reading a row twice. Cells released beneath
  keys, and rows the fan-out reclaimed after a predecessor in the slot's line died, are not
  announced.
- A source starts a new producer where the replaced version's producers stopped
  (`ProducerReleases::carry_to_new_producers`).
- A rebuilt store is seeded from the value its variable held (`Offer::mutable_state`).

A `PipelineId` names a position in one plan, and every plan numbers its pipelines afresh. Each
pipeline's queue, `pushed` region and completeness are discarded with the plan, including for a
pipeline whose operators a reload keeps, and run cleanup clears the placements the plan set.

Control waits for one pass. `drive` polls each live source once, then claims until a
`Next::Wait` with no active worker. During a
dispatched run the binary reads the control port only in its observer's `drained`
(`Driver::drained` in `src/main.rs`). Everything the poll admitted, what it causes downstream, and
every downstream decision it enables run before a control request is seen. `CAMBRA_MORSEL_ROWS`
sets the target number of rows per morsel. A region that cannot be cut stays whole
as one morsel ([The dispatcher](#the-dispatcher)). A pass has no morsel limit. HTTP and stdin each
take at most `POLL_BUDGET` messages per poll. Further messages wait in their input channels.
The budget bounds the work of polling each channel. Its backlog and retained state can still grow.

### A run that unwinds

A run that unwinds restores graph ownership. The planner and sink guards clear placements.
`MainGivenBackOnUnwind` and `TakenMains` return the producers to their owners. Operator state
already updated by a morsel survives the unwind. A paused run clears its placements and a
subsequent run plans the same retained producers again.

## Waiting for input completion

A driver holds its current item while a body dependency is undecided. The body subscribes to
its dependencies. Once the decision is available, the writer publishes a proposal to the store.

## Morsels from producers

The producer chooses cuts in its own keys before a notification passes through the subscription.
A breaker cuts its newly published output with `TileProducer::morsels`. For each leaf the
planner keeps the source returned by `TileProducer::source` and its consumer. On every poll,
`Leaf::poll` takes the difference between `Source::available` and the previous announcement.
It asks `Source::morsels` to partition that difference. Before recording the announcement,
the leaf checks that the pieces cover the difference exactly once.

A subscription to a live range also carries a probe and the external handles the range reads.
The planner traces the probe through the subscription. The coordinator polls each handle once
per pass, even when several leaves share it.

`cut_runs` counts rows across ordered runs. A constant uses indices into its sorted, distinct
keys. A range uses positions directly. Gaps and the tail after the last key travel with the cuts.
A scalar or an empty collection announces everything in one piece. An external range asks its
data source for cuts. The test source cuts at held keys. HTTP and stdin supply each arrival whole.

A leaf delivers the region whole when two cuts touch the same outer row at any
reader (`lands_as_morsels`). Independent inner keys can still read and release the same group.
`announce` delivers whole operands first so a product can pair them with each range cut.

`Deliveries::pending_morsels` considers bounded regions before a whole region from the same
poll. For example, in `[7 for x in source1()]` the literal wakes every row. The range keeps
its cuts and the literal supplies any remaining keys. Each region excludes work already
queued by another path and work already released.
The dispatcher admits each remaining piece as one morsel, even when the reader's keys are
spaced differently from the producer's.

## Completeness in pushes

Publication communicates two facts: which output regions can supply work, and which regions are
complete. A complete key has an immutable value or is known absent. A breaker may have completed
more than it still holds because readers have released some of its output.

| Input relationship | Work region | Complete region |
| --- | --- | --- |
| Preserves keys | Same keys | Same keys |
| Restates keys | Restated keys | Restated keys |
| Depends on the whole input | Whole output | Nothing until the input is wholly complete |
| Depends on several inputs | Regions contributed by each input | Their required contributions must all be complete |

A dependency read only by pull must be whole before it can establish completeness for its reader.

Where one dependency reaches a reader through several paths and a path decides only part of each
row's prerequisites, one union of path regions cannot establish readiness. That dependency must be
whole unless the paths' requirements can be tracked separately. A lookup table also used as input
rows is such a case.

An operator replacing a value preserves notifications above that value's level. A change beneath
it names the enclosing rows. A complete region beneath it passes only where it decides the whole
value. An induction store publishes each decided position. A final read uses its row's completion to
determine when its value is ready.

Static ranges are complete at the start. Live ranges publish their complete extent as it grows.
Breakers that publish while consuming announce their complete regions after each consume; breakers
that hold output announce them in a later publication pass. Completion publishes final progress.
Notifications queue dispatcher work; no deferred wakeup schedules work.

## A widened push

A push widened on its way to an entry names every row of the reader's input, and the entry queues
it as it queues any push, named as the rows of that input (`Landing::queue`,
`Dispatcher::rows_named`). No pipeline reads its input again. A reader takes each row once and
final, so a live collection inside a record or a nested row reaches its reader once that row is
whole.

A push names a projection of the breaker's keys. Where the region a breaker completed holds cells
beneath a row besides whole keys, the push names the keys (`spelled_part`). A region no projection
spells is pushed once one does, at the latest once it is whole (`Pushes::push_final`), and a finish
that leaves one fails the run.

A sink's release follows the release contract: a plain value held under a key is complete once
there, so a read can release a row whole. A field selector states complete each row it holds where
the field it selects is plain and its cells have arrived (`Tile::state_held_values_complete`). Its
input states a row complete only once all its fields are, so without it `[p.0 for p in xs]` over
rows whose collection field grows would answer no row complete.

Collection rows reach a sink or `main` output in its morsels. After the pipelines finish,
`terminal_at_finish` supplies an empty tile that closes every collection level. In debug builds
it checks the outer keys the reader still holds against the paths delivered in morsels. A
previously delivered group may remain empty after its members are released. An unseen group or
remaining payload means a morsel was missed.

A breaker that folds or extracts what it is handed, or steps until its guard is released, reads
its input once, after every source yields everything. An aggregate, an extract and a store are
such breakers, so a final sum still waits for the input it needs.

## Reading each row once

A breaker publishes each region once it is final. A sink has no outputs. Most producers have one.
A store can publish several from one consume. Before walking reader routes, the planner records
each producer's outputs in pipeline order. Each entry in `BreakingProducer::outputs` has a stable
index, a tiling and a downstream consumer.

A worker can publish the entire completed region or only its contribution. Under the publication
lock, `Pushes::publish` subtracts prior announcements and adds the difference to the output's
coverage. If one worker announces keys 2 through 5 and another announces keys 0 through 3, the
second sends only keys 0 and 1. A worker that offers an already covered region sends nothing.

The reservation covers the full difference, including absent keys and keys readers have released.
After dropping the lock, the dispatcher removes released keys from delivery and cuts the rest into
morsels. A reservation can therefore seal an output without sending a morsel. Values stay in the
producer.

Each producer contributes one feed to each reader. The planner records which outputs reach that
reader. Universal completion seals an output against new regions. Earlier reservations may
still land. The last landing of the last relevant sealed output closes the feed, even while
another output remains active. A terminal observation
also covers positions already released, without sending them. Pipeline finish settles
remaining pull-only feeds and incremental outputs with no earlier terminal observation.
A closed queue drains its reservations before the reader finishes. Inherited announcements
hold the arrival feed open during startup. Every new plan announces retained completion afresh.

The transaction store publishes its clock, reply regions, writer decisions and observed key
closures independently. Decision position zero announces the initial snapshot. Position `s+1`
announces the result of proposal step `s`, including a rejection that allocates no commit tick.
The driver checks the step, item and snapshot and retries only with a newer visible snapshot.
A final-value output closes once its cell has an initial value and every possible writer of
the cell has finished. The driver and the final reader pull the same store tile. The driver
samples its cells at the snapshot tick. The final reader takes the settled value of its cell.

A reader subscribes to a view of the store fan-out. Its slot records both the port that wakes
it and the release it contributes to reclamation. A decision wakes only slots for that writer.
The driver still pulls the store snapshot and releases commit ticks through the same slot.
A view gains a port on its first subscription. A later subscription to the same view shares the
port and has its own release. Adding a view leaves the indices of earlier ports unchanged.

Four records are authoritative:

- **Completion.** A breaker's `complete()` states what it has decided, including keys whose
  payloads readers have released. Reclaiming a value preserves its completion.
- **Publication history.** Each output has a `Publication::announced` guard and an outstanding
  reservation count in `OutputProgress`. Concurrent reservations cover disjoint regions.
- **Queue history.** A queue holds its ready morsels and those in flight, and counts the morsels
  reserved and acknowledged. It keeps no region history and refuses no morsel as a repeat. In a
  debug build it also records the union of the acknowledged guards for the finish check.
- **Release.** `Breaker::input_released` names what the breaker has released of its input. A
  breaker releases what its input stated complete. In a debug build, a pipeline's finish fails
  unless that release covers every guard the pipeline acknowledged (`finish_pipeline`): a region
  acknowledged and not released holds cells that never arrived.

Transaction writers retain pending attempts. An induction driver advances its own cursor on input
notifications. A delayed body input wakes the pipeline that reads it.

A pipeline reading both a live source and another pipeline can receive source arrivals and distinct
rows contributed by that pipeline. A widened push does not supply another copy of source rows.

A store can complete an empty row when its body decides the row and its seed is available.

Ordered pipelines claim only while the queue's in-flight map is empty. Acknowledgement records
consumption and updates its counter before removing the entry and unlocking the next claim.
Graph composition requires every reserved morsel to remain ready, so neither an in-flight nor
an acknowledged morsel can enter a newly composed graph.

## Transaction pipelines

The planner registers the commit store before walking its writers, so each driver's read of the
store resolves to the same pipeline. Each driver, breaker in the body, and proposal writer
runs in the ordinary graph. A proposal delivery names its writer's index, so the shared commit
store can validate that writer's proposals directly.

The driver holds one source item and emits a row containing the item and its snapshot. The
proposal records the snapshot tick, whole writes and any map entry observations and edits.
The store validates against the writer's static read keys and the entry observations. It
allocates a tick on success, releases every validated proposal through its writer and publishes
the latest outcome for each writer in the store snapshot.

An outcome notification follows the driver's store subscription and can arrive without a change
to the commit clock. The driver reads the outcome for its pending item and snapshot. A commit
lets it release that source item and advance. A rejection leaves the item held for another
attempt at the current snapshot.

A loop that writes an induction accumulator orders its transactions by source position.
The compiler carries this requirement through the begin oracle to each writer. Its driver
waits until the source release covers all positions before the next delivered item. The
release includes committed items and positions the source ruled out. Once the source closes,
the driver can take the remaining items in key order. A retry keeps its position. A loop
without an accumulator may attempt a delivered item while earlier positions remain open.

The driver closes after its source is complete and its last item is acknowledged. The writer
closes its proposal stream after draining its decisions. The store publishes each key's closure
when all writers of that key are done and closes the store when all writers are done.

## Induction pipelines

The driver, body breakers and induction store run as pipelines in the same graph.
The driver subscribes to its source and its store. A nested driver also subscribes to the
enclosing parameter. The store subscribes to its seeds and the body's decisions. The planner
registers the store before walking its inputs so the driver's recurrence slot resolves to
the same store pipeline.

The store publishes one guard with two fields. The seed field announces that a row has all
its initial values. The positions field announces the source prefix the store has decided,
including iterations that keep the previous value. For source keys 0 and 50 in row 3, the
seed names row 3 before either iteration runs. The first decision advances the prefix through
(3, 0) and the second through (3, 50). A seed arriving after source closure can therefore
wake the driver without deciding key 0.

A flat store has its seed once its engine opens. Under enclosing rows, the seed field covers
held paths and rows the tile states complete. A closed row stays covered after reclamation
removes its engine. A new dispatcher reads the same guard from the restored snapshot.
Payload releases name source positions. The driver reads the store frontier on each delivery.

On a delivery the driver considers the smallest available position beyond its cursor.
It can emit that position when every earlier path is decided by the source, the previous
position has been decided by the store, and the inputs for the new position are present.
The first position in each row takes its carry from the row's seeds. Later positions
read the store's current values. Missing keys that the source has decided count toward
the ordered prefix.

For example, A has decided keys 0 and 1, and B has decided through its first key 10.
The driver can emit (0, 10). When B decides through 20, it can emit (0, 20) after the store
decides (0, 10). While B is open another key could still extend row 0. Closing B settles
that suffix and lets the driver enter row 1 while A stays live.

The store publishes its tile's decided positions and enclosing row completions. A final-value
reader wakes on a change within its row and reads the value once the store closes that row.
Once a complete source has supplied its last position, the driver can publish complete output
and the body can deliver its last decision.

## One finish per pipeline

A pipeline accepts work until all its input feeds close. A source has one arrival feed; a dependent
pipeline waits for its dependencies, and a pipeline receiving both also waits for its arrivals to
close. The induction driver and store can close their queues on complete output to break
their finish dependency cycle. The transaction driver and proposal writer can also retire on
complete output because both read the commit store, which waits for the proposal writer to
finish. Later deliveries to a retired queue create no morsels. Already accepted morsels
still drain.

A finish can be claimed once the queue is closed and every reserved morsel is acknowledged. Exactly
one claimant moves the pipeline to finishing. The breaker must have released every consumed input
region before its finish. Final output is published before dependent feeds close. The run is done
once every pipeline has finished.

## Claiming from several threads

The dispatcher can be shared between workers. A per-pipeline mutex protects ready morsels and
in-flight claims. A worker can claim a morsel (`Next::Morsel`) or a pipeline finish
(`Next::Finish`). Claiming the oldest ready morsel moves it to the in-flight map.
Acknowledgement removes its entry, even when an earlier morsel is still running.
If the front morsel overlaps one in flight, it and the morsels behind it wait for the
acknowledgement (`Queue::claim_morsel`). A pipeline can be notified of a region again before its
morsel for the region is acknowledged, as a reader keyed by one row is at each push of what it
reads, and two morsels naming one region would read it at once. The queue reserves the guard it
receives. A producer may pull enclosing keys internally and cut the answer to the requested fields
before delivery and release. Disjoint field and item morsels can run together, including beneath
the same key. Morsel indices increase for the run and are never reused. An acknowledgement must
match an in-flight index and guard. Ordered pipelines permit at most one morsel in flight. No queue
lock is held while an operator executes. A delivery takes no lock beyond what each consumer's own
state needs ([The notification contract](design-operators.md#the-notification-contract)).

Queue entries retain only ready and in-flight guards. Collection capacity can retain its peak
allocation; it does not grow with the number of acknowledged morsels. The accumulated region
remains available for deduplication and finish after morsel entries are removed. Its size depends
on the shape of that region. Atomic reservation and acknowledgement counts determine outstanding
work and finish readiness; closing freezes the reservation count. An append reserves its indices
only after every step that can panic, so the reservation count never exceeds the morsels queued.

A waiter observes a generation before scanning for work. A transition that can make work
claimable advances the generation. A claimant that misses the transition in its scan sees
the generation change before sleeping. A scan keeps the address of the 32-bit counter and the
value it observed. The wait compares that value again as it parks and rechecks on return.

The last value (`u32::MAX`) retires the counter. A publisher that reaches it wakes all waiters
on the old address before installing a fresh counter at zero. Any observer of the marker can
help install the successor. Each scan keeps its counter alive. Even if a worker pauses for an entire
cycle, its counter stays retired and the new zero cannot validate the old scan.

A consuming worker lands its output before acknowledging its input. It can take one package
itself when it returns to the claim loop. The dispatcher counts the packages queued by the
delivery and the next ordered morsel the acknowledgement frees. It wakes one pool worker per
remaining package. The coordinator competes for each package alongside the other workers.
External arrivals get no discount. A close, a failure, or a change that can unblock multiple
followers wakes the pool.

The coordinator sleeps on the same condition variable as the pool. A worker stays busy across
consecutive claims. When the last background worker goes idle, it wakes all waiters so the
coordinator can check for quiescence.

These guarantees concern scheduling. Which thread claims which morsel, and how a breaker shared by
several threads is consumed and published, is under
[Shared native pipeline execution](#shared-native-pipeline-execution). Atomic-ordering proofs and
queue storage mechanics are documented beside their implementation in `dispatcher.rs`.

## Shared native pipeline execution

A run that names no number of workers takes `CAMBRA_LOCAL_DOP`, or one where it is unset
(`default_workers`). `run_program_with_workers` names the number for one run, as a parameter.
All runs use the same planner, dispatcher queues and native breakers. The coordinator is one of the
run's workers, so a run of `n` workers starts `n - 1` threads. With one worker the run starts no
thread and the coordinator claims every morsel and every finish itself.

A pipeline owns its subscribed non-breaker producer chain. Its upstream breaker readers share
canonical breaker handles. Workers retain those handles and call the existing breaker's immutable
`consume_impl`; they construct no operator chains, input readers, or secondary topology.
`get` and `get_impl` read the existing operands directly.

A breaker consumes morsels at once where it answers `Breaker::consumes_concurrently`: a memo, an
aggregate, a map-aggregate, a final-value extraction, and a sink. Each requires keyed input whose
keys have an order (`consumes_at_once`), since a push is cut into morsels in key order, and a
function value has none. A memo merges its morsels' answers, nested rows included: a merge unions
each level's statement and states a path once, at the outermost level that settles it
(`Tile::merge`). An aggregate and a map-aggregate fold each morsel under their accumulator's lock,
an accumulator that holds a collection included. A final-value extraction keeps the row at the
greatest key whatever order its morsels merge in. A sum folds its morsels in any order: `Int`
addition is exact (`chl-int/src/lib.rs`), so a sum is the same in every order. A breaker that
requires ordered input (`requires_ordered_input`), as a store does, and its producing dependencies
preserve input order: the planner orders every pipeline such a breaker reads
(`order_inputs_of_ordered_breakers`). Stores, serial chains and sinks with scalar
or unordered input execute one morsel at a time on any worker.

A sink that admits concurrent morsels can receive their answers out of key order.
`TestSink` merges them in arrival order and reads the merged value in key order
(`Value::in_key_order`), since a collection's binding order states nothing. A `main` output merges
its morsels' answers under its own lock, and its finish answer is put in key order
(`Tile::in_key_order`). A live `main` output hands each morsel's answer to the test's sink as the
morsel lands, so its rows arrive in morsel order.

A worker reads and computes its claimed region before taking the output-state lock. Memo merges
under its cache lock. Aggregates fold received values under the shared accumulator lock.
Map-aggregate folds into its shared group map under one lock. There are no worker-local aggregate
maps or delta-flush buffers.

The native `consume_impl(&self)` integrates output, drops its output-state lock, and releases
consumed input through the existing producer chain.

### Who claims what

Workers can claim morsels and finishes for every chain and sink in the program. The planner orders
a sink's pipeline when its breaker or input requires serial consumption.

A pipeline's morsels run beside each other where its breaker consumes concurrently and its input is
keyed by ordered keys (`consumes_at_once`). A breaker consumes concurrently unless it opts out
(`Breaker::consumes_concurrently`), as a store, a commit, a loop's or a transaction's driver, a
transaction writer and a commit store's reply tap do. A morsel may name keys at any level of
the input. Every producer answers a projection at every level: a pull at keys of a level the
producer does not restate (`TileProducer::restates`) pulls the keys above them at the nearest level
it restates, and the answer is cut to the keys asked for (`TileProducer::get`). A morsel is always
a projection, which a debug build asserts. A morsel runs beside the pipeline's others except where
its guard overlaps a morsel in flight.

The planner orders an admitted serial chain so only one of its morsels is in flight at a time.
With more than one worker, two kinds of claimant share the dispatcher:

- A worker thread claims morsels and finishes of admitted breakers, including stores. It
  sleeps in `Dispatcher::wait` until the generation changes.
- The coordinator claims any morsel and any finish (`WorkerPool::next`). A claim of an
  admitted pipeline runs as a worker's would (`WorkerPool::consume_on_coordinator`,
  `WorkerPool::finish`). It polls live sources and calls the observer once a drain completes.

### A worker's claim

A worker consumes, publishes and acknowledges its own claim, in that order:

1. The worker calls the shared breaker's consume method. A memo pushes the region its own
   consume newly completes.
   - `Tile::append` returns that region while the worker holds the cache lock. It excludes the
     paths the cache already stated complete, so two workers never push one path twice.
   - A flat keyed memo pushes the keys it has just cached, less the released keys, cut at the
     answer's own keys where the input exceeds the target row count. Otherwise, a delta naming finite
     runs of outermost unsigned positions is cut from those runs alone, into at most 64 morsels.
     Other deltas stay whole.
   - A morsel naming one field of some rows passes through uncut.
   - A nested memo pushes the inner keys it completed, with their enclosing paths. A merge that
     completes a row pushes the row's end, and a closure-only delivery can complete several
     ancestor rows at once. Collections of scalar items, a selected record field among them,
     record their completed paths in the collection statements.
   - For other shapes, append subtracts the relevant prior coverage and releases from
     the incoming region and the cache's completion statements. Nested record items
     deliver their still-needed scalar fields together. Collection fields can keep growing.

   The worker releases its input, then pushes its delta, even where a peer's merge has already
   seen those paths in the cache. Two workers' deltas are disjoint because `Tile::append` returns
   only paths the cache had not stated complete; the dispatcher subtracts the region pushed so far
   from each push as well (`Pushes::push_region`).
2. A scalar aggregate or final-value extraction publishes when its consume makes the result
   terminal. A map aggregate records newly complete groups under its state lock. Ordered
   breakers can read their final guard after consuming because the dispatcher admits one of
   their morsels at a time.
3. The worker lands the buffered pushes, restores any follower hold, and acknowledges the
   morsel. Downstream reads and releases can run while other morsels are still in flight.

A finish is claimable only once every morsel is acknowledged, so no claimant holds the pipeline.
The claimant releases a concurrently consumed input whole (`Breaker::finish_parallel_input`) and
runs the finish.

### Waiting for work

A worker holds its claim until publications land. The coordinator reports quiescence after
an empty claim scan when the generation still matches and no worker has work in flight.
A live run can poll again. A finite run finishes after its last pipeline finishes.

### Lock order

No two threads wait on each other through these rules:

- Readers and workers call the same subscription through an `Arc`. Each operator synchronizes
  access to its retained state. The worker leaves the breaker call before landing its buffered
  pushes, including on the first poll.
- `visit_chain_inputs` holds a commit or induction store's state mutex while visiting its
  inputs. Nested visits acquire locks from the consumer toward its upstream producers. A
  recurrence slot ends the walk at the edge back to its store. An ordinary fan-out reader
  drops the fan-out's shared-state guard before visiting its input. If that input is a store,
  the reader uses `try_write` and skips it when busy. With the recurrence edges cut, the
  remaining input graph is acyclic, so a chain of waiting visitors cannot lead back to a
  mutex one of them already holds.
- A landing reaches consumers through `notifications::notify_shared`. A consumer releases its
  own state lock before forwarding a notification.
- A claimant reserves the store for a ready morsel or finish. When the store is busy it
  can claim another pipeline. A store publishes its snapshot under its lock, then releases the
  borrow before its queued notifications reach other pipelines.

### Failure and pause

A worker holds a `Dispatcher::worker` guard while it claims. A worker that panics fails the run, so
every claimant answers `Next::Failed`. The coordinator stops claiming, joins the workers and resumes
the worker's panic on its own thread (`a_worker_panic_ends_the_run_with_that_panic`). The
coordinator holds the same guard, so a panic on it wakes and stops the workers. Its panic is caught
until the workers have joined: a worker's panic, which failed the run first, is resumed in its
place, and the coordinator's is resumed only where no worker panicked. A run that returns has not
failed.

A worker thread the system refuses to start leaves the run with the workers already started; with
none, the coordinator claims every morsel. The coordinator's guard exists only once the workers
are started, so a refusal must not panic: the workers already started would never be stopped.

A run that ends at a drained boundary, to pause or reload, has no claim in flight and none claimable
by a worker. The coordinator ends the claims (`Dispatcher::stop_claims`), every worker's claim
answers `Next::Done`, and the coordinator joins them before the run returns its operators.

Reads and releases lock the retained state they access, without an operator-wide operation
lock. A cache read copies an owned tile under its state lock; computation continues on that
snapshot. Release accumulates obsolete guards under their own lock, then reclaims retained
state through the native callback. Memo cache locks are dropped before forwarding releases upstream.
A memo's release of its input waits for the memo's consumes in flight: a reader of the memo's cache
can release it while the memo's own pipeline still consumes, and a consume either finishes before
the release or finds its region released and reads nothing.
Canonical breaker handles allow shared access to both reads and releases. Stateful control
operators protect their retained state with a mutex because consumption and reclamation mutate
it. There are no worker input-retention pins or deferred worker releases. Workers join before
the run returns its operators on pause, cancellation, or unwinding.
