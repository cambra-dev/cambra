# Program evolution

A running Cambra process holds one or more **branches**, each a named, numbered version of a
program, recorded in the **branch table**. Two verbs change what runs. `/branch` creates a branch
from another branch's running version and reloads it with a new source in one step, or deletes one.
`/reload` replaces a branch's version with its next. A reload keeps every operator whose computation
is unchanged along with what it has accumulated, and seeds every mutable variable the new version
still declares with the value it was holding.

> **Status is per section.** Each `##` heading carries its own marker. [Decided] is built and pinned
> by the tests named in it. [Current] is built and expected to change, so what it describes is the
> code today rather than the design of record. [Prescribed] is a design the code does not have.
> Behaviour under concurrent load is not measured anywhere in this doc.

The operational semantics of a reload, and the three properties that make one well defined, are
[Reload](/docs/operational-semantics/semantics.md#4-reload). This doc is the mechanism that realizes
them. Computing the difference between two programs is [diffing.md](diffing.md). The branch table is
`LiveProgram` in `src/live_program.rs`, whose verbs are `reload`, `create_branch` and
`delete_branch`. The control port is `src/control_port.rs`, whose `service` answers each request
from the driver loop in `src/main.rs`.

Three questions decide a reload:

- **What may change.** Logic, freely. Endpoints, by addition and by removal. State, by addition: a
  version may declare a variable its predecessor does not have, and it starts at its init.
- **What may not.** The continuity of a value that already exists. A variable the predecessor holds
  a value for must be one the new version declares or loads, at a type the value fits, and one the
  source tells apart from its siblings. Otherwise the reload is refused and every branch is left
  serving, per [State takeover](#state-takeover).
- **What survives.** Every `Let` binding, output, `Transact` store and iteration input whose
  computation is unchanged, and every variable's value whether or not its store was rebuilt.

## Vocabulary

- **Version**: one revision of a program's source, and the operator graph built from it. A branch's
  versions are numbered, rising by one at each reload, and `<branch>@<n>` names version `n` of
  `<branch>`.
- **Branch**: a named version, running from the moment it is created. The process starts with one,
  `main@1`. A request that names no branch addresses the branch named `main` (`MAIN_BRANCH`),
  whichever branch holds that name, and the binary's driver prints its value unlabelled.
- **Branch origin**: the `<parent>@<n>` a branch was created from (`Origin`). It is recorded at
  creation and reported, and no reload reads it. The branch the process starts with has none, and
  `/branches` reports it as `from=-`.
- **Branch table**: the process's map from branch name to that branch's entry: its branch origin,
  its version number, its version, and its operator map. A **tombstone** is what the table keeps of
  a deleted branch: its name and its last version number.
- **Operator map**: an entry's map from a node of its version's tree to the operator or store built
  from it (`OperatorMap`). An operator is **held** by a branch when the branch's operator map lists
  it. The **offer** is what a reload hands the next compile: the predecessor's operator map with its
  fan-outs reopened, and the value each mutable variable holds (`Offer`, built by
  `OperatorMap::handover`).
- **Slot**: one reader's subscription to a fan-out (`FanOut::slot`, `FanOutSlot`), with a release
  guard of its own. A fan-out releases upstream the intersection of its live slots' guards.
- **Divergence**: a site where two versions differ. A node is **divergence-reachable** if a
  divergence is upstream of it in the dataflow graph. A node no divergence reaches is **agreed**,
  and both versions compute it identically.
- **Fork**: the copy a new branch takes of its parent's mutable variables at creation, one per
  divergence-reachable variable, read at one instant of the parent.
- **Mutable variable**: a name a program writes over a domain, whose value a store holds. A store
  carries two things across a reload by two mechanisms. Its variables' values are read off and
  handed over. The iteration position it has folded to travels only by its iteration operator being
  kept.
- **Iteration position**: an index into the sequence a loop reads, absolute rather than a row
  offset. It belongs to the loop that reads it, per [The swap is a runtime
  coordinate](#the-swap-is-a-runtime-coordinate).
- **Commit tick**: a store's private counter over `Txn`. A rebuilt store restarts it at `0`, seeded
  from the value it carried. No two stores' ticks are comparable.


## The control port

> **Status: [Decided].** Parsing is pinned by the tests in `src/control_port.rs`
> (`every_branch_verb_parses_by_position`, `a_malformed_name_or_path_answers_404`) and each verb's
> reply by `tests/it/hot_reload/branching.rs`.

`--control` (default 8081, `--control=PORT` to change it) serves the verbs below on loopback
(`127.0.0.1`) only, because `/reload` runs the source it carries. For the same reason it refuses a
request a web page could have sent: one carrying `Origin`, one whose `Sec-Fetch-Site` is not
`none`, and one whose `Host` does not name loopback (`control_port::admit`). Dispatch is on the path. `/reload`
and the `/branch` forms that create or delete change what runs, so they require `POST` and answer
405 to any other method (`ControlRequest::mutates`); the other verbs accept any method. A verb that
takes a source reads it from the request body when the body is non-blank, and otherwise from the
query string, percent-decoded. Every reply is `text/plain; charset=utf-8`. The inspector's
`POST /api/reload` is a second door onto the same queue, for `/reload` of `main` alone: it sends a
`ControlRequest::Reload` through a `ControlClient` and replies in JSON, with the posted version's
compile errors as spans and the reuse tally (`src/inspector_server/reload.rs`).

A `<source>` is one file, the version's root. A version that imports or runs a module therefore
fails to load it, and the 400 says that a program of several modules cannot be reloaded yet.
[docs/modules.md, "Program evolution"](../../../docs/modules.md#program-evolution) replaces the
source with a bundle of every file.

A `<name>` is a non-empty path segment of ASCII letters, digits, `-` and `_`. A `<branch>` segment
that is omitted means `main`, and so does an omitted `/from/<parent>`. No verb falls back to another
branch, so while no branch is named `main` every verb must name its branch, and one that does not
answers 404.

| Verb | Takes | Does |
| --- | --- | --- |
| `/diff[/<branch>]` | `[phase=<p>&]<source>` | Reports how `<source>` differs from the branch's current version, at phase `<p>`, and changes nothing |
| `/diff/<branch>/<branch>` | `[phase=<p>]` | Reports how the second branch's current version differs from the first's, at phase `<p>`, and changes nothing |
| `/reload[/<branch>]` | `<source>` | Replaces the branch's version with `<source>` |
| `/branch/<name>[/from/<parent>]` | `<source>` | Creates branch `<name>` from `<parent>`'s current version and reloads it with `<source>`, as one step |
| `/branch/<name>/delete` | nothing | Deletes branch `<name>` |
| `/branch/<name>/info` | nothing | Reports branch `<name>`'s branch origin, its versions, and its current source |
| `/branches` | nothing | Lists every branch |

Status codes: 200 on success, 400 for a refusal or a compile error, 404 for an unknown path or a
branch name the table does not hold, 405 for a verb that changes what runs sent without `POST`, and
503 or 500 for a request the program dropped or never answered. A tombstoned name is one the table
does not hold. A path segment in a `<name>` position that is not a valid `<name>` is an unknown
path, so it answers 404. Segments are read by position, so a branch may be named `delete`, `info` or
`from`. A refusal's body names what was refused and why. `/branch/<name>/delete`,
`/branch/<name>/info`, `/branches` and `/diff/<branch>/<branch>` ignore the request body.

### `/diff`

The phase is one of `lowered`, `inferred`, `inlined`, `channelized`, `lambda-elim` or `planned`
(`OFFERED_PHASES`), `channelized` by default. The prefix is peeled only when `<p>` is lowercase
letters and `-`; anything else is program text. A reply names the phase by that spelling, as
`phase channelized: …` or `no difference at phase channelized` (`phase_spelling`). `/diff` compiles
against the running endpoint registry and opens nothing, so asking changes nothing any branch
serves.

With one branch, the version compared against is that branch's current version, which is what
`/reload/<branch>` diffs against, per [A reload diffs against the branch's own
version](#a-reload-diffs-against-the-branchs-own-version). The reply is the rendered difference
followed by every variable that would begin above its loop's input, per [A variable that begins
above its loop's input](#a-variable-that-begins-above-its-loops-input).

With two, `/diff/<a>/<b>` compiles `<a>`'s and `<b>`'s current sources and replies with the
rendered difference from `<a>`'s version to `<b>`'s, or `no difference at phase <p>`. It carries no
report of variables that begin above their loops' inputs, because no reload takes one branch's
version to the other's. Both names are required, and each must be one the table holds. Query text
after the phase is refused with 400, because the verb takes no source. Only current versions can be
compared, because an entry keeps only its current version's source, per [The branch
table](#the-branch-table).

### `/reload`

A 200 reply reads `reloaded: <kept>/<bound> operators kept`, a blank line, the difference at
`channelized`, and the variables that begin above their loops' inputs. `<kept>` and `<bound>` are
`ReuseTally`'s counts. A 400 carries the compile errors or the state conflicts. A branch the table
does not hold answers 404. Every other refusal is [State takeover](#state-takeover)'s.

A finished program takes no reload. Once every branch's outputs have finished, the driver loop ends
and the control port answers every verb with 409. The process exits, or under `--inspect` goes on
serving the inspector.

### `/branch`

**Create** is branch-and-reload. It copies `<parent>`'s entry, `main`'s by default, under `<name>`,
and reloads the copy with `<source>`, per [A branch is created by
branch-and-reload](#a-branch-is-created-by-branch-and-reload). A compile error or a refusal at that
reload leaves no entry and consumes no version number, and the reply is the reload's 400. Creation
is also refused when `<name>` is already in the table, with 400, and answers 404 when `<parent>` is
not, because a branch name the table does not hold is a 404. A tombstoned `<name>` is not in the
table, so creating it succeeds and continues the tombstone's numbering. A 200 reply reads ``
created `<name>@<n>` from `<parent>@<m>` ``, a newline, and the reply `/reload` gives.

**Delete** removes `<name>`'s entry and leaves its tombstone, per [Deleting a
branch](#deleting-a-branch). It answers 404 for a name the table does not hold, and is refused with
400 for the last branch in the table. Every other deletion is allowed, pending [Branch
protection](#branch-protection). A 200 reply reads `` deleted branch `<name>` ``.

**Info** replies with the branch's `/branches` line, a blank line, one line per version of the
entry with that version's reload tally, a blank line, and the current version's source:

```
staging	version=3	from=main@2	operators=14	shared=9

1	kept=12/14
2	kept=14/14
3	kept=9/14

<the source of staging@3>
```

The version lines start at the version the entry was created at, so a recreated name lists none of
its tombstone's versions. A version line's tally is the `<kept>/<bound>` of the reload that
installed it, the creating one included. `main@1` was installed by the process's first compile,
which keeps nothing, so its line reads `kept=0/<bound>`.

### `/branches`

One line per branch the table holds, in creation order, fields separated by a tab:

```
main	version=3	from=-	operators=14	shared=9
staging	version=1	from=main@2	operators=14	shared=9
scratch	version=4	from=qa@1	operators=6	shared=6
```

The fields are the name; `version=`, the current version number; `from=`, the branch origin, or `-`
for the branch the process started with; `operators=`, the number of distinct fan-outs the entry's
operator map holds, sink consumers not counted; and `shared=`, how many of those fan-outs some other
entry also holds. A branch origin naming a deleted branch is still reported, as `scratch`'s names
`qa` above.

## Scope

In scope: the hot reload built today, and branches that share operators with the branch they were
created from, are created by branch-and-reload, reload against their own versions, and are listed,
inspected and deleted over the control port.

Out of scope in this draft:

- **Which branch's sinks send.** Every branch runs its own writes and replies, per [Every branch
  reads every element](#every-branch-reads-every-element), so two branches that both reply on one
  route both dispatch to it, and two branches whose output is their `main` value both print. Sink
  kinds, compile-time environments, and the handling of effects at the program boundary are a
  separate design.
- **Protected branches**, per [Branch protection](#branch-protection).
- **Rollbacks.** Reverting a reload of a branch (e.g. `main`) is currently unsupported if it drops
  state (it is bound by normal reload rules).
- **Branch meaning.** The branch table tracks branch names and version numbers for the life of the
  process. User-defined meaning or tags on a branch, and any record that outlives the process, are
  not part of the model.

### Branch protection

> **Status: TBD.**

Which branches may be deleted or reloaded, and on whose authority, is undecided. Until it is
decided, the one built-in rule is that the last branch in the table cannot be deleted.

## The branch table

> **Status: [Decided].** `LiveProgram` holds one `Branch` per entry and a tombstone per deleted
> name. Pinned by these cases in `tests/it/hot_reload/branching.rs`:
> `branch_and_reload_creates_a_branch_forked_from_its_parent`,
> `a_refused_branch_and_reload_leaves_no_entry`, `a_parents_reload_leaves_its_child_untouched`,
> `a_childs_reload_keeps_its_own_accumulated_value`, `list_and_info_report_versions_and_origin`,
> `a_recreated_name_continues_its_tombstones_numbering`,
> `deleting_a_branch_frees_only_what_no_other_entry_holds`, `the_last_branch_cannot_be_deleted`,
> `a_lagging_branch_does_not_make_a_reload_fold_twice`,
> `a_lagging_branch_does_not_make_a_new_branch_fold_twice`,
> `a_store_shared_at_creation_is_unshared_by_the_reload_that_rebuilds_it`,
> `a_reload_over_an_iteration_a_lagging_branch_reads_resumes_where_it_stopped` and
> `the_driver_pulls_every_branch_and_exits_when_all_have_finished`.

**A branch's entry is its branch origin, its version number, its version, and the operators it
holds.** The entry is a `Branch` in `LiveProgram`. Its version is the `CompiledProgram` (source,
tree, outputs) and the `main` output's producer. The entry therefore keeps its current version's
source, and a version's source is dropped when a reload replaces it. Its operators are its
`OperatorMap`, from a node of the entry's tree to the `Recorded` operator or store built from it.
Its sink consumers are those of its version's outputs. The recorded `NodeId`s are addresses into the
tree of the compile that recorded them, which is the entry's own, so each entry keeps its own tree.

**A branch's version number rises by one at each reload, and a name's numbering survives the
branch's deletion.** Deleting a branch leaves a tombstone holding its last version number, and a
branch created later under that name starts one above it, so `<name>@<n>` names one version for the
life of the process. A branch origin is recorded once and no reload reads it, so it can name a
version its parent has since replaced, or a branch since deleted.

### Every branch reads every element

**Every branch reads every element of a source it shares with another branch, through its own
producer, and runs its own writes.** A request arriving on a route several branches bind is
delivered to each, so each branch commits every `/set` and each replies to it. No branch filters or
claims an element for itself. What a client receives when several replies race is out of scope, per
[Scope](#scope).

### What a branch holds

**An operator lives as long as some branch holds it.** An entry holds each `Recorded::Operator` by
its `Arc<FanOut>`, and each fan-out owns the chain under it, per [Nothing inside a fan-out owns
it](#nothing-inside-a-fan-out-owns-it). Dropping an operator from one entry therefore frees it only
when no other entry holds it.

**A sink consumer belongs to exactly one entry.** It is built by the compile that installs one
entry's version, branch-and-reload's included, and only that entry's outputs hold it strongly, per
[A subscription lasts as long as its producer](#a-subscription-lasts-as-long-as-its-producer). A
teardown clears the branch's outputs, which stops every sink consumer of the branch
(`Branch::tear_down`). A dropped `CompiledProgram` drops its outputs, so a dropped `LiveProgram`
stops every branch.

![An operator graph beside its branch table: main holds r1, r2 and r3; v1, v2 and v3 each hold the part of that chain they share with it and their own ember nodes g1, b1 to b2, and o1](img/branch-table.svg)

`main`, `v1` and `v3` share `r1` and `r2`. `v1`'s and `v3`'s creating reloads diverged below `r2`,
so the fan-out behind `r2` carries a slot for each of `r3`, `g1` and `o1`. `v2`'s diverged below
`r1`, so the fan-out behind `r1` carries a slot for `r2` and one for `b1`.

A branch costs the operators only it holds. Each reload, the one that creates the branch included,
adds the divergence-reachable subgraph of its version, rounded up to the nearest node that has a
fan-out, per [A split sits at a fan-out](#a-split-sits-at-a-fan-out).

### A branch is created by branch-and-reload

**Creating a branch copies its parent's entry and reloads the copy, as one step.** The copy has the
parent's version, tree, operators and sink consumers, and building it clones references and builds
nothing. The reload that follows takes the parent's version as its predecessor. The correspondence
is taken against the parent's tree, and the offer is built from the parent's operator map: its
operators and the values its mutable variables hold. Each kept operator is the parent's, and the new
version subscribes it through one more fan-out slot, which is how a reload already places a
replacement behind a kept operator, per [2. Keep the operator at a corresponding
node](#2-keep-the-operator-at-a-corresponding-node). The parent's operator map lists the same
operators afterwards. Building the offer reopens each fan-out it holds (`FanOut::reopen`), which
drops the fan-out's dead slots and resets its `inspect` bookkeeping. Every live slot, the parent's
own readers' included, keeps its subscription and its guard.

**The new branch's divergent variables are forked from the parent's values at one instant**, and
[State takeover](#state-takeover) runs against the parent's variables. The branch's first version
is numbered one above its name's tombstone, or `1` where there is none. Its branch origin is
the parent's name and version number at that instant.

The copy is not exposed on its own. Until its reload, a copied entry computes and sends exactly what
its parent does, so a branch comes into existence with a version of its own, and a refused reload
leaves no entry. `LiveProgram::create_branch` therefore builds no copy: it runs the reload's checks
against the parent's entry and offers that entry to the compile by reference, and only an accepted
compile adds an entry.

The process starts with one branch, `main@1`, holding the version it was started with. It is the one
branch not created by branch-and-reload, so it has no branch origin.

### A reload diffs against the branch's own version

**A reload of any branch diffs the new version against that branch's running version.** The
correspondence is taken against the branch's own tree, and the offer is built from its own operator
map. A kept operator stays held by the branch whether or not another entry also holds it, and a
rebuilt store seeds from the value the branch's own store holds. Branch origin plays no part, so a
parent's later reloads never change what a child's reload keeps. Every branch's reload is the reload
of [The reload lifecycle](#the-reload-lifecycle).

**The branch's entry becomes the operators this compilation recorded**, the kept ones and the ones
it built, and its version number rises by one. An operator it held and no longer records is dropped
from its entry, and freed where no other entry holds it, per [Order of a
reload](#order-of-a-reload).

**Two branches' values are never merged.** A kept store is shared: it sits in the agreed region, so
both branches compute it identically from the same inputs, and it runs once. A store shared at
creation stays shared while every reload of either branch keeps it. The first reload that rebuilds
it gives the reloaded branch its own store, seeded from the shared value, and the other branch keeps
the original. No reload makes two branches share a store again.

**A reload that finds a spent operator in the agreed region rebuilds it under the reloaded branch.**
Every other entry holding the spent operator keeps it. The rebuilt term reads no source, so both
compute one value, per [A binding whose operator is spent is rebuilt, not
changed](#a-binding-whose-operator-is-spent-is-rebuilt-not-changed). A reload never changes another
branch's entry. This follows from the reload reading only its own entry, and no test holds a spent
operator in two entries.

### A reload changes no other branch

**A reload changes only the reloaded branch's entry.** The operators it drops that another branch
holds stay alive, because that branch holds them, and it goes on running them. A child's next
reload diffs against its own version, so a parent's reload never has to be followed by one.

**A held operator must be run, not only held.** A held fragment nothing pulls stops releasing, so
every fan-out it reads stops reclaiming, per [Guards intersect at a
fan-out](#guards-intersect-at-a-fan-out). It does not move where another branch's rebuilt reader
starts, per [Where a rebuilt reader picks up](#where-a-rebuilt-reader-picks-up). A branch's outputs
stay subscribed for as long as its entry exists. `LiveProgram::run` schedules every branch's outputs
through one shared dispatcher. It prints `main`'s value as `Got value: …` and every other branch's
as `Got value from <branch>: …`, so a branch created under the name `main` after the first one is
deleted prints unlabelled. A version whose `main` output has finished is no longer pulled. The
process exits when every branch's `main` output has finished and every branch's sink outputs have
signalled completion, which a sink program serving a route never does.

![main's operator graph with branch_1 hanging off n1, then the same graph after main's reload: n4 to n6 built, n1 kept, n2 and n3 freed](img/branching-flow.svg)

`main`'s entries, before and after its reload from `main@1` to `main@2`:

| Branch | Holds before | Holds after |
| --- | --- | --- |
| `main` | `src`, `n1`, `n2`, `n3` | `src`, `n4`, `n5`, `n6` |
| `branch_1` | `src`, `n1`, `b1` | `src`, `n1`, `b1` |

`n2` and `n3` are freed because no entry holds them after the reload. `n1` survives because
`branch_1` holds it.

### Deleting a branch

**Deleting a branch removes its entry and leaves its tombstone.** Its outputs are dropped, which
stops every sink consumer it holds. Its operators are freed where no other entry holds them, and a
freed producer's `Drop` returns its release record to the source it read, per [Retention is the
agreement, and a record dies with its
producer](#retention-is-the-agreement-and-a-record-dies-with-its-producer). Each route no remaining
branch binds is retired, per [Routes across branches](#routes-across-branches).

**Deleting a branch leaves the branches created from it as they were.** Each keeps running what it
holds and keeps its state. Its branch origin still names the deleted branch's version, and no
reload of it reads that.

The last branch in the table cannot be deleted. Every other rule about which branch may be deleted
belongs to [Branch protection](#branch-protection).

### Routes across branches

**The endpoint registry is the process's, and a route is retired when no branch binds it.**
`SourceSinkRegistry` is shared by every branch, so a version naming a route another branch already
binds binds the same listener and the same source. `retire_routes_absent_from` compares against the
union of the routes every entry's version binds, not against the version just compiled, and
`release_unrouted_ports` drops a port when no branch has a route on it. Deleting a branch runs the
same retirement.

**A new producer starts where the predecessor's producers stopped, not at the source's agreement.**
The predecessor is the reloaded branch's entry, or the parent's for branch-and-reload. With one
branch, the source's agreement is exactly what the predecessor's producers finished. With several,
the agreement is the intersection over every branch's producers, and another branch's producer can
lag the predecessor's. A replacement starting at that agreement would be offered elements the state
it carries already summarizes, and a store rebuilt from that state would fold them a second time.
`carry_release_to_new_producers` therefore records, per source, the intersection of the
predecessor's producers' releases, and the source's own agreement goes on governing retention only.
A predecessor with no producer on a source records the agreement there. Every branch reading a
source reads it through its own producer, and at the source no producer's progress moves where
another branch's new producers start (`a_lagging_branch_does_not_make_a_reload_fold_twice`,
`a_lagging_branch_does_not_make_a_new_branch_fold_twice`). A fan-out two branches share keeps the
same separation: a rebuilt reader starts at the slot of the reader it replaces, per [Where a
rebuilt reader picks up](#where-a-rebuilt-reader-picks-up), so another branch's lagging slot holds
back what the fan-out reclaims and not where the reader starts
(`a_reload_over_an_iteration_a_lagging_branch_reads_resumes_where_it_stopped`).

**A branch's producers are the ones its version's compile registered and the ones under the
operators it holds.** An `IterateExtent` producer reports itself from `IterateExtent::subscribe` to
the innermost frame `SubscribeContext::begin_source_producers` opened. A `MapResultWithSource`
producer registers with the source it reads values from but reports itself to no frame, so the
carried start reads its record only through the agreement, where the predecessor has no producer on
the source. A fan-out opens a frame around subscribing its input and keeps what it collects
(`FanOut::source_producers`), so the producers under a kept operator are read off the operator. A
compile opens a frame around conversion and subscription and keeps what it collects
(`CompiledProgram::source_producers`), which covers its outputs' producers. The carry runs before
the reloaded branch's teardown, because the teardown drops its outputs' producers, and a producer's
release record dies with the producer. A producer that registers outside every frame, which only a
subscription made outside a compile does, is attributed to no branch.

**Every branch pins retention for every other.** A source keeps an element until every branch's
producer releases it, so a slow branch holds memory for all of them, until it is reloaded or
deleted. An operator two branches share keeps running after one branch's reload drops it, so it
costs its compute and retention until every entry holding it has dropped it.

## How a reload works

> **Status: [Decided]** for every branch, and for branch-and-reload against its parent's tree and
> entry (`a_childs_reload_keeps_its_own_accumulated_value`,
> `branch_and_reload_creates_a_branch_forked_from_its_parent`).

A reload drops the running version's subscriptions and then builds the replacement's, so one
version's graph is subscribed at a time and nothing observes a half-swapped one. What crosses the
swap is what the teardown does not reach: the process and its listeners, the requests buffered
behind a route, every mutable variable's value, and the operators the handover holds.

Building the replacement is three steps. [Order of a reload](#order-of-a-reload) is the full
sequence, including the guard and the endpoint bookkeeping on either side of them.

### 1. Say which nodes of the two programs correspond

The compile that installs the version diffs its own tree against the predecessor's
(`compile_replacement`, `CompiledProgram::ast`) at `Phase::Planning`, using the structural diff in
`ccl/diff.rs`. The agreed region is what that diff pairs, per [The agreed region is the region a
structural diff pairs](#the-agreed-region-is-the-region-a-structural-diff-pairs).

### 2. Keep the operator at a corresponding node

Conversion consults the correspondence at four places: every `Let` binding
(`OpConversionContext::bind_let`), every output, the program's value and each sink's
(`OpConversionContext::bind_output`), every store (`OpConversionContext::bind_store`) and every
writer's iteration input (`OpConversionContext::iteration_input`). Each records what it built under
the node it built it from, so the replacement finds the predecessor's operator at its own node's
correspondent and opens a fan-out slot behind it instead of building one. Those are the nodes where
a fan-out sits, per [A split sits at a fan-out](#a-split-sits-at-a-fan-out).

An output is one because what an operator holds may be all there is of what it computed. A memo
inside a term, such as the one a zip's arms share where a loop's step reads its item from inside
another loop, releases each row of its source once it holds it, so a source keeps only what no
retired producer finished with. A rebuilt output would start from there and lose the rows the
retired one held; the kept one holds them.

Keeping an operator keeps the whole subgraph under it, including its stores and their accumulated
values. Two conditions bound that: every binding the term reads was kept too ([Reuse is
hereditary](#reuse-is-hereditary)), and a site that needs the operator to supply something finds it
not released in full by its subscribers, since it can then only answer empty ([A binding whose
operator is spent is rebuilt, not
changed](#a-binding-whose-operator-is-spent-is-rebuilt-not-changed)).

### 3. Build the rest and wire it to its input

An operator with no correspondent is built and subscribed like any other. Subscribing is how it
learns where it is: a new subscriber's guard starts at what its input has already released, so it
claims neither data that is gone nor data nobody has finished with. A `FanOut` seeds a subscriber
that replaces a reader from that reader's slot, and any other from what it has released upstream,
per [Where a rebuilt reader picks up](#where-a-rebuilt-reader-picks-up). A source seeds a newly
registered producer from its predecessor's producers (`ProducerReleases`,
`carry_release_to_new_producers`). This asks one thing of every producer: that it release what it
has finished, and only that.

A loop driver has finished a row its source's filter removed once it reads past it, so it releases
that row too (`test_filtered_rows_of_a_live_transaction_source_are_released`). Under an induction
loop the store decides such a row as well, so the reads of the store emit or release it like any
other position (`test_filtered_rows_of_a_live_induction_source_are_released`). A source seeds a
newly registered producer from the intersection of the releases of the predecessor's producers
(`ProducerReleases::carry_to_new_producers`), so once every one of those producers has released such
a row as well, a replacement version is not offered it, even where the replacement's filter would
keep it. A read of a loop's final value keeps the newest position it has seen, since the final value
may be there, so a replacement is offered that row
(`a_filter_edit_offers_only_the_rows_a_reader_holds`).

Nothing establishes a frontier across the graph. Each rebuilt operator resumes wherever its own
input still has work, and two of them can resume at unrelated positions in unrelated inputs.

Two things a subscription cannot supply are computed and handed to the operator being built:

- **The value each mutable variable was holding.** No input holds it, because a store's value at
  position 𝑝 summarizes every position below 𝑝. `live_state` reads it off each store's own cyclic
  fan-out at handover, `Offer::mutable_state` carries it, and a rebuilt store seeds from it
  under the variable's `VarPath`.
- **The position a rebuilt recurrence starts at.** It is derived from the input rather than carried,
  but a store and a drive are told it at construction: one past the position its predecessor's slot
  released (`FanOut::released_position_of`) for an iteration the reload kept,
  `first_position_for_a_new_producer` for one built fresh over a source, and `0` for one over a
  collection.

[Where a rebuilt store picks up](#where-a-rebuilt-store-picks-up) is both of those in full.

## The execution model

> **Status: [Decided]** for the correspondence and the fan-outs a reload keeps operators at.

### The agreed region is the region a structural diff pairs

A node **corresponds** where the two versions' subtrees are isomorphic modulo α. `ccl/diff.rs`
decides it, and `Correspondence` records the `Content::Same` matches and nothing else. A `Same`
node's whole subtree is `Same`, so a kept region's contents are found by walking the tree rather
than by listing them. A node with no correspondent is **rebuilt**, and so is every node above it.

The matcher reads through a renamed binder and a moved subtree, so a reordered or relocated binding
still corresponds. It does not read through an edit: a term that changed at all has no
correspondent.

Correspondence alone is not divergence reachability. `content_hash` matches a term's free variables
by spelling, so an unchanged term can read a binding that changed. [Reuse is
hereditary](#reuse-is-hereditary) closes that gap by transitive closure, and correspondence plus
hereditary reuse is exactly the agreed region.

**Every kept node is agreed, and not every agreed node is kept.** Reuse needs a fan-out at the node,
an `Aligned` binding is always rebuilt, and a spent operator is rebuilt without its term having
changed. A node is therefore rebuilt for one of two causes: it is divergence-reachable, or the
mechanism cannot carry it. Only the first blocks `reads_only_kept`, per [A binding whose operator is
spent is rebuilt, not changed](#a-binding-whose-operator-is-spent-is-rebuilt-not-changed).

### The diff is taken at `Phase::Planning`

A divergence site is a node of the planned tree, after `lambda_elim` and `plan_loops`, with every
loop and transaction carried by a `Transact`. A source-level edit reaches its sites through the
lowering projection, per [provenance.md](provenance.md), not by position in the source.

A node's identity is its address (`NodeId`). The tree the conversion walks must be the tree the
program keeps, which is why `CompiledProgram::ast` is boxed: a bare field is moved into place after
conversion, which relocates the root and leaves the root's recorded operator unreachable.

### A split sits at a fan-out

A fan-out lets one producer feed more than one consumer, and it is the only thing that carries a
producer across a version. It owns the producer it subscribed and re-points the notification to the
new version's slot. A producer's consumer is fixed at `TileOperator::subscribe`, so one lifted out
of a retired graph would go on waking a consumer that no longer exists.

Fan-outs sit at three kinds of node, and those are where a reload keeps operators: where a `Let`
already needs one for sharing, at a `Transact` store, and at a writer's iteration input, where a
rebuild would lose progress a recompute cannot recover. A divergence inside a term is carried by the
nearest enclosing one. Placing a fan-out at every node would change execution characteristics
program-wide.

## Reuse is hereditary

> **Status: [Decided].**

An operator is kept only when every binding its term reads was kept too, so a carried-forward
operator never reads a subgraph the reload rebuilt. `OpConversionContext::rebuilt` records the
bindings this compilation built, and `reads_only_kept` declines any term with a free name among them
(`ccl_utils::free_names`, which counts occurrences inside refinement predicates as well as in the
term). Bindings are bound in dependency order, so the check is transitive: a binding that reads a
rebuilt one is itself recorded as rebuilt.

How much a reload reuses does not depend on how many reloads preceded it. The correspondence relates
this version's tree to the predecessor's tree, and neither depends on how those trees were built, so
an unchanged part of a program is recognized on the first reload
(`reuse_does_not_depend_on_how_many_reloads_came_before`, which compares one edit applied directly
against the same edit applied after a no-op reload).

The same test catches a kept region losing what it holds. Keeping a region does not walk into it, so
nothing inside reaches `bind_let`, `bind_store` or `iteration_input` to be recorded, and the next
version would find nothing at those nodes. `OpConversionContext::keep_region` records it instead by
walking the kept subtree. The region is `Content::Same` throughout, so what it holds is whatever the
previous version recorded at a corresponding node.

### Stores are bindings too

A program's mutable variables live in a `Transact` store bound to `__hist`, and every read of one is
a projection `__hist.k`, where `k` is the variable's spelling. `bind_store` binds the store on the
same terms as any other binding, keyed by the node of its `Transact` term, and keeps a corresponding
one whole. Keeping a store is what carries an accumulator across a reload, because the store is
where the accumulation lives.

One store covers one causal group, so an edit anywhere in a group rebuilds that group's store. Two
independent mutable variables get two stores and are independently reusable
(`an_edit_to_the_accumulating_loop_takes_effect`).

A store below a kept binding is handed on by the `keep_region` walk rather than bound again. Without
the walk, a store declared inside a function body, where the `Transact` sits under the `Let` binding
the call's result, would leave the handover on the first reload that keeps its binding. The next
reload would then reseed its variable from the declared init while the guard, reading the same map,
no longer refused dropping it (`a_variable_survives_a_reload_that_kept_its_binding`,
`the_state_guard_survives_a_reload_that_kept_the_binding`).

### A binding whose operator is spent is rebuilt, not changed

An operator whose subscribers released it in full can only answer empty: it has told its input that
nothing will be read again, and a `Memo` input drops what it holds (`FanOut::released_in_full`). A
binding standing behind one hands its readers nothing
(`a_reload_does_not_seed_an_accumulator_from_a_released_in_full_binding`), so the reload rebuilds it
where the term is recomputable, which makes the rebuilt operator hold what the spent one held.

`bind_let` does not record that rebuild as a change to what the binding computes. `reads_only_kept`
declines to keep an operator reading a binding this version **rebuilt**, because progress through
something the reload replaced means nothing. A binding rebuilt only because its operator was spent
computes what the retired one computed, so a recurrence over it may still take the retired iteration
and continue. Recorded as a change, the recurrence would lose its iteration, restart at `0`, and
fold its whole input on top of the value it carries: the doubling
`a_loop_added_over_a_folded_collection_reads_it_whole` pins.

An iteration input is reused for the position it reached, not for what it supplies, and
`FanOut::released_position_of` reports that from a spent operator as from a live one. So
`iteration_input` looks the correspondence up through `OpConversionContext::correspondent` and takes
a released-in-full operator. Keeping it says the fold is finished. Building a fresh one would offer
every position of the collection again and fold the whole list onto the carried value
(`a_fold_over_a_fixed_collection_resumes_where_it_stopped`). One released-in-full collection can be
reached from both kinds of site in one reload, so the condition belongs to each site's lookup, not
to the operator.

### What is never reused

A binding compiled under an iteration (`BindingKind::Aligned`) is rebuilt. Its operator is
parameterized by an iteration input threaded into it at conversion time, and the input is not part
of the term, so the term does not identify the operator.

Reuse is all-or-nothing per node. The correspondence records `Content::Same` matches, so a term that
changed at all is rebuilt whole, even where it still computes most of what it did.

## The release model

> **Status: [Current].** What the code does today. [Routes across
> branches](#routes-across-branches) says what a second branch changes.

A subscriber tells its input what it will never read again, and an input keeps a value until every
subscriber has said so. Reuse, resumption and retirement all follow from that rule.

- **Producer**: a subscriber's handle on an input. `TileOperator::subscribe` returns one and fixes
  its consumer, so a producer cannot move to another consumer. A fan-out is what carries one across
  a version instead.
- **Release**: a subscriber telling its input it will never read a region again, as a `Predicate`
  over the input's domain. Releases accumulate by union per producer.
- **Agreement**: the intersection of every registered producer's releases, which is what the input
  may drop (`ProducerReleases::agreed`). The fold's identity is the universal predicate, so the case
  with no registered producer is answered before the fold: it releases nothing.
- **Live view**: `get_elements(producer)` is the retained window minus that producer's own releases.
  Each producer sees its own view of one buffer, so two readers of one source are two producers with
  two views.
- **Drive**: the operator that turns an input's positions into the `(prev…, item)` rows a recurrence
  body decides. `InductionDriver` is `InductionStore`'s cycle partner: store → body → drive → back
  to the store through a cyclic fan-out. The store's decided frontier is the next position to
  iterate, and the drive emits only that position, which makes the cycle well-founded.
- **Decision**: the body's output at one position, each write `` `fired `` appending a change or
  `` `idle `` carrying the previous value forward. A decision is looked up by absolute position.

### Retention is the agreement, and a record dies with its producer

Compiler source registries retain a `SourceDefinition`: the exact compiler `Type` beside an
`Arc<RwLock<dyn DataSourceDomainExtentImpl>>`. Lowering and inference use the former; native
operator conversion receives only the latter. This keeps inference ownership on the coordinator
while runtime source reads, polling and release can synchronize independently. The producers of
`IterateExtent` and `MapResultWithSource` register with a source and capture a
`SourceReaderRetirement` during registration (`DataSourceDomainExtentImpl::register_reader`). Its
destruction removes the reader from an independent release ledger without acquiring the source data
lock, including during concurrent reads or teardown by an operation already holding that lock.

The producer holds that handle, so a record lasts exactly as long as the producer that made it. A
record left behind would hold the agreement where a dead producer stopped for the life of the
process. The input would then retain everything above that point, and hand each replacement a
starting point below what its predecessor handled, so the program would answer requests it answered
two versions ago.

An operator carried across a reload keeps its producer and its record, which stops the source
dropping data that operator has not finished with.

### Guards intersect at a fan-out

A fan-out holds one slot record per subscription and intersects their release guards before releasing upstream.
Only slots with named readers keep release history for a replacement.
A slot whose producer is gone is skipped, both when notifying and when intersecting, so a departed
subscriber does not pin the intersection where it stopped. A producer addresses its guard by slot
number, so the producer and registry share an atomic slot index. `FanOut::reopen` drops
the dead slots and writes each survivor its new number. Without that, the slot list would grow by
one dead entry per replaced subscriber on every reload, and both the notify walk and the
intersection scan it (`reopening_a_fan_out_drops_dead_slots_and_renumbers_the_rest`).

A reload reads two derived facts off a fan-out:

- **`released_in_full`**: every subscriber has released everything, so the operator can only answer
  empty and a `Memo` input drops what it holds. A binding standing behind one hands its readers
  nothing.
- **`released_position_of`**: the last position one reader's slot released as a prefix, kept beside
  its guard, and only rising. A consumer that finishes an iteration releases the whole domain, and a
  universal guard names no position. Without the position a fold that ran to the end of its list
  would read as one that had released nothing, and its replacement would decide every position
  again (`a_fold_over_a_fixed_collection_resumes_where_it_stopped`).

### Where a rebuilt reader picks up

**A reader a reload rebuilds starts at the release of the reader it replaces, read off that reader's
own fan-out slot.** A slot is keyed by the reader that minted it: the node of the term whose
conversion minted it (`SlotReader`). At most one live slot of a fan-out serves each reader, which
subscribing asserts. Each place that mints a reader's slot (`OpConversionContext::slot_read_by`)
mints one slot of one fan-out for the term it converts, so the invariant holds where conversion
converts each node of the tree once. Nothing else enforces that, and the subscribing assert is the
check. A slot minted for a term whose correspondent read the fan-out starts at that correspondent's
slot's guard (`FanOut::slot_read_by`). A slot minted for a term with no correspondent starts at the
intersection. The intersection over every slot (`FanOutShared::released`) decides what the input
reclaims and nothing else, so a sibling that lags, in this version or in another branch, does not
move where a rebuilt reader starts
(`two_rebuilt_readers_each_start_at_their_own_predecessors_release`,
`a_reload_over_an_iteration_a_lagging_branch_reads_resumes_where_it_stopped`).

**The release a reader starts at is exact.** A predecessor that released positions 0 and 2 and not 1
hands its successor `{0, 2}`, and the successor reads 1 (`a_release_with_holes_is_carried_exactly`).
The two store reads that emit a stream, `StoreDenseRead` and `StoreValueStream`, start their own
release record there too, because the store answers its whole state on every pull and the read
filters by its own record. Each takes that release from the slot it subscribed
(`TileProducer::inherited_release`), so the slot alone decides where a replacement starts. A store
read that replaces none starts empty and emits every position the store still holds, including
those above a hole in the intersection, which it never saw (`inherited_release`,
`a_dense_reader_drops_exactly_the_positions_it_released`,
`a_value_stream_drops_and_forwards_exactly_the_ticks_it_released`,
`a_stdin_feed_resumes_after_the_cut_when_its_other_writer_is_edited`,
`a_feed_resumes_after_each_cut_while_a_sibling_lags`). A read of a settled value, `StoreFinalRead`,
starts empty: each version's output takes the value once. A reader that drops what a release covers
by position asserts that the release is a prefix (`released_prefix`), and every other reader keeps
its exact release. `RekeySorted` releases the positions of exactly the keys its consumer released,
above a gap as well, so the slot under a reply tap holds what the tap has finished with.

**A rebuilt slot announces inherited completion when its plan starts.** The fan-out's input pushes
only what it still holds. Once entries are placed, the plan sends the keys the predecessor
released whole through the rebuilt reader's consumer. Reading them yields no rows, so downstream
operators can mark them complete even when the source stays quiet. A memo skips a package its
input has released only where the memo already states it complete, so a memo rebuilt over the slot
reads a package naming only inherited keys
(`a_rebuilt_direct_reader_states_positions_its_sibling_still_holds`). Ordinary pushes carry only
their own region. Startup derives the outstanding keys from the predecessors' releases and the
current reader's acknowledgements. A pause can discard an unclaimed package, in which case the
next plan announces the outstanding keys again
(`inherited_feed_keys_reach_rebuilt_readers_before_the_next_source_row`,
`rebuilt_readers_state_the_prefix_their_predecessors_released_complete`). Every release the
reader makes counts, including one the inherited release already covers. A key stops being
announced once the reader's accumulated releases name it whole
(`an_announcement_shrinks_with_each_increment_the_reader_releases`).

At handover, the slot combines its predecessors' releases with this reader's acknowledgements
(`ReaderHistory::for_successor`). The successor announces the keys this combined guard names
whole, less the keys it has itself acknowledged whole (`ReaderHistory::pending_completion`).
This excludes individual cells beneath a key, such as a single field of a record's row
(`an_announcement_names_the_keys_a_release_of_cells_leaves_whole`).
Whole keys of a collection inside a record field keep their field and enclosing row when announced.
A reader rebuilt over `pair.xs` can acknowledge its inherited prefix while the
source is quiet (`a_rebuilt_reader_releases_inherited_collection_keys_inside_a_shared_record`).
If a slot dies before handover, its replacement starts past any rows the fan-out reclaimed after
it died. Those rows
are absent from the reader's release history. A run that needs them stays unfinished
(`an_announcement_names_only_what_a_slot_dead_before_the_handover_released`).
A later reload that replaces the replacement announces the same keys, since the replacement's
release history also leaves the reclaimed rows out
(`a_second_reload_announces_only_what_a_slot_dead_before_the_first_released`).

**A slot that served a reader holds reclamation back until the handover settles.**
`FanOut::reopen` opens the handover and moves each dead slot that served a reader into the fan-out's
retired record. Until `OpConversionContext::take_operator_map` settles the handover, after every
replacement has subscribed (`FanOut::settle_handover`), the reclamation intersection counts the
retired slots, every live slot, and every dead slot that served a reader. A slot under an operator
the new version declined dies when the offer is released, after `reopen` and before its replacement
subscribes. A replacement that subscribes and releases before another replacement subscribes
releases in between
(`retired_slots_hold_reclamation_back_until_the_handover_settles`,
`a_slot_that_dies_during_the_handover_holds_reclamation_back_until_it_settles`). A replacement's
guard covers what the fan-out reclaimed, which subscribing asserts.

**A kept reader answers to the nodes of every version still held.** A reader inside a region a
version keeps keeps its slot, and the version after names it by the keeping version's nodes.
`keep_region` adds those nodes to the slot's readers, each with the version that names it
(`FanOut::alias_readers`, `a_slot_answers_to_the_nodes_its_reader_is_renamed_to`). A version is held
while an operator map of it is: by the branch that runs it, or by a compilation that replaces it,
from the offer until the handover settles (`Version`, `OpConversionContext::release_offer`). The
slot keeps an earlier version's names while that version is held, for a branch that shares the
reader, and drops them at the fan-out's first alias or compaction after the version is gone
(`a_kept_slot_answers_only_to_the_names_of_versions_still_held`,
`reloads_beside_a_kept_branch_keep_only_the_names_of_versions_still_held`). A dead slot whose names
are all gone is dropped at compaction without retiring, since no compilation can name it as a
predecessor.

**A recurrence resumes past its predecessor's position.** Each slot keeps the last position its
releases named as a prefix, accumulated or as given. A release of keys absent above the drive's
cursor is no prefix and leaves it (`a_slots_position_rises_only_on_a_prefix`). `iteration_input`
resumes a rebuilt induction store one past the position of the slot its predecessor's drive read. A
transaction drive finishes items out of order, so a rebuilt one starts from the exact region its
predecessor's drive released instead (`IterationInput::released`, `TransactDriver::resumed_from`):
items 0 and 2 finished before a reload leave item 1 to the drive after it, which a resume past
position 2 would drop (`a_reload_carries_the_items_a_transaction_writer_finished_exactly`,
`a_reload_carries_a_nested_writers_items_exactly`). A drive whose predecessor released its source
whole reads the source as complete and pulls nothing.

### A drive runs one position behind its decision

A drive holds the input it reads one position back through, so the release runs one position behind
the decision, and a store resuming over a kept iteration starts one past the position its
predecessor's slot released (`FanOut::released_position_of`).
`InductionDriver` asserts that a decision cannot precede the input it decides.

Two cursors say where a resuming drive is, and neither is recoverable from the window.
`emitted_through` is the item cursor, from which the next position to iterate is taken.
`source_released_through` keeps the drive from re-releasing a prefix its predecessor released. The
store's frontier cannot stand in for either: it counts iterations, and a restricted source's
positions are sparser than its ticks.

### Positions are absolute

Every `DriverRow` carries its own absolute domain position, and released rows compact off the front
without renumbering, because the body looks a decision up by position. A row index is therefore not
a position. A filtered source delivers non-contiguous positions, and on the transaction side a
retried item occupies several attempt positions.

Indexing by row stalls a drive rather than misreading it: the decision lookup finds no row at the
absolute position and the drive stops without advancing. The resumed loop then answers nothing while
the rest of the program keeps serving (`a_store_resumes_however_far_its_source_has_advanced`, which
drives six positions before the reload, because at one or two the two indexings overlap enough to
mask it).

### Where a producer registering now starts

`carry_release_to_new_producers` records, as the starting point for producers registering from then
on, the intersection of the releases of the producers the replaced version holds, per [Routes
across branches](#routes-across-branches). With one branch that is the agreement.
`first_position_for_a_new_producer` (`StreamBuffer::first_index_for_a_new_producer`) is that
released prefix plus one. Neither has a default: a source that did not carry would replay its
history into the replacement and re-emit an output for every input the replaced version answered.

The starting point is an intersection, not the newest position, because an index one of those
producers has not finished with must not be skipped. An element that arrived and went unhandled is
still delivered to whichever version takes over.

## State takeover

> **Status: [Decided]** for every branch and for branch-and-reload
> (`a_refused_branch_and_reload_leaves_no_entry`,
> `a_childs_reload_keeps_its_own_accumulated_value`).

**A reload is refused unless the new version can receive the state its predecessor holds.** The
predecessor is the branch's running version, or the parent's for branch-and-reload, per [A branch
is created by branch-and-reload](#a-branch-is-created-by-branch-and-reload). For
each mutable variable the predecessor holds a value for, the new version either **inherits** it or
**loads** it under another name. A variable that does neither has nowhere for its value to go, and
the reload is refused.

**Identity**, meaning which declaration a value belongs to, is checked separately: a value landing
in its neighbour's variable is receivable, so takeover does not catch it. It is the third and fourth
refusals of [Six refusals](#six-refusals).

`LiveProgram::check` runs both checks before anything is torn down, for `reload` and
`create_branch` alike. It compares the variables the predecessor holds against those the new version
declares, read off its planned tree (`OpConversionContext::state_conflicts`). A refused reload
leaves every branch whole and serving.

### Inherit and load

**Inherit** is the default and needs no annotation. A variable the new version declares under the
same identity takes the value it held, whether or not anything names it. Identity is a `VarPath`:
the scope the variable's store stands in, read off the site that names the store
([sites.md](sites.md#stores)): the run, each call that reached it and the author-written bindings
around it, outermost first. Then come the variable's own spelling and the store's position among the
stores sharing both.

**Load** is `@LoadFrom(x)`, which decorates a declaration and binds it to the value the predecessor
held for `x`, read once when the replacement takes over ([chl-spec, "8.8
`@LoadFrom`"](../../../docs/chl-spec.md#88-loadfrom)):

```python
# v1
qty: Mut(Map(String, Int), Txn) := Map::empty

# v2
@LoadFrom(qty)
held <: Map(String, Int)
qty_units: Mut(Map(String, Int), Txn) := map([k: q * 10000 for k, q in held])
```

`x` is a name the predecessor declared, so the version being compiled need not declare it. Renaming
a variable and retiring one are therefore the same operation with different targets. The load binds
an ordinary binding, and it is a snapshot: the value is what the predecessor held at the instant of
the takeover, constant from then on.

### A load names a specific predecessor

Compiled with no predecessor, a source containing `@LoadFrom(x)` is a compile error naming `x`, so a
version containing one is an upgrade of a specific predecessor. The predecessor today is the
in-process `Offer`, which stops such a version being deployed into a fresh environment, a new
region, or CI. A durable store would be a second kind of predecessor, and durable state is
[Sketched](../../../docs/design.md), so which predecessors a load may name is settled there. The
remedy meanwhile is the version with the migration taken out. It retires nothing further, because a
name loaded and not declared is gone after the version that loaded it.

Lowering erases the decorator: the statement becomes a `let` bound to `TypedExprNode::LoadFrom`, a
leaf holding the source's own spelling and resolved at operator conversion. That is `Source`'s
shape, for `Source`'s reason: the name addresses something the compilation is handed, not something
the tree computes. It is not a variable reference, so no scope resolution reaches it and `uniquify`
leaves the spelling alone. The version that retires `x` has no binder for it to refer to.

A loaded value whose extent is a function is built with `Constant::from_bindings`, which tiles it
as a one-level `DataFunction` (`src/interpreter/design-operators.md`, "Tile Operators") rather than
as a bindings table a consumer applies. The value alone does not say which of the two it is, so the
site holding it decides. That is what lets a comprehension iterate a loaded collection, and so what
makes a unit change on persisted state a declaration.

### Which variable a load site addresses

A load site has two names in play. The **loaded spelling** is the `x` of `@LoadFrom(x)`, a variable
of the predecessor. The **target** is the binding the decorated declaration introduces, a variable
of the new version:

```python
@LoadFrom(qty)      # `qty` is the loaded spelling
qty_units: Int      # `qty_units` is the target
```

`state_identities` assigns stores and load sites their addresses in one walk, both read off sites
([sites.md](sites.md#stores)). A store's address is the scope it stands in (`VarPath`). A load
site's address is the scope of the declaration it decorates, resolved outward the way a name
resolves in the source: the innermost enclosing scope holding a store of that spelling wins. Outward
means the site's own scope and the scopes enclosing it, never a scope below one of those. A load
inside a stateful function's body finds the `` `a`.`count_by()`.`total` `` of its own instantiation,
and the same spelling written at the top level reaches nothing. A diagnostic names the spelling
alone, because that is what the source contains.

**The target contributes no scope segment.** The declaration's place stands in the bindings around
the statement, not in its own target, so nothing is declared under the target. A segment for it
would also move the search's innermost candidate onto a variable no source can mean: a predecessor's
declaration of the loaded spelling inside an instantiation bound to the target's own spelling.

**A scope holding one store of the spelling answers whichever site asks**: one declaration of an
enclosing scope, reached by a site per instantiation. **A scope holding more than one is refused**,
and scopes that differ only in a call's position count as one (`unpositioned`). Such stores are the
anonymous call sites of one stateful function, or loops writing one variable in turn, told apart by
position alone, and a load cannot confirm a position. `site_moved` catches a store moving between
such positions by the retired site's content, and a load has edited that content at every site it
sits in, so pairing site 𝑖 with store 𝑖 would hand each site its neighbour's value on a reorder.
Binding each call site to a name gives the load a scope that resolves, and the refusal says so.

**Resolution reads what the predecessor declared, not what it holds a value for.** A store the
running program never drove holds no value and is still the variable the name means. Answering from
the values would report such a name as addressing nothing, and refuse the version for dropping a
variable it says where to put. That is why a spelling nothing holds is two refusals below.

### A loaded value summarizes positions

A store's value at position 𝑝 summarizes every position below 𝑝, being their fold. Whether a rebuilt
store resumes above the positions its seed summarizes, or begins at its input, is `continues`, which
each store builder hands to `OpConversionContext::iteration_input`. It is a question about the seed,
not about the variable. An ordinary reload answers it by identity, because a variable carrying its
own value carries its own positions. A load breaks that: the target's identity is new while its
value is one the predecessor folded positions into. So `continues` also reads the nodes the
`@LoadFrom` leaf reaches (`is_a_load`).

The answer is per store, because one store drives one position sequence: a key added beside one that
resumes begins wherever that store resumes, per [A variable that begins above its loop's
input](#a-variable-that-begins-above-its-loops-input).

### Typing a load

Inference gives the `LoadFrom` node a fresh variable, and the declaration's annotation pins it.
Nothing in the source names the predecessor's type: the values arrive at operator conversion, after
inference, and a runtime `Value` carries no CCL type. What the predecessor holds is checked against
what inference concluded, by the same comparison a declaration gets. A record annotated at one of
its two fields is refused (`StateConflict::LoadFromAt`), not narrowed, because a value read at
another shape becomes a constant of the wrong extent and the operator built around it fails on its
first pull.

### Six refusals

- **A variable the new version neither declares nor loads.** Its value has nowhere to be seeded.
- **A variable it declares, or loads, at a different type.** Its value cannot seed a store built for
  another shape. Allowed through, the store is constructed around a constant of the wrong extent,
  and the process dies on the next pull (`Scalar(Strings([…])) vs Scalar(Int)`) and takes every
  endpoint with it.
- **A value that would move between two declarations the source does not distinguish.** Two
  anonymous call sites of one stateful function are told apart by position alone, so reordering
  them, or inserting a third ahead, hands each variable its neighbour's value. The site's own
  content catches it: a site whose body the reload edited is gone from the new version, and one
  still present under a different variable has moved (`site_moved`). The refusal names both
  declarations and says that binding each call site to a name makes the edit carry
  (`swapping_two_anonymous_call_sites_is_refused`).
- **A `@LoadFrom(x)` where the predecessor declares `x` more than once under one scope.** This is
  the same move with the load's own edit in the way, per [Which variable a load site
  addresses](#which-variable-a-load-site-addresses).
- **A `@LoadFrom(x)` naming a variable nothing holds.** Either no variable of that spelling is in
  scope at that point in the predecessor, or one is and the predecessor has decided no value for it:
  a store nothing reads is never driven, so it declares its variables and hands on nothing. The two
  are reported separately, because in the second case the source is right about where the value goes
  and only the value is missing.
- **A variable held, declared or loaded at a type that mentions a nominal type.** An extent leaves
  out the type's name and its declaration's refinements, so the second refusal would let through a
  value the spec refuses, per [A nominal type is compared by
  declaration](#a-nominal-type-is-compared-by-declaration). Until that comparison exists, every
  such variable is refused (`StateConflict::NominalState`), an unchanged declaration included.

Nothing else is refused. A lost value is refused because the program carries on answering afterwards
with only the accumulated history gone, so the author has nothing to notice. One other outcome is
silent in the same way, and it is reported instead of refused, off the same tree at the same moment:
a loop that begins above the beginning of what it reads, per [A variable that begins above its
loop's input](#a-variable-that-begins-above-its-loops-input). Everything else either works or fails
visibly.

### A nominal type is compared by declaration

> **Status: [Prescribed].** Until it is implemented, a reload refuses every variable whose type
> mentions a nominal type (the sixth of [Six refusals](#six-refusals)).

The second refusal compares types after inference, and a nominal type survives inference, so the
comparison sees the nominal type and not only its constructors' parameter types. The rules a stored
nominal value has to meet are
[chl-spec, Reloading a nominal type](../../../docs/chl-spec.md#reloading-a-nominal-type). Comparing
parameter types alone would admit two values the source tells apart: a renamed type, and a value
that fails the new version's refinement while holding the same scalar.

A carried value's tags name its declaration as the predecessor defined it (`nominal-types.md`), and
a changed definition has a new id. So where the comparison accepts a changed definition, the swap
re-tags each carried value of the type with the new id, in the same pass as the constructor renames
below, and carried and new values compare in the new declaration's order.

The check needs the predecessor's declarations as well as its types, because a constructor is paired
by name, or by `@RenamedFrom`, and its parameter types compared under the arguments of the run that
holds the value. A stored value names its constructor, so the pairing is by that name, and
reordering a declaration's constructors changes no stored value. A constructor renamed with
`@RenamedFrom` is rewritten to its new name in each stored value at the swap, so no later version
needs the old name. The rewrite runs between steps 4 and 5 of [Order of a
reload](#order-of-a-reload), once the predecessor's values are offered and before a store seeds from
them. It visits every stored value of the type, those nested in collections included, so it adds to
the pause the swap already takes (the **Open** note there). Whether a runtime `Value` also carries
its nominal type is open with erasure in the spec ([A nominal type is
opaque](../../../docs/chl-spec.md#a-nominal-type-is-opaque)).

## Where a rebuilt store picks up

> **Status: [Decided].**

**A rebuilt store resumes each carried variable from the value its predecessor held, not from the
declared init.** Editing a loop changes what it does next without discarding what it accumulated:
editing how a guestbook formats an entry leaves the recorded entries as they were and formats the
next one the new way. A variable carrying nothing starts at its declared init, per [A variable that
begins above its loop's input](#a-variable-that-begins-above-its-loops-input).

Three things decide where a store picks up, and two of them are handed over:

**The value** is handed over. A store's value rides its own cyclic `FanOut` as a `Tile::Store`, so
`live_state` reads each carried key off `FanOut::cached_tile` with `store_frontier` and
`store_value_at`, `Offer::mutable_state` carries it, and the rebuilt store seeds from it under
the variable's `VarPath`. Reading the fan's own memo, rather than a copy kept beside the operator,
keeps this off the shared-state ledger `./ci.sh shared_state` maintains: no value crosses between
operators outside a tile.

**The name** addresses the value. State is keyed by `VarPath`, so a stateful loop added anywhere
shifts nothing: `` `a`.`n` `` is `` `a`.`n` `` however many other `n`s the version declares
(`a_loop_added_ahead_of_a_same_spelled_one_starts_at_its_init`,
`reordering_two_same_spelled_variables_keeps_their_state_apart`). The spelling carries the meaning,
because a writer's write set is keyed by the variable written, and the scope tells two declarations
of one spelling apart. Positions are used only for the shapes the source names nothing in: two
anonymous call sites of one stateful function in one expression, `f()` and `f()#1`, and loops
writing one variable in turn. A reorder that edits both bodies at once leaves neither site present
to recognise, so the position decides and the values cross.

A spelling is not unique, and nothing computed can stand in for one. A declaration can be shadowed,
and a function holding a stateful loop declares one variable per call site once inlining has cloned
its body. Two instantiations can then differ only in their writer bodies after substitution, so a
content-derived identity either fails to tell them apart or changes under the edit state has to
survive. The scope a site states is what is left, the calls and bindings around the store, and one
walk (`state_identities`) assigns identity for both the guard and conversion to read.

**The position** travels with the kept iteration operator and is not carried. A rebuilt store
resumes one position past what its predecessor's slot of the iteration operator released
(`FanOut::released_position_of`), which is where the retired recurrence had reached, per [A drive
runs one position behind its decision](#a-drive-runs-one-position-behind-its-decision). The store's
seed tick (`CommitEngine::seeded_at`) and the drive's cursors both come from that one number. A
variable whose new version reads a different iteration seeds its value and takes that iteration's
position. That is a variable moving between loops, or a program moving to another port: the
positions it is about to decide belong to something its predecessor never read, so none is decided
twice and none is skipped, while the value goes on.

**Starting again is not starting at `0`.** A loop's iteration built fresh over a source starts at
`first_position_for_a_new_producer`: `0` for a source nothing has read, and the released frontier
otherwise, because another loop may have been reading and releasing it all along. Basing a drive
below that makes it wait for an element that is not coming, which is a silent stall rather than a
wrong answer. A store the version adds is subject to the same rule
(`a_stateless_loop_may_gain_an_accumulator_over_an_advanced_source`).

A fold over a collection that carries a value resumes over the kept iteration at the position it
reached, so an edit inside the loop governs the remaining elements, and a fold over another
collection is a different node, which rebuilds the iteration and starts that collection from its
first element. An edited collection is another collection unless its binding is identified
([An edited collection is folded whole unless it is identified](#an-edited-collection-is-folded-whole-unless-it-is-identified)). The resumed store seeds tick `0` with the value handed over, so a reader enumerating
the whole collection reads that value for the positions the predecessor decided. A fold caught
partway keeps what the retired version decided below the swap, and the new version decides the rest
(`a_fold_interrupted_partway_resumes_at_the_position_it_reached`).

A transaction's drive counts in its writer's iteration input and takes a kept one's position
(`a_transaction_over_a_fixed_collection_does_not_replay`). Over a rebuilt iteration it starts at `0`
whatever its source has done, because it finds its next item by scanning up from its cursor: an
advanced source costs it a comparison where an induction drive's window would stall
(`a_stateless_route_may_gain_a_transactional_writer_over_an_advanced_source`). A store with more
than one writer needs nothing extra, because each site's iteration is its own node and each drive
reads its own input's position.

A rebuilt drive is handed elements its predecessor already decided. The release state a source hands
a newly registered producer runs below the store's resume position rather than deciding it, because
a drive holds the input it reads one position back through, so the drive holds those elements
without re-deciding them.

A store over a rebuilt iteration over a source resumes one past the last position its predecessor
decided. Its resume position is `first_position_for_a_new_producer`, one past what the predecessor's
producers released, and an induction drive releases its source through the position it has emitted
(`InductionDriverProducer::reclaim_consumed`). The store seeded with the carried value therefore
decides each later position once. A fold of `1, 2, 4, 8` whose iteration a reload or branch-and-reload rebuilds
before `16` arrives folds only `16` on top of the carried `15`
(`a_rebuilt_iteration_resumes_one_past_its_predecessors_last_position`).

### A variable that begins above its loop's input

A recurrence starts at a position and folds upward from it, so which position it starts at and what
its input can offer are one question. The answer is per store: one loop drives one position
sequence, and a store's variables share it.

A variable **carrying a value**, inherited or loaded, has had every position that value summarizes
folded into it. Its loop takes the retired iteration and starts one above what that iteration
released, so no element is folded twice. That is property 1 of
[Reload](/docs/operational-semantics/semantics.md#4-reload). A loop whose iteration the reload
rebuilds does not take the retired iteration. Over a source it starts one past the last position the
retired iteration decided, per [Where a rebuilt store picks up](#where-a-rebuilt-store-picks-up), so
no element is folded twice there either.

A variable **carrying nothing** starts at its declared value, which summarizes no position, so it
wants its loop's input from the beginning. It gets that only where the loop's input is rebuilt,
which happens where nothing in the store carries and the input's term can be built again: a fresh
iteration over a collection of literals starts at `0` and folds it whole. Otherwise the loop is the
retired one continued, and the variable begins wherever that loop resumes. That includes a variable
added to a loop whose other variables carry.

A source and a collection are one case. A source offers a new producer what its retired producers
had not released, and a kept operator holds what its retired consumers had not released: one
condition, read off two mechanisms. A term can be built again exactly when it reads no source, which
`OpConversionContext::recomputable` answers.

`unreadable_inputs` reports every variable that begins above its loop's input, in the reload's
report and in `/diff` before that. It reports instead of refusing, because the elements are gone and
folding from here is all that is left. The source does not say which was meant: an accumulator added
to a live endpoint intends a running total from here, a view over a retained feed intends the whole,
and the two are the same term. The declaration is where that belongs, and until it can say so the
report makes the choice visible.

The cases: `a_loop_may_gain_an_accumulator` (the added variable begins where its loop is, though the
loop's other variables carry),
`a_stateless_route_may_gain_a_transactional_writer_over_an_advanced_source` (a commit drive starts
at `0` and scans up, so its source decides where it begins),
`a_loop_that_cannot_read_its_collection_from_the_start_is_reported` (nothing in the store carries
and the input reads a source), and `a_loop_added_over_a_buildable_collection_reports_nothing` with
`a_loop_added_over_a_folded_collection_reads_it_whole` for the case that is rebuilt.

## Identified domains

> **Status: [Prescribed].** [Identified domains](../../../docs/durability.md#identified-domains)
> in the durability model decides the semantics, and this section prescribes the mechanism. None
> of it is implemented, and `@Named` does not parse
> ([8.10 `@Named`](../../../docs/chl-spec.md#810-named-decided)).

**A binding decorated `@Named` is paired across versions by its `VarPath`, and the positions of the
collection it binds are carried across every edit of its term.** The pairing is the one
`state_identities` assigns a store ([Inherit and load](#inherit-and-load)): the scope the binding's
site stands in, the binding's spelling, and its index among the identified bindings sharing both.
Step 5 of [Order of a reload](#order-of-a-reload) takes the correspondence
(`compile_replacement`), which pairs an identified binding by that path before it pairs anything by
content, so an edited term under an identified binding is a rebuilt operator at a paired node, not
a new node, and a renamed one is paired through `@RenamedFrom` or refused.

A source and a feed are identified by declaration and need nothing here: their positions are
carried by the release model, per
[Where a producer registering now starts](#where-a-producer-registering-now-starts), and a loop over
a feed takes its position from the row's feed key
([A loop over a feed outlives a rebuild of the feed](../../../docs/durability.md#a-loop-over-a-feed-outlives-a-rebuild-of-the-feed)).

### What the offer carries

The offer gains two things for each identified collection the predecessor holds, beside the values
of its mutable variables (`Offer::mutable_state`):

- **The collection's positions**, with the generation each was minted under. The new version's
  term mints only the positions its predecessor lacked, under the generation current at the swap,
  and a reload marked `@Discard` starts a new generation first
  ([Generation](../../../docs/durability.md#terms)).
- **The decided region of each term over it that the new version rebuilds**: the tile the term
  holds inside its boundary guard, read off its fan-out's memo as `live_state` reads a store's
  value. The rebuilt operator seeds from that region and computes its new definition outside it
  ([A term rebuilt over a carried domain keeps its decided region](../../../docs/durability.md#a-term-rebuilt-over-a-carried-domain-keeps-its-decided-region)).
  `OperatorMap::handover` passes live producers today, and a rebuilt `map` holds no state, so the
  carried region is the first state a stateless operator takes. It rides the reload's write
  ([Checkpoints](../../../docs/durability.md#checkpoints)), and the operator forwards releases
  below it as it does today.

A reload marked `@Discard` cancels each in-flight position the edit drops, by prefix: the terms over
the collection drop what they hold at it, a client with a call pending at it reports the call
`unknown`, the input retained for it is released, and the reload's entry records the cancelled keys
([Extending and dropping positions](../../../docs/durability.md#extending-and-dropping-positions)).

### Refusals

These join [Six refusals](#six-refusals), checked by `LiveProgram::check` off the planned tree
before anything is torn down:

- **An identified binding the new version neither declares under the same `VarPath` nor names with
  `@RenamedFrom`**, without `@Discard`. Deleting it drops every position.
- **An edit that drops a position of an identified collection**, without `@Discard`. For `range`,
  a literal and a product of them the positions are the domain type, `0..𝑛` or a tuple of such
  ranges, so the dropped positions are read off the two planned trees. A `groupby`'s positions come
  from its input's data, so an edit of its term drops none, and a product over a source drops
  positions only through a component whose positions are a type.
- **An edit that changes the type of the positions**: a product of two collections to a product of
  three, a `groupby` keyed by `String` to one keyed by `Int`. The carried positions are not
  positions of the new collection.
- **`@Named` on a binding whose term is not a minter of values**: a map, a filter, a comprehension,
  a feed, a mutable variable or a source.
- **Two bare calls of a function holding an identified binding, reordered.** This is the third of
  the six refusals, because the binding is paired as the stores it sits beside are.

### An edited collection is folded whole unless it is identified

A mutable variable keeps its value across every reload by its `VarPath`, and a collection keeps its
positions only when its binding is identified. The two carry separately, so a fold over an edited
collection that is not identified folds the whole new collection onto the value the variable
carried.

```python
def g(i):
    i * 10

def f(xs):
    total := 0
    for x in xs:
        total := total + x
    total

idx = [0, 1, 2, 3, 4]          # v2: [0, 1, 2, 3, 4, 5]
f([g(i) for i in idx])
```

v1 runs to the end and holds `100`. The reload edits `idx`:

| `idx` | What the reload keeps | Value after the reload |
| -- | -- | -- |
| not identified | `total = 100`. The edited literal is a new node, so the fold over it is a fresh iteration that reads the new collection from `0` | `250` |
| `@Named` | `total = 100` and positions `0` through `4`, which the fold released. The fold resumes at `5` | `150` |

The first row is the rule of [Where a rebuilt store picks up](#where-a-rebuilt-store-picks-up),
pinned by `a_fold_over_another_fixed_collection_starts_it_from_the_beginning` and
`a_loop_added_over_a_folded_collection_reads_it_whole`. A deployment that restarts the process
restarts `total` at `0` as well and reaches `150` either way. Here the value outlives the version
and the collection does not, unless the author says it does, and nothing in the program says that
the new list continues the old one. With `def f(xs): sum(xs)`, which keeps no variable, both rows
give `150`.

### Branch-and-reload

Branch-and-reload carries each identified collection's positions, and each rebuilt term's decided
region, from the parent's offer as a reload carries them from the predecessor's, and the parent
keeps its own operators ([A reload changes no other branch](#a-reload-changes-no-other-branch)).
A `@Discard` in the branch cancels the positions the branch's own operators hold and none of the
parent's.

### Tests that pin this section

The implementation adds these cases to `tests/it/hot_reload/cases.rs`:

- `an_identified_collection_extended_after_the_fold_ran_to_the_end_folds_the_new_element_alone`:
  the `150` row above.
- `an_identified_collection_extended_mid_fold_resumes_at_the_position_it_reached`: a fold caught
  at position `3` keeps its value through `2` and folds `3` through `5`.
- `a_term_rebuilt_over_an_identified_collection_keeps_the_values_its_predecessor_decided`: the
  `doubled` example, read through a reader the new version adds.
- `dropping_a_position_of_an_identified_collection_without_discard_is_refused`.
- `a_discard_on_an_identified_collection_cancels_the_positions_it_drops`, once a call outside the
  program exists to hold a position.
- `renaming_an_identified_binding_without_renamed_from_is_refused`.
- `named_on_a_map_is_refused`.

### Left to a follow-up

- **`/diff` reports the in-flight positions of each identified collection the reload edits**,
  beside `unreadable_inputs`, so the author sees which positions the edit continues under the new
  definition before loading it.
- **`@Discard` only where a dropped position is in flight.** Dropping released positions could go
  unmarked; the rule above requires the mark for every drop.

## The reload lifecycle

> **Status: [Decided]** for every branch's reload and for branch-and-reload, pinned by the cases
> each step cites and by `a_childs_reload_keeps_its_own_accumulated_value`,
> `branch_and_reload_creates_a_branch_forked_from_its_parent`,
> `a_refused_branch_and_reload_leaves_no_entry` and
> `a_lagging_branch_does_not_make_a_reload_fold_twice`.

A reload is a **swap**: the reloaded branch's subscriptions are dropped and the replacement's are
built, so one version of that branch is subscribed at a time and nothing observes a half-swapped
one.

### Order of a reload

1. Render the difference between the predecessor's source and the new one, which compiles both to
   `Phase::Channelize`.
2. Compile the new version to `Phase::Planning` against the endpoint registry, binding any port it
   adds and registering no route, and run the state-takeover guard on the planned tree. Neither step
   builds an operator, so a version that fails either leaves every branch serving, and a refusal
   hands the ports back (`release_unrouted_ports`). The report of every variable that begins above
   its loop's input comes off this tree and is carried in `ReloadReport`, not rendered into the
   difference.
3. Record, for each source, where producers registering from then on start
   (`GlobalContext::carry_release_from`, `carry_release_to_new_producers`): where the predecessor's
   producers stopped, per [Routes across branches](#routes-across-branches). This runs while the
   predecessor's producers all exist. Then tear down the branch's graph: drop its outputs, which
   stops every sink consumer it holds. A sink consumer belongs to the compile that built it, so to
   exactly one entry, per [The branch table](#the-branch-table). Branch-and-reload tears nothing
   down: it builds no copy of the parent's entry, and the parent's sink consumers stay the
   parent's.
4. Offer the predecessor's operators and stores to the next compilation
   (`GlobalContext::offer_predecessor`, `OperatorMap::handover`). The operator map is offered by
   reference: for a reload the branch's own entry, which the branch replaces at step 5, and for
   branch-and-reload the parent's, which stays the parent's.
5. Compile and subscribe the new version against the same registry, which binds every endpoint a
   running version left open and opens the ones it adds, and retires every route no branch's
   version binds. This compile diffs its own tree against the predecessor's (`compile_replacement`)
   to get the correspondence reuse is keyed on. The branch's entry becomes what it recorded
   (`GlobalContext::take_operator_map`), and its version number rises by one.
6. Notify each of the branch's sinks, so whatever is already available is pulled.

Where each part of a program stands after a swap:

| Part of the program | Where it starts | Mechanism |
| --- | --- | --- |
| An operator the new version also has | Where it already was; nothing is replaced | Node correspondence, one more `FanOut` slot |
| A rebuilt map or feed over a kept operator | What the reader it replaces released | Its slot starts at that reader's slot (`FanOut::slot_read_by`) |
| A rebuilt map or feed over a source | What the predecessor's producers on that source released | `carry_release_to_new_producers` |
| A rebuilt recurrence over a kept iteration | One past what its predecessor's drive released | `FanOut::released_position_of` |
| A rebuilt recurrence over a rebuilt iteration | Where that iteration begins: a source's carried release, or `0` for a collection | `first_position_for_a_new_producer` |
| A rebuilt term over an identified collection ([Prescribed](#identified-domains)) | The region its predecessor decided and no reader released is carried; the new definition computes the rest | The offer's carried regions, in the reload's write |
| A rebuilt recurrence over an identified collection ([Prescribed](#identified-domains)) | One past what the carried iteration released, as over a kept iteration | `FanOut::released_position` |
| A transaction writer's drive | Its writer's iteration input where the reload kept it, and `0` over a rebuilt one | Absolute item positions, released on the commit-ack |
| A rebuilt store's commit tick | `0`, seeded from the carried value | Private and restartable |
| A route, its listener, and the requests behind it | Where they were, while any version still binds a route on the port | `SourceSinkRegistry` |

Step 1 opens nothing. Rendering a difference runs with `Endpoints::Inherited`, so a route the
registry does not hold is named rather than opened: the context is thrown away but a socket is not,
and opening one would make asking a question change what the program serves.

Step 2 binds ports, because a compile naming its addresses skips binding. A port already in use (a
typo, the program's own control port, a port another process holds) would otherwise fail first at
step 5, after step 3 had torn the running graph down, as the panic step 5 documents. Taking the port
at step 2 makes it an ordinary compile error raised while the program is whole, and taking it rather
than probing means nothing can claim the port in between
(`a_version_naming_an_unbindable_port_is_refused`).

Step 2 registers no route. It runs with `Endpoints::BindPort`, which lowers a route the registry
does not hold to an `UnopenedRoute` after binding its port, and step 5 registers the route. An entry
step 2 put in a listener's routing table would outlive a refusal, and its channel's receiver would
go with step 2's context. The dispatcher would then send each request for the address to a channel
nobody reads, and the address would answer 500 rather than 404
(`a_refused_version_leaves_the_route_it_adds_unserved`). A port that a refused version adds holds
no route, so the refusal releases it (`a_port_a_refused_version_adds_is_released`).

Steps 3 and 4 come after step 2, so a rejection is never destructive, and before step 5, so what the
new version inherits is held by the offer and not also by a running graph of the same branch.

Step 6 is needed because an operator notifies from inside `subscribe` (an induction store does, to
start its loop), and a sink consumer's producer does not exist until `subscribe` returns. Those
notifications reach a consumer with nothing to pull and are dropped. A first compile is covered
because a source holding data reports it as new on the next poll. A replacement is not, because the
version it replaces already took that report, so without step 6 a reload installed while work is
outstanding (a fold caught partway, a request accepted and not yet answered) sits until the next
arrival (`a_version_installed_mid_fold_is_pulled_without_a_new_arrival`).

An accepted reload compiles four times: twice for the diff, once to `Planning` for the guard and the
report, and once for real. `run_frontend` goes from source to a stop phase and cannot continue a
stopped tree into operator conversion, so the guard's tree is not the one that gets built, and
`LiveProgram::reload` documents a panic for the two compiles disagreeing. `/diff` compiles
three times: the same two, and a `Planning` tree of its own for the report. Reuse is keyed on step
5's tree, because a node's identity is its address and a correspondence taken against step 1's or
step 2's tree would name nodes the built graph was not built from.

> **Open: the swap pauses the process.** Steps 3 to 5 run between two pulls with `&mut self`, and a
> rebuilt store folds what its input offers before the new version answers anything. A `@LoadFrom`
> whose initializer is a comprehension over a large map computes that migration inside the swap. The
> endpoints stay bound, so nothing is lost, but nothing is served until the largest migration
> finishes. With branches, a branch's reload pauses every branch in the process.

### The swap is a runtime coordinate

The swap has a place in execution order and no place in any domain the program has.

**It is totally ordered against everything.** The driver services the control port between two
pulls, `LiveProgram::reload` takes `&mut self`, and one version of a branch is subscribed at
a time, so every operator in the process has an unambiguous before and after.

**It is not a position.** Positions are indexed by the reading loop
([mutability.md](mutability.md)), each store has a private commit tick, and a rebuilt store restarts
at `0` seeded from the carried value. At the instant of a swap one source can be at 8,000, another
at 7, and each store at its own tick, and no number names the swap in a way any two of them agree
on.

So **a swap is atomic in subscription and non-atomic in position**. No operator observes a
half-swapped graph, and the positions the new version resumes at are per operator and unrelated.
That keeps independent loops independent: a transaction's drive over a rebuilt iteration starts at
`0` while another loop continues at 8,000
(`a_stateless_route_may_gain_a_transactional_writer_over_an_advanced_source`). It also needs no
barrier, where a program-wide clock would need a quiesce that makes a fast loop wait for a slow one.

What it costs:

- **No state as of a position.** Reloading the previous version reinstalls it; nothing restores
  state as of position 𝑝.
- **No program-wide as-of.** What the program held at the swap can be asked per store, not across
  stores, because there is no consistent cut to query.
- **Answer order and arrival order come apart.** A request buffered before a swap is answered after
  it by the new version (`a_request_that_arrived_before_the_swap_is_answered_after_it`). Each
  request is answered by exactly one version of a branch, and arrival order does not say which.

## Sources and sinks outlive a version

> **Status: [Decided]** for every branch. The registry is the process's, and [Routes across
> branches](#routes-across-branches) says what retires a route once several branches bind it
> (`the_last_branch_cannot_be_deleted`).

A `SourceSinkRegistry` (`ccl/context.rs`) holds a program's open data sources, the reply sink of
each open HTTP route, and the listener behind each bound port. A listener's socket, its
routing-table entry, and the requests buffered behind it are program state, not compilation state,
and they outlive the version that opened them.

Compiling any version seeds a fresh `LoweringContext` from that registry. A run of
`std::http::serve` naming a route the registry holds binds it, keeping the listener and everything
buffered behind it. The compile that installs a version opens a route the registry does not hold,
and the compiles before it open none ([Order of a reload](#order-of-a-reload)). Adding a route
therefore works: the added route serves as soon as the swap completes, and what was already there
keeps its state. Routes are keyed by their source name, not by the response binding's name, which a
new version may spell differently. Seeding the registry is also what lets `/diff` be answered about
a running program: compiling the new version in a fresh `GlobalContext` would try to bind a port the
running program holds and fail.

### A route a version stops serving is retired

Removing a route is accepted, and the route goes with it. Left registered, the address would
keep matching requests and buffering them for a reader that no longer exists, and the client would
wait on a reply nobody computes. `SourceSinkRegistry::retire_routes_absent_from` compares the routes
the registry holds against the union of the routes the pass bound and the routes every other
branch's version binds, and unregisters the difference, so the address answers 404.

A request that arrived before the unregister has no version left to answer it, and retirement
answers it with the same 404. The source holding such a request outlives the route, because a
retired version's operators sit in the next compilation's offer and reach the source through
it, so nothing else ends the client's wait. `DataSourceDomainExtentImpl::answer_in_flight` drains
both stages a request waits at: the dispatcher's channel, before the source has accepted it, and the
shared pending map, after. The stage a request reached therefore does not decide what its client
sees (`a_request_that_arrived_before_its_route_was_retired_is_answered`).

Retiring belongs to installing a version or deleting a branch, not to compiling one. It runs in
`compile_version`, which installs both a first version and a replacement, and in
`LiveProgram::delete_branch` (`GlobalContext::retire_routes_absent_from`), not in `run_frontend`. A
diff compiles the new version against the running registry, so a compile that unregistered a route
would make `/diff` change what the program serves
(`diffing_against_a_version_that_drops_a_route_does_not_retire_it`).

The port goes when its last route does. While a sibling route survives there the listener stays, so
the retired address answers 404 rather than refusing a connection. Once nothing is registered,
`release_unrouted_ports` drops the listener and the socket closes, so a version that moves its
endpoints to another port releases the one it left. `SharedHttpServer` holds the listener beside the
dispatcher thread and unblocks the thread on drop, so the thread's own shutdown path runs and its
`Server` goes with it (`a_port_whose_last_route_goes_is_released`).

### A subscription lasts as long as its producer

Registrations for a compiled version end when its producer graph is retired. Fan-out slots use
weak ownership; sources track producer release records; sink operators hold their consumers
weakly.

- **Fan-out slots.** Each entry in `FanOutShared::slots` holds a weak reference, and the strong
  side lives in the `FanOutProducer` that slot handed out. A dead slot is skipped and renumbered per
  [Guards intersect at a fan-out](#guards-intersect-at-a-fan-out).
- **Source release records.** The producers of `IterateExtent` and `MapResultWithSource` register
  with the sources they read (`DataSourceDomainExtentImpl::register_reader`) and hold the
  `SourceReaderRetirement` that call returns. Dropping the producer drops it, removing its release
  records so a retired reader no longer constrains the release intersection.
  `SourceRegistry` keeps strong source handles for inspection and route retirement; it registers
  no notification consumers.
- **Sink dispatch.** `compile_program` subscribes a sink's operator with a weak handle on the
  `SinkConsumer`, and the program's `CompiledOutput::sink_consumer` owns the strong side. The
  consumer owns its producer slot. Dropping the output, at teardown or with its `CompiledProgram`,
  therefore ends dispatch. An operator the next version carries forward still reaches the old
  consumer, but only through the weak handle, so it queues no sink work. Dropping the consumer also
  drops the operators behind it, which lets the fan-outs they subscribed to see those subscriptions
  end.

### Nothing inside a fan-out owns it

A fan-out owns its input chain through `FanOutShared::producer`, so a handle on the fan-out held
from inside that chain closes a cycle and nothing in the subgraph is freed. `FanHold` names the
distinction that avoids it: a downstream reader owns the fan-out, and a reader inside its input
chain does not. Two readers sit inside:

- **The input notification consumer.** `FanOutSlot::subscribe` hands the input a consumer that
  forwards notifications to the fan-out's consumers. It holds a weak reference and forwards
  nothing when that reference cannot upgrade, after the fan-out is gone.
- **A store's recurrence.** A store's driver reads the store to recover each position's prior value,
  and a transaction's writer reads it to decide a commit. Both hold the store by
  `FanOut::recurrence_slot`, and both read only while the fan-out is pulling the chain they sit
  in, so the fan-out is alive for the whole read.

This frees a retired version's operators, and the release bookkeeping depends on it: a source hands
back a producer's release record from that producer's `Drop`, so a producer that outlives its
version goes on constraining the agreement from where it stopped, and the next version is offered
what the retired one already committed (`a_second_reload_does_not_replay_what_the_first_committed`).
The branch table relies on the same property: an operator no entry holds is freed, per [The branch
table](#the-branch-table).

## What a reload does not do

> **Status: [Decided]** as a scope decision.

- **Start a carried variable from its declared init.** It resumes from the value, per [Where a
  rebuilt store picks up](#where-a-rebuilt-store-picks-up).
- **Reuse across a change of shape.** Reuse is all-or-nothing per node.
- **Reuse at every node.** Reuse needs a fan-out at the node, and one sits at three kinds of node,
  per [A split sits at a fan-out](#a-split-sits-at-a-fan-out).
- **Run two versions of one branch.** The replaced version of the reloaded branch is dropped, except
  for the operators another branch holds.
- **Merge two branches' histories.** A store two branches share stops being shared at the first
  reload of either that rebuilds it, and no reload makes them share it again.
- **Promote a branch.** A branch's state never becomes another branch's. The operations are the
  verbs of [The control port](#the-control-port).
- **Restore state as of a position.** Iteration positions belong to loops and commit ticks to
  stores, and no program-wide instant exists to restore to.

## What the guard lets through

> **Status: [Decided].**

The guard accepts every edit that leaves the state takeable:

| Change | Outcome |
| --- | --- |
| Logic of a loop or a transaction writer | Accepted; the variable resumes |
| A loop gains an accumulator under a new name | Accepted and reported; the others resume, and the new one starts at its init and folds from where the loop has got to, since one loop drives one position sequence |
| A variable's declared init changes, type unchanged | Accepted; the carried value wins, and the init is only for a fresh start |
| A whole stateful loop is added under new names | Accepted; existing state is untouched. It folds its input whole where this version can build that input again, and from where that input starts where it cannot, which is reported |
| A route serving statelessly gains a transactional writer | Accepted and reported; the writer commits from the next request, replaying none the route already answered |
| A route is added | Accepted; it serves as soon as the swap completes |
| A route is removed | Accepted; the route is retired and answers 404 |
| A variable is renamed, with `@LoadFrom` naming the old spelling | Accepted; the target starts at the value the old name held |
| A loop loses an accumulator that no `@LoadFrom` names | Refused, naming it |
| A variable's type changes, records included | Refused, naming both types |
| A variable is added whose name another already has | Accepted; the scope of each declaration tells them apart, so the existing one resumes and the added one starts at its init |
| Two anonymous call sites of one stateful function are reordered, or a third is inserted ahead | Refused, naming both declarations and saying to bind each call site to a name |
| The same, with both bodies edited in the one reload | Their state crosses. Neither site is left for `site_moved` to recognise, so the position decides: the one shape the identity does not address |
| A stateful function is renamed, or its call is wrapped in another function | Refused, naming the variable under the old call: a variable's scope includes the calls it is reached through, and a `@LoadFrom` resolves outward from its own scope, so none reaches the old one |
| A variable moves to another loop | Accepted; it seeds with the value it held and decides the positions its new loop's iteration still has |
| A variable moves to or from a transaction | Accepted in both directions; the value carries and the position comes from whatever the variable now iterates. A commit tick hands on no position, and over an unchanged collection both sides read the same kept iteration, so a fold caught partway resumes where it stopped rather than committing an element twice |
| A loop reads another source, such as a port change | Accepted; as above, and the port it left is released |
| Two loops, or two transaction writers, swap which source they read | Accepted; each keeps its value and continues on the source it moved to, taking over that source's iteration |
| A variable moves to a loop over a fixed collection | Accepted; the value seeds and the collection folds on top of it |
| The body of a loop over a fixed collection is edited | Accepted; the fold resumes at the position it had reached, so the new rule governs the elements left |
| The collection itself is edited | Accepted; the edited collection is a different computation, so its iteration is rebuilt and the collection folded whole |

A request a surviving route delivers is therefore answered by exactly one version, and a request
buffered before the swap is answered after it: the buffer belongs to the source rather than to
either graph (`a_request_that_arrived_before_the_swap_is_answered_after_it`). A route the reload
retires is where that runs out: the source behind it is unreachable from the new graph, so
retirement answers those requests itself, per [A route a version stops serving is
retired](#a-route-a-version-stops-serving-is-retired).

A program whose output is its `main` value rather than a sink reloads the same way. `stdin` is
unbounded, so the binary's driver loop keeps running and services the control port between pulls.
The guard names such a program's loops by the address the source gives them: a bare `` `n` `` where
the program declares one, `` `a`.`n` `` where the declaration sits inside a binding, and
`` `a`.`count_by()`.`n` `` where a call reached it (`VarPath`'s `Display`). Its state reads the same
way as a sink program's:

- A pure element-wise transformation splits exactly at the swap. Eight lines with the swap after the
  fourth emit four under the old rule and four under the new, each once: the stream is neither
  replayed through the new version nor dropped at the handover.
- An accumulator carries across. Counting `+1` per line, switched to `+2` after half the stream,
  gives `1.5` times the line count at EOF, each half counted by the rule in force when it arrived.
- Feeding the accumulator out (`out << n`) reports it per line, so the swap is visible mid-stream:
  `1, 2, 4, 6` resumes from `2` rather than restarting.

A bare trailing `n` reports the value at the position it is read, and at the tail of the program
that position is EOF. That is a property of that program, not a limit on what a reload carries.

