# The inspector model — the payload the inspector serves

`src/inspector_model/` turns a `CompiledProgram` into one read-only payload describing that program:
its source, its IR at every retained pane, the links between adjacent panes, and its source-level
name resolution. `src/inspector_server` serves the payload; the `web` frontend renders
it.

Nothing in the CCL pipeline reads this module. It is the only consumer of the pane folds'
projections and maps — the leak gate reads the same folds' `leaks` under
`CAMBRA_PROVENANCE_GATE`, see [provenance.md](../ccl/design/provenance.md#the-seam) — and a release
compile reads the lowering projection alone.

## At a glance

| | |
|---|---|
| Input | a `CompiledProgram`: the pane trees, the operator graph, the provenance table, the lowering projection, the parsed surface AST, the source map |
| Output | one `InspectorPayload`: `source` (the program text), `panes` (per pane: a node table, and a tree pane's root), `paneLinks` (node→node relations between adjacent panes), `definitions` (use→binder pairs), `diagnostics` (compile errors, empty on success), `meta` |
| When it runs | once per compiled program, on the inspector's path only |
| Consumer | `src/inspector_server`, which serves the payload, and the `web` frontend, which renders it |
| Feature gate | the wire types derive `Serialize` under the default-off `serde` feature; `ci_clippy_serde` is the CI pass that compiles them |
| `span` | throughout: `{file, start, end}`, the byte range `start..end` of the **CHL source text** of the file `file` indexes in the compilation's `SourceMap`, never an offset into a rendered pane. The payload carries one file, the root, as `source`, so every span in it names the root. A diagnostic located in another file of the compilation names that file in its message and has no span, and a program of several modules gets the degraded payload, whose one diagnostic says the inspector shows one file. The std root's files do not count as modules of the program: a node's span in a std module's file does not ship (`wire_spans`), and neither does a definition whose use or binder stands outside the root. Nothing in the payload addresses a pane's text |

The one-file restriction includes embedded std modules, so HTTP module programs currently receive
this degraded payload. The gallery test compiles these programs through planning before accepting
that diagnostic, keeping the inspector restriction separate from compiler failures.

## The usage model

### One payload per program; every lookup is the consumer's

`cambra --inspect-only` compiles a program once at startup and serves the rendered payload from memory.
Its frontend fetches that payload once and answers every interaction from it — clicking a node,
hovering a span, following a link from one pane to the next. None of that reaches the compiler or a
running program; reading a running program is the separate path below.

- **Every static fact ships in the payload.** A fact about the program as written or as compiled is
  a field, not a request.
- **The consumer answers positional questions; this module ships the table they are answered
  over.** "Which node is at this position" is a scan of the shipped nodes. Answering it here as
  well would be a second implementation of one semantics, and the consumer's is the copy that runs.

So this module offers no positional query. It enumerates its tables onto the wire and answers
nothing about a position.

The consumer's own lookup reads one shipped table two ways: a node's `spans` for containment, and
its `children` for structure. Depth, which breaks a tie between byte-identical spans, comes from the
edges it already walks, which is why a node carries no depth.

### The live model is a separate path

A value is data-dependent and changes as the run proceeds, so it cannot ride a payload built at
compile time.
The live path is `frame.rs` over `/api/live`, and it names its nodes with the ids operator
conversion records — see
[provenance.md](../ccl/design/provenance.md#operator-conversion).

A probe frame carries two records, which answer different questions.

**What flowed through a node** is its probes' last flow. While probing is on, each producer's probe
takes a reading of every result `TileProducer::get` returns, and holds two of them: its newest
reading and its last flow, the newest reading that carried rows. Both are held until the producer
is dropped or probing switches off. A frame takes a probe's rows from its last flow, because a
producer under a settling scheduler answers empty hundreds of times per row. It takes completeness
and the obsolete guard from the newest reading, because a producer's terminal answer is usually
empty and its consumer releases after the `get` that carried the rows.

**What a source still holds** is its window: the keys no reader has released. A consumer releases a
row from inside the pull that reads it, so a stream every consumer keeps up with has a full last
flow and an empty window.

It does not reuse the static lookups. A live read is `node → readings` and a static lookup is
`span → node`, so a static handler kept in anticipation of the live path gains it nothing.

### Probing follows the live route

Without `--probe`, probing is on while at least one client holds `/api/live` open, and off
otherwise. The switch is all or nothing: every producer holds a clone of one `ProbeSlot`, taken from the `SubscribeContext` it
was subscribed under, and the slot is filled or emptied to match `LiveChannel::is_watched`. While the
slot is empty a `get` costs one atomic load and no source window is sampled, so an unwatched
`--inspect` run costs what a run without `--inspect` does.

Switching off drops the table and every reading in it, and switching on starts an empty one. A
client therefore sees what flowed while some client was connected. Switching off also clears the
channel's newest frame, which renders the dropped table, so a client that connects later receives
nothing until the fresh table's first flow. A client that connects after the run has finished
receives the `final` frame. It carries readings when a client stayed connected through the end,
and only the source windows otherwise: nothing pulls after the run.

Under `--probe`, probing is on from the program's start to the end of the run, whatever the route's
clients do. The slot is filled before `LiveProgram::start` subscribes the program, so the table
holds a reading of every `get` from the first, and nothing switches it off. A client that connects
after the run has finished receives a `final` frame carrying the run's readings. Frames are still
rendered only while a client is connected, so an unwatched run under `--probe` pays for its readings
and source-window samples and for no frame. The table's size does not grow with the run's length:
it holds at most two readings per probe, of at most `ROWS_PER_READING` rows each.

In pull mode the driver switches probing and publishes between pulls. In a dispatched run a
publisher thread samples the probe table independently of execution. The execution thread samples
source windows after polling and before consuming arrivals. Rendering a copied probe table does not
hold the table lock, so producer reads wait only for the copy, not for frame rendering.

Publication and control service share one boundary. A reload cannot retire producers or advance the
served version while an earlier probe snapshot can still publish. After a reload, source windows are
resampled against the new source anchors before publication resumes. A frame can combine readings
from different execution passes within one version, but cannot relabel an earlier snapshot as the
new version.

### A reload of main is followed

Under `--inspect --control`, `/api/snapshot`, the source anchors and every probe frame describe the
version `main` runs. The payload's `meta.version` and each frame's `version` carry that version's
number from the branch table (`LiveProgram::program`), which starts at `1`. A payload no run
produced has `meta.version` `0`: `--inspect-only`, `--dump-snapshot` and a degraded payload, so
every payload the frontend's tests read.

The driver compares `main`'s version with the one it follows after each control-port poll. On a
change it renders the new version's payload into the served snapshot (`ServedSnapshot::replace`),
re-derives each source's anchors (`source_nodes`), and stamps later frames with the new version
(`LiveChannel::follow`), in that order. A frame stamped before the payload is installed would send a
client to refetch the previous one. While probing is on, the next frame is published whether or not
any flow arrived: in the same pass in pull mode, and at the publisher's next tick in a dispatched
run. Until then the newest frame carries the previous version's stamp and source anchors, and a
client that connects is handed it. A request in flight finishes on the payload it started with, and
the replacement does not wait for it, so a client that stops reading cannot stall the driver.

A reload keeps some operators and rebuilds the rest. A kept operator keeps its `NodeId`. A rebuilt
operator mints a fresh one, and the producers it replaced detach their probes at teardown, so no
frame after the reload names them.

A client holding a payload of a lower version than a frame's refetches `/api/snapshot` and redraws
every pane (`followReloads`, `web/src/main.ts`). Its cached readings and source windows are dropped
on the version change rather than merged. `NodeId`s come from a process-global counter, so no id
names two operators across versions. A frame names only live producers and `applyFrame` merges it
into the cache, so without the drop an entry for an operator the reload tore down would stay forever
and the cache would outgrow the operator count. A tag is kept only if the new payload has an anchor node with the tag's
span, the same source text under it and the same label (`resolveTag`). Any other tag is dropped: an
edit above a construct shifts its bytes and an edit inside it changes its text.

The source pane reloads `main` itself on such a run: `POST /api/reload` hands its text to the
driver as the control port's `/reload` of `main` (`src/inspector_server/reload.rs`), and the page
follows the result like any other reload. Its text is not the payload's while the reader edits
it, so the pane's span lookups are off until the two agree again
([web/README.md](../../web/README.md#editing-the-program)).

Only `main` is followed. Every branch's producers hold the same `ProbeSlot`, because every branch
subscribes under the one `SubscribeContext`
([program-evolution.md](../ccl/design/program-evolution.md#the-branch-table)). An operator another
branch built and `main` does not hold mints a `NodeId` the payload does not contain, so its entries
arrive in every probe frame and match no pane node. Reloading another branch changes nothing the
inspector serves. Deleting `main` leaves the payload describing the last version `main` ran.

## The data model

### A pane on the wire

`PANES` (`src/ccl/panes.rs`) is the topology and the payload is derived from it: one `panes[]`
entry per pane in pipeline order, one `paneLinks[]` entry per adjacent pair. A pane's `id` is the
pane's declared name, its `label` is that name rendered as `IR (POST-INFERENCE)`, and its `kind` is
`"holes"` before inference has run and `"typed"` at or after it, read off the phases the pane
declares rather than off its position. Adding a pane is an entry in `PANES` and no edit here.

`the_payload_ships_one_pane_entry_per_declared_pane_and_one_link_per_pair` (`wire.rs`) pins the
ids,
the order, the arity and the kind split.

### A pane resolves against itself

A pane carries its own node table, resolved against its own attributions rather than a sibling
pane's. A node id means the same thing in every pane that holds it; what each pane says about that
node is that pane's own answer.

### A node on the wire

A tree pane ships `nodes`, every node of that pane exactly once, and `root`, the root of the
expression the pane is. The producer hands `root` over rather than deriving it. The operator pane
has no root and ships none; where a walk of it begins is derived from its edges, which the
producer does not ship either.

A node reached from several places — a shared refinement predicate, most often — is one entry that
several children name. The order is first-visit pre-order, so the payload is byte-reproducible.

Each node carries:

| field | what it holds |
|---|---|
| `label` | the node's kind, rendered — `BinOp(Arithmetic(Mul))`, `Lit(Int(1))`, `Let(x)` |
| `nodeId` | its `NodeId` as a number, the handle every link names |
| `spans` | every source span it traces to, narrowest first, empty when it traces to none |
| `rewritten` | `null` for a lowering root, else `{ via, nature, label }` |
| `type` | its type, rendered ([Types on the wire](#types-on-the-wire)) |
| `children` | `{ id, kind }` — the child's id in this same table, and what it is to the node: `value`, `predicate`, or an occurrence's kind ([An occurrence on the wire](#an-occurrence-on-the-wire)) |

A node carries every span its attribution records, so a node several source positions fan into is
reachable from each of them. `fold` unions blame spans, which is what makes that plural. There is no
second span → node table: it held one row per node per span, which is what `spans` says, and the
node-table walk that would build it already reads the same attributions.
`a_nodes_spans_are_its_attributions_narrowest_first` and `no_node_repeats_a_span` (`wire.rs`) pin
the order and the uniqueness over the corpus, and `wire_spans_orders_narrowest_first_and_dedups`
pins the function both shapes get them from.

`rewritten` is `null` for a `Nature::Source` tag, which null-compresses at the one emission site via
`Nature::is_source`. `Source` is positional rather than a judgment about faithfulness: a node is
`Source` exactly when it is the root of a lowered source expression, so an interior image of source
text carries `Machinery` with the label `"lower.image"` instead — see
[provenance.md](../ccl/design/provenance.md#the-seam).

A node the pane's projection does not cover ships the same empty `spans` and `null` `rewritten` as
a lowering root, so the wire cannot tell an unexplained node from one.
`every_node_of_every_pane_carries_an_attribution` (`wire.rs`) is what keeps the first case from
arising, over the same corpus the other payload tests use.

The wire carries no flat `Source`/`Derived`/`Synthetic` string; a consumer formats the triple
itself.

**A refinement predicate is a child node.** A predicate is an expression tree in its own right
([Predicates are nodes](#predicates-are-nodes)), and it reaches the consumer as a child of the node
whose type carries it, with `kind` `predicate`, which is what a consumer branches on.

A child edge carries no label. Children ship in order — the value children, then the occurrences,
then the predicates in `walk_type_slots` order — so a value child's position in `children` is its
positional index, and the predicates are the tail marked `predicate`.

One node names one predicate once. The slots overlap: `walk_type_slots` yields a `Lambda`'s own type
and its binder's type, and for a lambda those are the same `Type`, so a slot-order walk reaches that
type's predicates once per slot. Since a shared predicate is one entry in the table, a second child
naming it asserts nothing the first does, and `no_node_repeats_a_predicate_edge` (`wire.rs`) pins
the absence. A predicate several nodes reach still carries a child edge from each of them.

### An operator node on the wire

The operator pane ships the dataflow graph, so its node is a different shape: no `root`, `inputs`
rather than `children`, and no type. It carries `label`, `nodeId`, `spans` and `rewritten` on the
same terms as a tree node, plus:

| field | what it holds |
|---|---|
| `role` | `operator` or `sink` |
| `tiling` | the operator's output tiling, rendered; `null` for a sink |
| `inputs` | the nodes it subscribes, each `{ subscribed, role, kind, deferred }` |

An input edge is a subscription, stored on the consumer: `subscribed` names the node the consumer
reads, so the recorded relation runs against dataflow.

A walk of the pane starts at the nodes no `value` edge subscribes — a sink per compiled output, a
fan input per share point, and a source per registered data source. That set is derived from
`inputs` rather than shipped: a node's owner is the one `value` edge naming it, so the table already
answers it and a shipped copy could only disagree. Every node is reachable from there following
`value` edges alone, which is the relation a consumer walks, so the forest a renderer draws covers
the pane with no special case. Both validators pin that closure, which fails on a node reachable
only along a `share` edge and on a cycle among the `value` edges.

`spans` means what it means on a tree node, down to the ordering: narrowest first, each span once.
Both shapes take them from `wire_spans` (`wire.rs`) for that reason. Stating the invariant twice
and implementing it twice is what let the two disagree — the operator table shipped the fold's
union order, so `spans[0]` was the widest span rather than the narrowest, and a consumer taking the
first span to render one position rendered the wrong one.

A node whose id the pane's projection does not cover ships empty `spans` and `null` `rewritten`,
exactly as a tree node does.

### Pane links are dense

A `ProvenanceMap` is the compiler's node→node relation between two adjacent panes: what each node of
the upstream pane became, and what each node of the downstream pane came from. It ships verbatim,
self-edges included, so a node preserved across the phase appears as its own `[id, id]` edge and the
consumer may follow edges with no identity special case.

An edge is `[upstream, downstream]` and carries no label. `EdgeLabels` distinguishes `descends` (the
downstream node was made from the upstream one) from `relates` (it is about the upstream node but
was not made from it), and that distinction is load-bearing in `ccl`, where `has_ancestry` drives
leak accounting — see [provenance.md](../ccl/design/provenance.md#the-edge-labels).

**Provisional.** Today's consumer resolves links bidirectionally and transitively, so it treats the
two labels alike and the wire omits them. A consumer that separates descent from mention wants the
label; carrying it is an additive field.

Every endpoint of every edge is a node of the tree it points into: an edge a consumer follows always
lands somewhere. `every_pane_link_endpoint_is_a_node_of_the_tree_it_points_into` (`wire.rs`)
asserts it at the producer, and the consumer's wire validator re-checks it on the shipped payload —
that branch of the validator has no test of its own.

### Predicates are nodes

A refinement predicate is a term hanging off a type — `x > 2` in `[x * 2 for x in xs if x > 2]` — so
it is an expression tree with `NodeId`s of its own. The compiler tracks those ids like any other:
they carry attributions and they appear as endpoints of the pane links (see
[provenance.md](../ccl/design/provenance.md#walking-the-ids)). A tree that stopped at the main
expression tree would therefore ship links pointing at nodes it had left out, which is why every
walk here descends into predicates.

**A predicate ships once.** One predicate term is shared — the same term is reachable from a node's
own type, from a binder's type, and from the types of other nodes — so it is one entry in the node
table that several child edges name. A table can express that and a nested tree cannot: a tree
carries a shared subtree once per position that reaches it.

One descent reaches them. `Type::walk_held_terms` visits every term riding a type or its nested
type children, a refinement's predicate or a witness projection's sum, and the three callers that
need it project differently from each one: this module's predicate child edges, `collect_tree_ids`'
id domain, and `predicate_id_collisions`' per-term `Rc` keys. Written out per caller it was the same
match-and-recurse three times, and a predicate this module enumerated but `collect_tree_ids` did not
would be a node the pane fold never explains.

**Provisional.** A predicate ships as a marked child and nothing more: the wire does not say which
type slot it rode, or where inside that type it sat, so two occurrences of one predicate in one type
are indistinguishable on the wire. That is enough to display a predicate and not enough to do
anything else with it. Work in this area replaces the shape rather than extending it.

**Shipping one is not drawing one.** The inspector's tree panes render no row for a predicate — a
node's rendered `type` carries it, and the interiors outnumber the program they annotate — so `kind`
`predicate` is the filter the traversals meaning "the program" apply. The wire ships them
regardless, because the pane links name their ids.

### An occurrence on the wire

An occurrence is the id the compiler gives a name the IR holds in a field rather than as a node, and
to the type expression a binder's annotation writes
([provenance.md](../ccl/design/provenance.md#name-occurrences)). It is one of six kinds:

- a **binding occurrence**, the name a binder introduces: `p` in `def f(p)`;
- an **applied occurrence** held as a field, a use of a binder bound elsewhere: `out` in `out << v`,
  which a `Feed` or `Define` holds, and the root of the place a `MutWrite` writes or a `Borrow`
  lends;
- a **label occurrence**, a record literal's label or a variant constructor's tag: `x` in
  `(x=1, y=2)`;
- a **head occurrence**, the tag or constructor a `match` arm matches: `rect` in
  `case Shape::rect(w, h)`;
- a **projection occurrence**, the field key of a place path: `a` in `&s.a` and in `s.a := 1`;
- an **annotation occurrence**, the type a binder's annotation writes: `String` in
  `x: String = 5`.

A use held as a node, the `g` in `p + g`, is a `Var` and ships as one already, and so does the `.x`
of a field access. Every pane ships each of its occurrences as an entry of the node table, because
the pane links name their ids. An occurrence entry is a child of the node that holds it: the
binding node for a binding or annotation occurrence, the `Feed`, `Define`, `MutWrite` or `Borrow`
for an applied or projection occurrence, the `Record` or `VariantCtor` for a label occurrence, and
the `Case` for a head occurrence.

A child carries a `kind`:

| `kind` | the child is |
|---|---|
| `value` | a value child |
| `binder`, `use`, `label`, `head` or `annotation` | an occurrence the parent holds, of that kind: binding, applied, label, head or annotation; a projection occurrence ships as `label` |
| `predicate` | a refinement predicate riding one of the parent's type slots |

Children ship value children first, then occurrences in `walk_occurrences` order, then predicates
in `walk_type_slots` order. A value child's position in `children` is its positional index, which
is the edge label a consumer derives for it.

An occurrence entry carries the fields every tree node carries:

| field | binding occurrence (`p` in `def f(p)`) | applied occurrence (`out` in `out << v`) |
|---|---|---|
| `label` | `Binder(p)` | `Use(out)` |
| `nodeId` | the occurrence's id | the occurrence's id |
| `spans` | the span of the name, `p` | the span of the name, `out` |
| `rewritten` | `{ Machinery, "lower.image" }` in `pre-inference` for a name the source writes, the tag of the node holding it for one lowering makes, the copy's tag in a later pane | likewise |
| `type` | the binder's `ty`, rendered | the `ty` of the binder it names, found by `Uid` in the same tree, or `_` for a name no binder in the tree binds |
| `children` | empty | empty |
| edge label in a tree pane | `binder` | `use` |

The other four kinds differ in `label` and `type`; every other field is as above:

| kind | `label` | `type` | edge label |
|---|---|---|---|
| label occurrence (`x` in `(x=1, y=2)`) | `Label(x)` | the type of the entry's value, or of the tag's payload | `label` |
| projection occurrence (`a` in `&s.a`) | `Projection(a)` | `_` | `label` |
| head occurrence (`rect` in `case Shape::rect(w, h)`) | `Head(rect)` | the type of the arm's payload binding | `head` |
| annotation occurrence (`String` in `x: String = 5`) | `Annotation` | the annotation's `Type`, rendered | `annotation` |

An annotation occurrence appears only in the `pre-inference` pane, because inference clears the
annotation that holds it.

The type is what makes an occurrence worth drawing. A tree pane draws an occurrence as a row under
the node that holds it, so a click on a name in the source selects that row, and the row shows the
binder's type in that pane. The row's edge label is the child's `kind` (`childEdge` in
`web/src/treeView.ts`), so a change to an entry's `label` leaves the edge label as it is.
The positional queries (`tightestNodeAt`, `typesAt`) include occurrences; a predicate stays excluded
from them because the tree draws no row for one. `tightestNodeAt` takes a node over an occurrence of
equal extent. An occurrence the source writes is recorded at the name, narrower than the node
holding it, so it wins on extent; one the source does not write, such as `__result_0`, is
recorded at its holder's span and does not take a click on `def` from the lambda that holds it.

Both wire validators check that `kind` is `value`, `predicate`, or one of the five occurrence
wire kinds, that an occurrence entry has no children, and that one child edge names each occurrence.
`kind` replaced a boolean `predicate`, and the five occurrence kinds replaced a single `occurrence`,
without a [schema version](#the-schema-version) bump, which the rule leaves at 1 while no durable
consumer exists.

### Types on the wire

A node's `type` is rendered by `Display for Type`, and `Type`'s `Serialize` impl delegates to that
same `Display`, so every type on the wire is one rendered string. Every node has a type, so the
field is never absent.

**Provisional.** The string is what today's consumer displays. Structure a consumer could branch on
— the top constructor, a type's children, a refinement's predicate as an id — is a later addition,
not a settled omission.

### Definitions resolve over the IR

`definitions` is one `{useSpan, defSpan, name}` row per resolved use, and it is read off the
**pre-inference** pane rather than the parsed surface AST.

Uid equality is lexical resolution. Every binder carries a globally-fresh `Uid` after
uniquification, copies preserve it, and a bound occurrence names its binder, so a use's binder is
the binder sharing its uid, capture-free by construction (`src/ccl/names.rs`). A use resolves to its
binder's binding occurrence, so `defSpan` is the span of the name as written: a use of `g` resolves
to the `g` in `g = 10`, and a call to `f` to the `f` in `def f`
([An occurrence on the wire](#an-occurrence-on-the-wire)). A binder the source does not write, one
whose name has no source spelling, contributes no site.

The pane is named, not positional: monomorphization splits a generalized definition into one
specialization per resolved type, so a later pane holds one copy of a `def` body per specialization
and would report each use once per copy. Pre-inference is the pane where a source name occurs as
often as it does in the program.

| A use | `useSpan` | `defSpan` |
|---|---|---|
| a `Var` lowering images from the source: `g` in `p + g` | the `Var`'s span, narrowed to its last segment when its name is qualified: `rect` in `Shape::rect(1, 2)` | the binder's binding occurrence |
| a name a `Feed`, `Define` or `MutWrite` holds: `out` in `out << v` | its applied occurrence | the binder's binding occurrence, `out` in `out: Feed(Int)` |
| a substituted parameter or constructor field: `w` in `case Shape::rect(w, h): w` | the substituted projection's `Apply` | the projection's `Proj` child, the declared name |
| a constructor head the source writes: `rect` in `case Shape::rect(w, h)` | its head occurrence | the constructor's declaration, `NominalCtor.span` |
| a name lowering resolves in a type or a module path: `Shape` in `s: Shape` | the row's use span | the row's target ([lowering.md](../ccl/design/lowering.md#names-lowering-resolves)) |

A constructor pattern's fields bind nothing: `bind_parameters` substitutes a projection of the
arm's payload, `payload ▷ .i`, for every use. They resolve
through the projection's two spans, the use on the `Apply` and the declaration on its `Proj` child
([ir.md](../ccl/design/ir.md#source-locations-on-substituted-parameter-projections)). The projection is
identified by its `lower.param_proj` tag, so an author-written `t.0` is not mistaken for one. The
name is read back from the source at the declaration.

A `Var` or a head lowering builds for itself is tagged at a span it does not image, such as the
whole statement of a constructor assignment `Circle::circle(r) = c`, whose payload it reads, so it
contributes no row: its use span would contain the rows of the names the statement writes. A label
occurrence and a tag head contribute no row, because a structural label has no declaration
([provenance.md](../ccl/design/provenance.md#labels-pattern-heads-and-annotations)). A field access
`p.x` contributes none for the same reason.

Rows from lowering's `ResolvedNames` table follow the rows the tree gives. A row whose target is in
another file carries that file in its `defSpan`, and a module qualifier's target is the empty span
at the start of the module's file. The table describes the program the `pre-inference` pane holds,
so the two sources of rows agree on which program they answer for. A qualified `Var` takes the span
of its last segment because its qualifier has a row of its own from the table, so no row contains
another and a consumer's first containing row is the narrowest.

This layer implements no scoping of its own. CHL's binding structure is stated in `ccl/scope.rs`
and minted by `uniquify`, and resolution here reads the result rather than recomputing it, so a
binding form added to the language cannot be answered wrong here without failing there first. The
names in types follow the same rule: lowering resolves them and records the result, and this layer
reads the record.

### Diagnostics and the degraded payload

`diagnostics` is empty on a successful payload: it describes a program that compiled, and there are
no warnings. A failed compile ships `InspectorPayload::degraded` instead — same type, so the two
shapes cannot drift — carrying the source text, the diagnostics, `meta.payloadKind: "failed"`, and
empty `panes`, `paneLinks` and `definitions`.

A failed compile ships no panes even where the pipeline reached some. A program that fails inference
has its pre-inference pane already built, and one that fails a later phase has that pane and every
pane before the failure; all of them are dropped. Shipping them needs `compile_program` to hand back
its partial panes rather than one error, so the change is mostly outside this module; it is carried
as `TODO(degraded-panes)` on `InspectorPayload::degraded`.

A `Diagnostic` is a `CompileError`'s severity, message and span, read off `CompileError::message`
and `span`. It names no compiler phase: a program's author acts on the message and the span, and
the one error whose phase matters to a reader, an internal compiler error, names it in its message.
One span, not a list of labelled ranges: a
diagnostic is built from one error, which carries at most one range, so a label list could only
repeat the message against the span already there. Pointing at several ranges with distinct texts
is a different type, and needs a producer holding those texts. The message is the text the
terminal's ariadne report labels the span with, so the two renderers say the same thing.

Every `CompileError` but `Internal` carries a span. `Parse` and `Lower` are raised holding one; every
later variant is raised at a node and resolved to a span at the `compile_program` boundary. An
`Internal` error is a compiler limitation in a phase whose tree lowering never saw, and its
diagnostic has `span: null`.

`meta` carries `payloadKind` — `"program"` for a compiled program, `"failed"` for a degraded
payload — and `schema`. Neither kind is a pane id, so one word never names both a pipeline position
and a document kind; `a_payload_kind_is_never_a_pane_id` (`wire.rs`) pins that. The schema's
`outline` field and a live-value `tick` are both omitted rather than stubbed, until something reads
them.

### The schema version

`SCHEMA_VERSION` is the payload's wire version, carried as `meta.schema`, and is **1**. A breaking
change — a field removed, renamed or retyped, or a value shape an old consumer would misread — bumps
it; purely additive optional fields do not.

No bump is due yet. Nothing durable consumes this payload — the frontend is rebuilt from this repo —
so the version stays at 1 through any change until a consumer exists that an old version could
reach. The rule above is what a bump means once one does.

The wire is checked on both sides, over the same fresh dumps of every gallery program. Each side's
validator pins the schema number and the pane list as literal lists: `wire_check.rs` in the
backend's tests, and `wireValidate.ts` in the frontend's.

## Cost

Building the payload is the module's only cost, and it is off the release path. It is O(tree) per
pane: one walk building the node table, each node's spans read off the attribution that walk already
fetches. Name resolution is one walk of the surface AST.

Size is the cost that binds rather than time. The node table bounds it: a pane ships one entry per
node, so the payload grows with the program and not with how many type slots reach a shared term.

## API shape

| item | what it is for |
|---|---|
| `InspectedProgram::new` | bundle every pane of a `CompiledProgram` with the name index — the whole read model over one compiled program |
| `InspectedProgram::build_payload` | assemble the `InspectorPayload` — the whole read model |
| `diagnostics_from_compile_errors` / `InspectorPayload::degraded` | the compile-failure path |
| the wire types | `InspectorPayload`, `PaneEntry`, `IrNode`, `IrChild`, `RewriteInfo`, `PaneLinkEntry`, `DefinitionEntry`, `Diagnostic`, `Meta`, `SourceInfo`, `SCHEMA_VERSION` |

`new` and `build_payload` are the entry surface. `definitions` and `dense_edges` are internal:
the payload is what ships, and a consumer names the wire types through `InspectorPayload`'s fields.
`InspectedProgram::from_parts` builds a one-pane model for tests and is `#[cfg(test)]`, because the
shape it produces — one pane, no pane links — is one to assert against rather than one to serve.

**Module layout.** One concept per module, each owning its type, its inherent impl and its unit
tests, and no module depending on one below it:

| module | owns |
|---|---|
| `walk` | the IR traversal, named for `walk_children`/`walk_type_slots`: predicate children, node labels |
| `definitions` | use→binder resolution over the IR |
| `program` | `InspectedProgram` and its per-pane projections |
| `wire` | the payload types, the schema version, the payload assembly, and the pane-link projection |

The words the layout settles: an **index** is a built structure, a **lookup** is a read of one, and
the **payload** is what ships.

Unit tests live in the module they exercise. `wire.rs`'s run over a three-program `corpus()`
chosen for the shapes that reach the payload's moving parts: a comprehension for refinement
predicates, a monomorphized definition for one source span over several nodes, and a mutable loop
for a recurrence.

## Design considerations

### The wire belongs to this module

The payload's node type is this module's own. Two invariants hold the boundary: `pretty_tree`
carries no serde and no `ccl` type, so a wire change is never a diff in a renderer; and exactly one
encoder writes a `RewriteTag` to the wire, so the null-compression rule has one copy.

### Span containment is a scan

Containment is the integer test `start <= pos < end`, and a position is resolved by scanning the
shipped nodes. One program's tree is small enough that an interval tree would cost more complexity
than it saves, and the scan is the consumer's, so a structure over the spans is a change behind the
consumer's own API rather than a wire change. `intervalsets` is not used: it is built for numeric
value domains and carries a `contains` bug on half-bounded intervals (see
`src/interpreter/tiling/predicate.rs`).

### What the model cannot say

- **A pane pair cannot report that an untouched node was untouched** where the phase re-mints its
  pass-through nodes. `lambda_elim` is that phase today, so each pass-through node reads to a
  consumer as a rewrite of its predecessor — see
  [provenance.md](../ccl/design/provenance.md#the-edge-labels).
- **The operator pane resolves against ids, not positions.** `post-conversion` is a real pane now
  that conversion records what it builds, but an operator is not an expression: it has no type, and
  the positional queries (`tightestNodeAt` and its kin) are defined over the tree panes only. A
  consumer reaches an operator through the pane links, never by asking where the cursor is.
