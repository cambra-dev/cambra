# Mutability, transactions, and feeds

> **Superseded.** [mutability-model.md](mutability-model.md) replaces this design and is under
> review. This document describes the current implementation, and code comments cite it; it stays
> until those citations move to the new design.

Cambra's surface language (CHL) is Pythonic: programs reassign variables, accumulate
in loops, run transactions, and stream replies out to sinks. The runtime is a pure
dataflow graph over *tilings* — there is no mutable cell anywhere. This document explains
how the two are reconciled: the semantic model that makes mutation, transactions, and
feeds one idea, the surface syntax, and how the compiler realizes them.

## The idea in one line

A mutable variable is a function from a **sequencing domain** (a time axis) to a value.
"Mutation" is the incremental revelation of that function's values as the domain advances;
"reading the variable" is looking up a value at a position. Sequential rebinding, loop
accumulation, and concurrent transactions are then one model over three domains, not three
mechanisms.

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

A `for` body reads a variable it never writes through the enclosing block's segment binder, so
the binding stands once ahead of the loop rather than once per iteration. No iteration changes the
variable, so the two denote the same value, and a type naming the read, such as the rows of a feed
in the loop filtered on it, names a binder bound outside the loop.

A binding of `await_final(x)` is opaque as well, whether A-normalization hoisted it or the source
wrote it. Its value reads `x` as a sampled read does, so a transparent binder would put `x` back
into a type lifted out of its scope. It opens no segment: its value is the one the writes settle to,
not the one the block holds at that point.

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
definiens, as past any `let`. A value a loop computes is read through the loop's history, which no
term outside the loop spells. A type that leaves its scope holds a sum over the domains it could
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
  as in `x.a[k]`. A checked lookup selects the entry too, and nothing selects from its `Option`.
  Applying a stored function selects its result at the key: a function is written only whole,
  and a whole write overlaps every key. A key that is neither a literal nor the name of an
  immutable value selects every entry.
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
variable only inside a transaction), feeds as the append-law sibling of mutation, `await_final`, and
the ordering-and-concurrency contract — are specified in the
[CHL spec, "Mutability, transactions, and feeds"](../../../docs/chl-spec.md#8-mutability-transactions-and-feeds).
This document specifies the **realization**: how lowering, `mut_elim`, `channelize`, planning, and the
runtime engines eliminate all of it into pure dataflow. The spec is the observable contract;
everything below is how that contract is met.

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
- `MutWrite { place, value }` writes a place and yields `Unit`. The root must have type `Mut(𝑉, 𝐷)`
  or be a reference to a cell with content type `𝑉` in the active realm. Inference walks the path in
  `𝑉` and checks the contribution against the selected type. A product field uses the product's
  field type. A terminal map index checks the declared key type; it may insert a missing entry. An
  index into an exact-domain collection requires a key in that domain. The compiler refuses an
  intermediate index in a partial map, dependent codomains, and projected writes through refined or
  dependent containers that it cannot check. Product shape must be known where the write is emitted.

  `mut_elim::prepare_mutable_writes` rebuilds the value from the root and the path. It binds each
  containing value once, projects the unaffected fields, and reconstructs the product. An index
  replacement uses `insert`; an intermediate index reads the existing entry first. The write
  capability names the logical access region: its root and path, as a field or entry named by a
  literal or immutable value, with a wildcard for an unnameable key. The history phases still
  receive whole-value writes. The commit planner projects the footprint onto its roots and obtains a
  snapshot for the reconstruction, so preserving untouched fields does not narrow the engine's
  validation set.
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

`Type::History { function: 𝐷 ⤇ 𝑉, history_kind: HistoryKind::Append }` represents a deferred
place. The rules below implement those for place variables in
[mutability-model.md, "Values, Places, and Variables"](mutability-model.md#values-places-and-variables)
for `Mut` and `Feed`, and a feed is a deferred collection as
[mutability-model.md, "Deferred collections"](mutability-model.md#deferred-collections) describes. `out: Feed(V)` declares it. A function parameter temporarily borrows it through `&out`.
Place types occur only at declarations and borrowed parameter roots. They never nest in values,
return types, other places or stored fields. Ordinary reads produce values at those positions.
One walk, `place::visit_places`, states these positions: lowering refuses a written type by it,
and `check_places` an inferred one.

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
  → inline             (UDFs — incl. writers and defer-mediating lambdas — reach their call sites)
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
projection. A projection read takes its component's value at the read's position. A whole read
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

A transaction can validate and update an entry of a materialized map keyed by `Int`, `String` or
`Bool`. Any other cell, an array included, validates and commits its whole value at each commit,
whatever positions its writers name. `transact_phase::entry_accesses` takes each map's entry keys
from the block capabilities that also select its storage keys. Projected cell writes retain their typed paths until the planner runs.
A literal key becomes a constant in the decision. For a computed write on the block's statement
spine, the planner binds the path's index operand once and uses that binding in the decision's entry
keys. The subsequent expansion to a whole-map write uses the same binding. A computed read reuses
its key binding when the block's selections ([A read requires the parts its uses
select](#a-read-requires-the-parts-its-uses-select)) reach a lookup that the decision evaluates and
the key is in scope at the decision. Inference recorded the same selections on the read's mention,
and planning refuses to name an entry where inference recorded the whole value.

The decision carries the evaluated keys in its `entry_accesses` field. Each retry evaluates
the decision against its own snapshot and carries that attempt's keys into the proposal.
Whole-map accesses and accesses whose keys cannot be captured at the decision use whole-map
validation. A replacement that uses any part of a map snapshot validates the full snapshot
when the planner cannot identify every written entry.

Each writer still evaluates against a full snapshot of the map. When the map changes after
that snapshot, the store compares the observed entries with the current entries. A lookup
of a missing key observes absence, so an insertion at that key requires a retry. For an
entry write, the store validates every possible written entry before it applies that part
of the proposed map to the current map. The decision can carry an unchanged snapshot entry
from a conditional branch. Validating that entry protects any intervening update to it.

The map's changelog records the changed entries at the commit tick. A whole-map write records
a replacement. Snapshot reads fold the entry edits over the seed or the latest replacement.
Completion and reload still use the cell's whole value. See
[One changelog per key](../../interpreter/design-operators.md#one-changelog-per-key).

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

A statement-`if` walks each branch from the environment it meets, then merges every variable a
branch changed into `Case[𝑔ᵢ → 𝑣ᵢ; …; true → 𝑣]` over the branch guards, where `𝑣` is the value
before the `if`. A branch's own bindings stay apart from the block's, because binding them around
the decision would evaluate them on rows that never take the branch. Each value leaving the branch
takes the ones it reads with it (`close_over`): a written value the merge reads, a feed, and a
commit path. A binding the value reads once is substituted for the read.

Where two values leaving one branch read the same binding, each would take its own copy: an inner
loop in a branch would run once per variable it writes, and a value written and fed would be
evaluated twice. The walk then merges the `if` into one value instead
(`WriterWalk::merge_as_tuple`): `__merge = Case[𝑔ᵢ → (𝑣ᵢ₁, …, 𝑣ᵢₙ, 𝑟ᵢ, 𝑡ᵢ₁, …)]`, with the value a
`let`-bound `if` ends in as one more slot. `𝑣ᵢⱼ` is what branch `𝑖` leaves the `𝑗`-th changed
variable holding, and `𝑟ᵢ` is the path within the branch on which it commits. `𝑡ᵢₖ` is the `𝑘`-th
feed's tap: `` `fired(𝑤) `` in the branch that makes the feed, gated by the feed's own condition
within the branch, and `` `idle `` in the others, which hold no value of the fed type. Each arm's
tuple takes the branch's bindings once, and each variable, the commit gate and the bound value read
their slot. A feed reads its value off its tap through ``variant_project(`fired)``, and a feed under
a condition of its own reads that condition from one more slot, `false` in the other arms. A feed
into a feed the block declares stays in that feed's binding, and a feed whose tap type names a
binding of the branch cannot be stated outside it, so both take their own copies.

A variable's merged value, in a `Case` or in a slot of `__merge`, is typed at the variable's value
type, the `𝑉` of its `Mut(𝑉, 𝐷)` binder, refinements included. The write set and the snapshot slots
of the writer's parameter are typed at it too. The join of the arms' own types drops a refinement
that holds of every value the variable takes (`joined_ty`), which the write set states.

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

An inner loop's writer is the exception: it takes a copy of the bindings it reads (`close_over`),
because a binding of the enclosing writer that combines one of the writer around it with the
enclosing loop's own position (`v = t + j`), read in the inner loop, never completes when
op-conversion lifts it through both iterations. A copy
holds each binding once, as a `let` inside the writer where the binding is read more than once, so
it is bounded by the number of bindings. The `let`s of a copy are α-renamed, since two copies in
sibling positions of one writer body reach the same scope, where two bindings of one name shadow.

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
| commit-record bindings + `begin_<site>` oracles + `Txn` histories read via `get_prev_txn` | the commit operator (`CommitOperator`, `TransactDriver`, `TransactWriter`, cyclic `FanOut`, `StoreValueStream`) |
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
- **`StoreValueStream`** — projects one key's commit-value stream, commit time ⇀ `V`, by folding the
  store changelog, on the axis the key's registration fixes: a mutable variable's **carry** stream
  gains a position at every commit tick; a **reply tap inside a transaction** (`out << e` inside a
  `with begin():` block) appears only at the ticks that wrote it, each value paired with the item it
  answers, which `RekeySorted` re-keys it by. The terminal read [`await_final`](#await_final) does
  not come through here: it is `final_read`, compiling to `StoreFinalRead`, which samples the key
  once its own writers have drained.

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

## Future work

- **`while` loops** — a letrec binding over a condition-bounded prefix of `Nat`; the self-ceiling
  domain is a new *domain*, not a new construct.
- **Append-only mutable collections** — an `Appendable` collection as a letrec binding, its
  commit stream being the collection's history. A keyed write overwrites; an append needs the
  domain to grow with the history.
- **First-class `Mut`** (returning or storing references) — needs mutable variable identity in
  types, a sigma/index-types question; until then the second-class discipline is the aliasing
  firewall.
- **History access / auditing** — `get_prev_*` generalized to user-facing reads at explicit
  positions; the transaction handle (`t = begin()`) already names the position.
- **Recursively-defined values** generally — the `LetRec` node and causality check are the general
  mechanism; only loop-planning patterns need to grow.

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

The writer pipeline waits for the pipelines that produce the broadcast value. Dispatcher packages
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

At runtime the store keys the tap by commit tick, as it keys every write. The `TransactWriter`
commits each tap value as the pair of the item's source position, which the `TransactDriver`'s rows
carry, and the value, and op-conversion reads the tap through `RekeySorted`, which re-keys the
pairs by position. A site commits each item once. A stream's positions are delivered in their own
order, so a site over a stream commits its items in that order: an item's reply settles every key up
to the item's own, a denied item's below it included, and the read completes each reply as it
commits. A product, a concatenation or a keyed collection delivers its items in no fixed order, so a
site over one can commit a smaller item after a larger one: the read settles each item's key at that
item's reply, and the key of an item that replied nothing once the site finishes
([design-operators.md](../../interpreter/design-operators.md#the-commit-operator-interpretercommit_operatorrs),
`RekeySorted`).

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
`RekeySorted`).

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
  with a `match` arm's payload bound to its projection of the scrutinee. A store is placed on the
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
writer's source, and op-conversion reads the tap back from the store through the commit operator's
recurrence slot, keyed by item (`RekeySorted`). A writer reads only an earlier writer's tap: its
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

**Four rules, in three places.** Two are order-independent and belong at lowering: the operand must
be a root cell named directly, and the await may not sit inside a `with begin():`
block. The other two need the inlined tree in source order — lowering folds its statement chain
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

## Not yet implemented

These features belong to the model above but are not yet built. Each is rejected at compile time
today rather than silently mishandled.

### Value-selecting `Case` and conditional induction writes (partially implemented)

> **Status: value-selecting `Case`s and conditional induction writes both compile.**
>
> **Implemented**: scalar / compute ternaries (the C-form), data-collection selection (the gate
> fan-out, reconciled to the Σ by its subtyping rule), source-less conditional
> feeds, a **conditional element** in a comprehension (`[a if g(x) else b for x in xs]`, a value
> `Case` in the element's lambda), a comprehension **over a conditional collection**
> (`[f(x) for x in (xs if c else ys)]`, consumed by opening the sum like any other), a conditional
> **between** standalone comprehensions (`([…]) if c else ([…])` — the maps carry `Data` after kind
> inference, so their arms join into a Σ), a **conditional induction write** (`if 𝑝: total += x`
> — one commit-gated writer over the changelog, below), and an **`if`/`else` that writes both arms**
> of one accumulator (`if 𝑝: acc += a else: acc += b`) — the per-accumulator value-`Case` write set
> compiles via the value-preserving `filter_values` union-of-restricts inside the writer lambda (see
> below and `../../interpreter/design-operators.md`). That desugar also resolves the former residual —
> a value-selecting `Case` inside a lambda with no visible iteration source (a UDF body, or a
> comprehension `if`-filter beside the element `Case`). A conditional *feed* on an induction path
> (`if 𝑝: out << e`) is **implemented** — it rides the same decision as a tap whose value is
> `` `fired `` on its own path (below).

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
- **Bound-then-used values in a loop feed** (`x = 𝑒₁ if 𝑝 else 𝑒₂; o << f(x)`) — *deferred*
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

A write key joins the *read* set only where the transaction reads it (`transact_phase::txn_keys`):
a read-modify-write reads it through its type, a read after the transaction's own write reads it
where a path left it alone, and a keyed write `m[k] := 𝑣` reads it too, since its desugared `m :=
insert(m, k, 𝑣)` commits the whole collection, whose other keys come from the snapshot, though its
type writes `m` and reads none of it. A key written conditionally and never read (an absolute `k :=
𝑒` inside a `Case` arm), or written on no path at all (a write a clause declares), stays write-only:
a path that leaves it alone writes nothing to it, so a commit to it by another transaction does not
make this one stale.

**A leading deny is ordinary.** When a site's first transaction denies (matches no writing/feeding
guard), the store's first write falls to a later tick, which no read has to accommodate: a
transaction that reads may take its tick before any write and see the seed, and `await_final`
reduces the whole history whatever order the commits land in
(`tx_if_elif_leading_deny`).

**Not yet implemented**: `with t = begin():` (the handle) is still rejected.

**An off-path partial op cannot fault.** Both induction and transaction value-`Case`s compile through
the lazy `filter_values` union-of-restricts, so a guard-protected `//`/`%` is never evaluated on the
path its guard excludes.

### `with t = begin():` transaction handle

Designed — it binds `t` to the transaction's commit time (see the CHL spec,
[transactions](../../../docs/chl-spec.md#82-transactions-with-begin)) — but rejected at lowering today.
