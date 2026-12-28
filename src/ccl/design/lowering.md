# Lowering — CHL to CCL

`ccl/lower/` converts CHL syntax into the typed expression tree described in [ir.md](ir.md).
Lowering selects CCL node shapes and records written annotations; it does not solve types. New
expression and binding types generally start as `Type::Hole`, while annotations and constructs with
known types supply more specific information. Inference resolves the remaining holes. The
subsequent `uniquify` pass assigns distinct identities to binders; see
[Structured names and α-uniquification](ir.md#structured-names-and-α-uniquification-barendregt-convention).

## Lambda expressions and function definitions

A lambda or a `def` lowers to one `Lambda` over its parameter list, each parameter a named binder:
`\x, y -> x + y` is `λ (x, y) → x + y` (`lower_params` in `lower/functions.rs`). The argument is the
product of the parameters' types (`Type::params_domain`): one parameter binds the whole argument,
several bind the components of a tuple, and none binds the unit. A single-argument call applies
its argument directly, `f(a)` → `a ▷ f`. Any other call, `f()` included, applies its argument list,
`f(a, b)` → `args(a, b) ▷ f`, described below. A pair `p` is one argument, so `f(p)` passes a
function of two parameters one argument, which inference refuses
([chl-spec.md, "Parameter lists"](../../../docs/chl-spec.md#parameter-lists)). Ordinary call
targets must be names.

A parameter's annotation stays on its binding, and a later parameter's annotation may read an
earlier parameter, which `uniquify` resolves with the parameters before it bound. A `def` output
annotation inserts an annotated binding for `__output` inside the lambda body, so its refinement
predicate can refer to the parameters. `opaque_output` renames the binder to the synthetic result
binder it mints itself, so later passes read a lambda's result through one binder
(`opaque_output::output_body`).

A parameter the body writes, feeds or passes on with `&` borrows a place, which a `Mut(…)` or
`Feed(…)` annotation states and the body's uses otherwise infer (`lower_params`). A mutable write
and a feed keep the parameter
name as their target, and inlining substitutes the place the caller lent for it from the call's
argument list. A call lowers each argument as a value, except one written `&x`, which lowers to a
`Borrow` of the place and bypasses the gate on reads outside a transaction that a value read takes
(`lower_call_arg`).

Parameters with ordinary annotations retain those annotations on their binders. A `def` output
annotation inserts an annotated binding for `__output` inside the lambda body. Its refinement
predicate can therefore refer to function parameters. Once inference has checked the annotation,
it renames the binding to a compiler output name
(`opaque_output::canonicalize_written_result`), so `opaque_output::output_body` peels a written
result as it peels the result binding `opaque_output` mints.

A call passing other than one argument lowers them as its argument list
(`TypedExprNode::Arguments`), `f()` included, so that inference can tell it from a tuple passed as
one argument (`docs/chl-spec.md`, "Parameter lists"). Inference types a lambda of other than one
parameter as a function of their parameter list, its codomain reading each parameter by its name
(`Type::fun_of_params`), and inlining substitutes the arguments of each call for them, so a lambda
left past inlining binds one parameter, the form `lambda_elim` eliminates.
The borrow checks after inference ([mutability.md](mutability.md#feed-is-a-ccl-type)) reject
overlapping mutable borrows and callbacks that outlive their places. Deferred borrows are shared.

Explicitly nested lambdas can still produce the internal `curry` combinator and are not generally
compilable through operator conversion. CHL has no built-in surface `curry` function.
The parser rejects variadic, keyword-only, and default parameters.

## Builtin calls

`lower_call` resolves a call's name through `SurfaceBuiltin::from_name`, the table in
[design-chl-parser.md, "Surface builtins"](../../../chl-parser/design-chl-parser.md#surface-builtins),
before it consults scope. A `Function`-kind builtin lowers in its own arm, and a call of the wrong
arity is refused. A call of the `Qualifier`-kind `summon` is refused: the parser reads
`summon(T)::f` itself. Any other name, including a builtin of another kind, lowers as a call to a
host-registered source when one has that call name and as an ordinary application otherwise. An
ordinary application with no arguments applies the callee to the unit, `f()` → `unit ▷ f`, and a
function of no parameters binds nothing of the unit (`lower_params`). A `@Builtin` function of a std module's
top level takes the body the compiler supplies for its path (`builtin_body`): a `Reading` node for a
scalar reading ([ir.md, "Readings"](ir.md#readings)), a `Source` node for stdin acquisition, or
a primitive applied to the parameters, typed by the declaration
([ir.md, "Primitives"](ir.md#primitives)). The `with`
block recognizes `begin`, and `sink_declaration` recognizes `test_sink`, both through the same
table. The `@Builtin` type and value declarations of `std::http::serve` and the builtin key
type of `std::io::stdin` receive the types and values supplied for their paths.

## Generator functions and feed-only loops

Every loop's source `𝑐`, a `for` statement's and a comprehension's `for` clause's alike, lowers to
`𝑐 ▷ Iterable::elements` (`lower_loop_source`): the loop walks the collection the source's
`Iterable` instance returns. Over a structural collection the call is the identity, and coalescing
removes it
([type-inference.md, "A collection is answered off the table"](type-inference.md#a-collection-is-answered-off-the-table)).

A `for` loop that feeds or yields and carries nothing from one iteration to the next lowers to a
composition of its source's read and an iteration lambda: `source ▷ unbox ≫ (λ x → body)`. A loop
carries state when it writes a mutable variable declared outside it, holds a `with begin():` block,
or holds a bare call, which may write through a borrow (`carries_state`); such a loop is a
structured `For` node ([Mutation-accumulation loops](#mutation-accumulation-loops)). The
body is a chain of the loop body's statements ending in `unit`, built by the same
`lower_loop_body_chain` that builds a mutation loop's body, so an `if`, a `match` or a nested `for`
may come before a feed. A loop nested in a feed-only loop is feed-only as well. A loop is a
generator, so it reads its source as a comprehension does, through `unbox` ([Projecting a sum's
witness](collections.md#projecting-a-sums-witness)). The composition carries a data-function
annotation. The comprehension phase indexes it by its position before inference,
`λ 𝑟 → (𝑟 ▷ (source ▷ unbox)) ▷ (λ x → body)`, the form a comprehension's generator takes, so an
element whose type reads its position, a group of a group-by, is typed under the loop's binder. A
loop that feeds an existing feed place needs no result binding. A loop with `yield` creates a result
feed place and replaces each `yield 𝑒` with a feed to that place:

```text
def f(xs):
    for x in xs:
        yield x * 2
```

lowers to the shape:

```text
let f = λ xs →
    let __result_0 = defer
    in xs ▷ Iterable::elements ▷ unbox ≫ (λ x → feed(__result_0, x * 2); unit); __result_0
in body
```

The semicolon denotes an `ExprStmt` that sequences the loop before the final defer read. Nested
loops produce nested compositions. Bindings before the loop become enclosing `Let` nodes; bindings
in its body become per-iteration `Let` nodes. A generator expression goes through
`lower_list_comp` instead, which builds a `Comprehension` node holding the element and one
generator per `for` clause, each with the guards that follow it; `ccl/comprehension.rs` turns that
into the lambda and application encoding, whose shape depends on the number of generators and
guards.

A loop without `yield` is a statement, and its value is `unit`. A feed-only loop that ends a block
lowers to `loop; unit` (`lower_final_stmt`), and so does a feed-only loop in a loop body
(`lower_loop_body_chain`). The collection the composition builds is never the block's value, so two
`match` arms whose loops differ in length, or a loop beside `()`, join at `Unit`.

An ordinary `=` inside a loop body introduces an immutable local when its name belongs to that
body or is fresh there. Assignment to an enclosing name is rejected with a diagnostic directing
the writer to `:=` for mutable state. Function definitions inside the loop follow the same scope
rule as assignments.

### Mutation-accumulation loops

A loop that writes an outer mutable variable with `:=` or `+=` retains a structured `For` node.
`find_mutation_loop_vars` finds those writes, including writes under conditional branches. The
`For` body is a statement chain ending in `unit`: mutable writes become `MutWrite`, feeds become
`Feed`, ordinary local bindings become `Let`, and bare effect expressions become `ExprStmt`.
Lowering does not construct a recurrence or decide whether each `MutWrite` has a mutable type.

`mut_elim` consumes `For` and `MutWrite`. It builds one guarded `LetRec` history per loop, whose
decision contains a `writes` record keyed by accumulator. It supplies read-your-writes behavior
and hoists each in-loop feed out as a loop over that history feeding each value. `planning::plan_loops` subsequently
turns the recurrence into `Transact`; operator conversion realizes an induction-domain transaction
with `InductionStore`. See
[The model: histories and causal recursion](mutability.md#the-model-histories-and-causal-recursion)
and [mut_elim: eliminating overwrite mutability](mutability.md#mut_elim-eliminating-overwrite-mutability).

A generator with loop-carried mutation uses this `For` path and a synthesized result defer. Each
`yield` feeds that defer. A conditional in a mutation loop becomes a statement-position `Case`
whose branches contain statement chains. The merge of a write branch and its carry is constructed
by `mut_elim`. A nested `for`, at the body's top level or inside such a conditional, lowers as a
loop of its own whose recurrence is nested in the enclosing one
([ir.md](ir.md#transact--the-domain-parameterized-recurrence-carrier)). A `with begin():` block
nested inside such a conditional is unsupported.

## Tuple patterns

`AssignmentBindings::Tuple` lowers `𝑝₀, …, 𝑝ₙ = 𝑣` to shadowing `let`s. Each component's value is
bound to a minted name, and only then does each component pattern bind from the name its value
is under, so `b, a = (a, b)` reads both old values.

A tuple literal under a tuple pattern of the same length binds each element directly, at every depth
of nesting, so the statement builds no tuple it only takes apart. Any other value is bound once to a
minted name, and component `𝑖` reads its projection `.𝑖`. A source product stores collection reads
of Feeds. The inline pass splits a static product containing these reads into component bindings,
retaining computed siblings once and keeping unrelated fields independent of a Feed's contents
([optimization.md, "Functions held in products"](optimization.md#functions-held-in-products)).
Writable references cannot be stored in source data structures
([mutability.md, "`Feed` is a CCL type"](mutability.md#feed-is-a-ccl-type);
[chl-spec.md, "A deferred collection inside a data structure"](../../../docs/chl-spec.md#a-deferred-collection-inside-a-data-structure)).

A `for` binder that is a pattern or `_` lowers as the loop over a minted name whose body starts
with the assignment `𝑝 = 𝑒` (`ForPattern` in `lower/loops.rs`), so every loop site lowers a binder
that is one name. The pattern's names leave the body's mutation scope: they shadow a like-named
outer binding, as a plain loop variable does. A comprehension binder that is a pattern binds a
minted name, and each name the pattern binds reads what the assignment `𝑝 = 𝑒` binds it to, in the
binder's guards, the generators after it and the element (`lower_clauses` in
`lower/comprehension.rs`). `_` binds a minted name that nothing reads.

## Feed declarations and operators — `x: Feed(V)` / `<<` / `<<=`

Feed syntax initially produces `Defer`, `Feed`, and `Define` nodes. A feed is given its value by
its `<<` contributions or exactly one `<<=`, and mixing the two is an error. A feed with neither is
the empty collection of its element type, and one whose element type nothing determines reports
`UndeterminedElement`. An HTTP route's responses must be defined: with neither, they report
`NoFeedOrDefine` (`channelize::run_requiring`). Feed and define expressions have type `Unit`.

| CHL | Lowered role |
|---|---|
| `x: Feed(V)` | Bind the feed place a `Defer` declares |
| `x << value` | Add a `Feed(x, value)` contribution |
| `x <<= value` | Add the sole `Define(x, value)` contribution |

`x: Feed(V)` becomes `let x : Feed(V) = Defer in body`, the `Defer` imaging the annotation.
A declaration with any other annotation requires an initializer. Feed and define statements
sequence through `ExprStmt`. A borrowed parameter is a named binder, so inlining substitutes the
place the caller lent for it.

`run std::http::serve(…) as server` instantiates the embedded route module. Its `@Builtin`
declarations read the route's address off the module's `const` parameters `port`, `method` and
`path`: `@Builtin type Reqs` is an alias of the route's source-domain type, spelled `Reqs`,
`_requests` binds a `Source`, and `_responses` a response `Defer`. Sink registration records the
response declaration. `respond(values: Reqs |=> http::Response)` defines
that response data function with `<<=`. The importable `std::http` module declares the shared
nominal values and pure helpers.

Linking instantiates route source names in expressions and types, including exported aliases
and quoted predicates. Module interfaces retain route templates for that substitution. A nested
run over outer constant parameters retains a symbolic template until its enclosing run supplies
the address. Checking a module uses unopened sources; only linking a concrete root opens routes.
The exported `Reqs` alias consequently names the same source domain as the run's requests.
Renaming a source for a run prefixes its type's spelling with the run's name, so a diagnostic
prints `server::Reqs` (`SourceName`).

`std::io::stdin` declares `StdinPositions` and the builtin `lines()` function.
Lowering registers the process's source once. The function's body is a `Source` node, which
requires `ObserveWorld` when called. All calls address the same source, including replacement
versions.

`std::io::stdout` declares `@Builtin _stdout: Feed(String)`, which lowers like `_responses`: a
`Defer` that sink registration records, here as the process's stdout sink. Its `Defer` carries
the `lower.sink_binding` mark, so inference types each contribution to the feed as causing
`AffectWorld` rather than `Append` (`sink_feed_declaration` in `lower/sinks.rs`). `write` feeds
its argument to `_stdout`. Every import of the module links to one shared import, so a program
binds one stdout sink. A feed with no contribution is the empty collection, so a program that
imports the module and writes nothing outputs nothing.

`out = test_sink()` binds a response `Defer` to a `TestSink` registered by the test through
`GlobalContext::register_test_sink`. This form exists only under `cfg(test)`. `sink_declaration`
in `lower/sinks.rs` recognizes it; non-top-level blocks reject it, and a nested `@Builtin`, because
the program's sink record reads only top-level bindings.

### The `channelize` step (feed channelization)

`channelize::run` executes on the inferred and inlined tree immediately after `mut_elim`, before
`lambda_elim` and loop planning. `mut_elim` has already hoisted feeds from structured mutation
loops, so channelization handles them like feeds from other expressions. It eliminates `Defer`,
`Feed`, `Define`, and `ExprStmt` before downstream passes run.

For each cluster of consecutive defer bindings, channelization extracts its feeds or define from the
cluster body and builds a channel expression for each feed place. Multiple feeds combine with
`Copair` (`++`), each contribution under its feed's site's tag ([sites.md](sites.md#channel-tags)).
A feed in a loop's step contributes over the loop's source. `channelize` reads the step with
`mut_elim`'s writer walk (`step_feeds`), which gives each feed the path of conditionals it fires on,
and a feed on a path restricts the source to the positions where the path holds. Outside every loop,
a feeding `Case` stands at the scope's one position, `()`, and its feeds are the step's of a loop
over that position. A conditional adds no level to a feed's keys, and a loop in an arm adds its own.
The cluster is bound on its body's spine, the `let`s, groups and statements reached through their
bodies, above the first binding whose definition reads one of its channels. An extracted feed takes
a copy of each binding it reads whose scope its channel leaves: a `let`, or a channel group, which
is what a feed declared beneath the extracted one, as in a loop body, has become by then. A binding
on the spine above the cluster is not copied, since the channel reads it where it stands. A
recurrence group is not copied. The cluster becomes a mutually scoped `Feed`-kind `LetRec`.
Recognition later orders an acyclic group as `Let` bindings; an unguarded cycle between channels is
rejected.

`channelize` also lifts defer-returning bindings and substitutes aliases that carry feed places.
It drops the `ExprStmt` nodes after their feed contributions have been extracted. The
[mutability design](mutability.md) records the phase order; `channelize.rs` documents its
extraction cases and structural errors.

### Inference before channelization

Inference checks `Defer`, `Feed`, and `Define` on the source-shaped tree. A defer has a transient
`Feed` history type with rigid domain `ChanDom(d)`, and each contribution is constrained to its
feed place. The domain name lets consumers type against the place before the channel is assembled.
Channelization stamps constructed nodes from their typed children, then substitutes each rigid
name with its assembled domain and erases the `Feed` history wrapper. This does not require a
second inference pass. The strict post-channelization type check verifies the result. See
[Feed places as invariant histories](type-inference.md#feed-places-as-invariant-histories).

For a structured mutation loop, `emit_for` checks that the source is a function, binds its domain to
the loop's position and its codomain at the position to the loop target, and checks the body as a
statement. A group's element type reads its key, which is the position. The `For` node has type
`Unit`.
`mut_elim` constructs the later decision record and its `__to_<defer>` feed fields.

## `if`, `match` and `try`

An `if`, `match` or `try` is an expression wherever it stands (`lower_final_stmt`). Each of its
blocks lowers by `lower_stmts_inner`, and a block's value is its last statement's. A last statement
that is not an expression (`ends_in_value`) lowers over a manufactured `unit` (`lower_final_stmt`),
and a missing `else` is `unit` too. The result is normally a `Case`; a default-only `match` uses the sequence
described below. One before its block's last statement is sequenced before the rest of its block by
an `ExprStmt`.

An `if` or `match` block used as an assigned value parses as `ChlExpr::Block`, and lowering sends
its final statement through the same path. The one-line `match` form does so as well. No separate
block-expression node remains.

A `with begin():` block lowers to a `Begin` whose body ends in the value of the block's last
statement, wherever the block stands (`lower_with_block`). A last statement that is an expression, a
`raise`, or an `if`, `match` or `try`, is that value (`ends_in_value`, `lower_tx_tail`). Any other
last statement leaves the block's value `unit`. An assignment binds the block,
`let x = Begin{…} in rest`, and a statement sequences it, `ExprStmt(Begin{…}, rest)`. A block that
ends another block, such as a function body or a branch, is that block's value, as an `if` is
(`ends_in_value`). A block inside a `with begin():` block is a nested transaction, which
`lower_tx_block` refuses.

Loop bodies and `with begin():` blocks lower their conditionals with their own statement chains,
passed to `lower_match_over` and `lower_try_over`, so that `mut_elim` and `transact_phase` find
writes and feeds in each branch. A branch's chain ends in its last statement's value, as any block
does (`lower_loop_body_value`, `lower_tx_tail`), so the branches join in every position. A loop
body's chain ends in a manufactured `unit`: a loop's value is `()`, so every statement of a loop body
is sequenced before the rest, and an expression there is an expression statement
(`EXPRESSION_STATEMENT`).

Nothing reads the value of an expression that an `ExprStmt` sequences. Inlining makes a call that
is a statement the chain of its function's body. Once inlining has run, `discard_statement_values`
(`src/ccl/context.rs`) ends each such chain in `unit`, and each block of an `if`, `match`, `try` or
`with begin():` block that a statement holds. The value a chain or block ended in becomes a
statement of it, and the expression is typed `unit`. Exception elimination and the phases after it
read what a statement holds as a chain of statements.

## `raise` and `try`

`raise 𝑒` lowers to `Raise { value }`, a `Unit`-valued statement on the chain it stands in. `try`
lowers to `Try { body, handlers }`, one `Handler` per `except` clause holding the type it catches
and its body under the clause's binder, or under an inaccessible one where the clause names none
(`lower_try`). In value position a `try` is lowered as an `if` or a `match` is, its value the join
of its blocks'. A statement `if` with no `else` lowers its missing branch to `unit`.

A `with begin():` block's body lowers `raise` and `try` the same way, with each `try` block
lowered as a block body (`lower_tx_block_inner`).

A `for` loop whose body holds a `raise` or a `try` takes the form its other statements choose
(`carries_state`): a `raise` or a `try` carries nothing from one iteration to the next. Exception
elimination gives a `For` and a feed-only loop alike the loop state it adds where an exception
escapes the body ([ir.md](ir.md#exceptions)).

## Variants and match

A variant constructor becomes `VariantCtor(tag, payload)`. A bare `` `tag `` and `` `tag() ``
both supply a `unit` payload. The payload can be a tuple or record, using ordinary term syntax.
`Option(T)` names the nominal type `std` declares, built by `Option::some` and
`Option::none` ([nominal-types.md](nominal-types.md#option-in-std)). The backtick tags
`` `some `` and `` `none `` are ordinary tags that build a structural variant.

`match 𝑠` becomes a `Case` with a scrutinee and one `Branch` per arm. Tagged branches carry a
`Pattern(tag, binding, empty_payload)` and a literal `true` guard. A named payload binds its name.
Both ``case `tag(_)`` and ``case `tag`` use a fresh inaccessible binder, but only the latter
sets `empty_payload`: it requires the tag's payload to be `Unit`. Duplicate tags are rejected.
`case _:` must occur once at most and must be last.

Inference constrains the scrutinee to be a subtype of the branches' variant. Shared tags carry
their payload types directly into the pattern bindings. Without a default arm, the branches'
variant is closed, so every possible scrutinee tag must have an arm. With a default arm, it is
open to extra scrutinee tags while retaining the payload constraints on shared tags. Branch result
types join to determine the `Case` result.

### Surplus match arms

The scrutinee may have fewer tags than the arms cover. Such arms stay in the tree. Their
`variant_project` produces an empty restriction, so they contribute no value at runtime.
Inference pins an otherwise unobservable payload type to the type of its position, then to a type
accepted by its uses, or to `Unit` if neither applies. Exhaustiveness applies from
scrutinee tags to arm tags; surplus arm tags are valid. The fan-out for a `match` inside a lambda
combines restrictions on the same domain with
`DisjointJoin`, as distinguished from `Copair` in
[ir.md](ir.md#copair-and-disjointjoin--two-collection-combining-operations-not-one).
Each restriction reads the scrutinee. With more than one arm, a scrutinee other than the lambda's
parameter or a variable is first bound to a variable, `let 𝑠 = scrut in …`, so it is computed once.

Pruning against the scrutinee read alone can remove tags still present in the enclosing lambda's
domain: specialization may narrow the read without narrowing that parameter. The resulting body
would handle fewer tags than its declared domain. The arm is therefore retained and its payload
resolved from its uses; see
[An unobservable arm payload is pinned to what its uses require](type-inference.md#an-unobservable-arm-payload-is-pinned-to-what-its-uses-require).

### Scalar match encoding

A scalar `match` in value position compiles to a one-shot driver. Each tagged arm restricts that
driver through `variant_project(tag)`, evaluates its body on the surviving payload, and combines
the arms with `Copair`. `final_or_default` extracts the resulting scalar. The scrutinee enters
each arm through `const(𝑠)`; it is not the input to the `iterate` driver, which accepts no input.
With more than one tagged arm, a scrutinee that is not a variable is first bound to one, so the
arms read one computation of it.
The corresponding scalar guarded `if` uses guard restrictions and first-match complements instead of
tag projections. A single tagged arm needs no union. `variant_project` takes its payload extent
from its own type, which is available even when the scrutinee cannot carry that tag.

This one-shot scalar encoding is called the C-form in `lambda_elim.rs`. Replacing it with
`𝑠 ▷ (λ __scrut → match __scrut { … })` would require feeding the scrutinee into the planned
`iterate`, which accepts no upstream input. A single tagged arm avoids `Copair`, but its stream
is still an iteration site. Without a default, `final_or_default` takes the bare stream and
reports an invariant violation if that stream is empty; it does not invent a result. With a
default, it takes `(stream, default)` and returns the default when no tagged arm contributes.

### The default arm

`case _:` has no pattern and contributes the fallback value to `final_or_default`, outside the
tagged-arm union. It needs no synthesized complement predicate. A default-only `match` lowers to
`ExprStmt(scrutinee, default_body)` so the scrutinee is still checked, while the result does not
depend on its value or require a variant scrutinee. Channelization removes the `ExprStmt`.

The open variant used by inference is necessary to preserve payload flow from scrutinee to arm
binder while allowing extra tags. A common supertype above both the scrutinee and arm variant
would lose that payload constraint. In lambda elimination, the variant consumed by projections
includes the scrutinee's tags as well as the tagged arms when a default is present. A tagged
`match` with a default inside an enclosing lambda remains unsupported by that elimination path.

## Type annotations

`lower_type_expr` converts CHL type syntax into CCL types. A written annotation is retained on
the relevant binding or expression for inference to check. `Type::Hole` remains available for
unannotated positions and the `_` type wildcard.

A refinement `{T where p}` becomes a `Type::Refinement` over the lowered base and a lowered
predicate. In that predicate only, term `_` names the reserved `__elem` binder. The context
restores its ordinary meaning after the predicate; type `_` remains a hole. A nested refinement
is flattened so its predicates restrict the same element. Predicate type checking occurs during
inference. See [Refinement syntax](../../../docs/chl-spec.md#64-refinement-syntax).

`T => U` becomes a nondependent compute function type `𝐴 ⇒ 𝐵`, with both operands lowered
recursively. A data collection uses its collection constructor instead. Function-type syntax in
value position is rejected. Refinements nested in either operand retain their predicates for
inference to check.

## Type-alias statements

A capitalized assignment `Name = T` declares a type alias. `pre_declare_type_aliases` scans each
block forward before its statements lower, converts every right-hand side through
`lower_type_expr`, and records the result with its statement in `LoweringContext::type_aliases`. A
type use substitutes the `Type` of the innermost declaration whose statement ends before the use,
and a use above every declaration of its name is refused. An alias may therefore refer to an
earlier alias in its block, but not to itself or a later alias. Built-in type names cannot be
redefined, and a name cannot be declared twice in one block. A type parameter is declared in the
same table, in scope throughout its definition.

The alias statement emits a `LetType` over the rest of its block (`lower_type_alias_decl`), holding
the same `Type`, or Module type, its uses substitute. Uniquify resolves the type's predicates
at that node, so a predicate reads the bindings the declaration sees, and then removes it
([ir.md, "Type aliases resolve where they are
declared"](ir.md#type-aliases-resolve-where-they-are-declared)).

`with_block_type_aliases` snapshots and restores the alias map around nested blocks. Top-level
recovery declares aliases directly and collects their errors so other statements can still be
checked. Nested block lowering stops at the first alias error.

## Names lowering resolves

Lowering returns, beside the tree, a `ResolvedNames` table with one row per name it resolves in a
type or a module path: `CompiledProgram::resolved_names`, each row a `ResolvedName`. Those names
have no place in a term. Lowering substitutes an alias by the type it names, turns a nominal type's
name into a `Type::Nominal` and a type parameter into a `Type::Param`, and turns a qualifier into
the module it reaches, so no pass after lowering holds the name. A row is the use's span, the name
as written there, and the span of the declaration the name resolves to.

| A use of | Resolves to | Lowering records it in |
|---|---|---|
| a type alias: `Item` in `def f(i: Item)` | the alias's name in `Item = {price: Int}` | `LoweringContext::type_alias`, from the declared name's span `DeclaredAlias` holds |
| a type parameter: `T` in `def first(T, a: T, b: T) => T` or in `type Pair(T): pair(a: T, b: T)` | the `T` that heads the parameter list | `type_alias`, which holds a type parameter as a `DeclaredAlias` with the span its declaration writes it at |
| a nominal type: `Shape` in `s: Shape`, in `Shape::rect(1, 2)` and in `case Shape::rect(w, h)` | `NominalDecl.span`, the name the declaration binds | `LoweringContext::resolved_nominal`, from type lowering and `nominal::resolve_type` |
| a module qualifier: `catalog` in `catalog::price` | the empty span at the start of the module's file | `LoweringContext::qualifier`, from `Qualifier.file` |
| a type a `use` item brings in: `T` in `x: T` after `use m::T`, and `F` after `use m::T as F` | `T`'s declaration in `m` | `type_alias`, from the `name_span` `Reached::Type` carries, or `resolved_nominal`, from `used_nominal`'s `NominalDecl.span` |

A span names its file, so a target in another module's file resolves there. A name with no
declaration in any source has no row: `Int` and the other built-in types, and a type parameter or
alias the compiler declares for itself, such as a trait instance's variables.

A `use` type name resolves into the module that declares the type, for an import's `use` clause
and a run's alike. `TypeMember.name_span` is where a module writes an alias's name, and
`Reached::Type` carries it to the `DeclaredAlias` the `use` name declares. A type member of a Module
type is declared in no module, so a `use` name for one has no row.

**Planned.** A `use` item and each qualifier segment after the first get rows too: a `use` item
that names a type resolves to the alias or nominal declaration, and one that names a value to the
member's binding occurrence, through the `Uid` uniquification gives the member's binder.

The table is an output of lowering, not of provenance. No pass after lowering reads or rewrites the
names it records, so a row needs no `NodeId` and no copy rule. It describes the program lowering
saw, which is the program the `pre-inference` pane holds, and like the tree it exists only when
lowering succeeds. A `Type` cannot carry the ids instead: it derives `Clone`, `Eq` and `Hash`, keys
the solver's constraint cache, and is cloned by the solver, substitution, monomorphization and
planning outside any recording ([provenance.md](provenance.md#the-occurrence-field)). A name
resolved twice, as an annotation is when it is checked for a Module type before it lowers as a
type, is one row.

`every_resolved_name_spans_its_spelling`, over the pipeline corpus, checks that the text at each
row's use span is the name the row records, and that a span target's text is that name too, except
for a module's empty span. A `use … as` rename is the other exception, where the target writes the
declared name; the corpus is single-file and holds none.
`lowering_resolves_the_names_written_in_types` checks that an alias, a type parameter, a nominal
type's parameter and a nominal type each resolve, in annotations, a qualified constructor and a
`match` arm's pattern.
`a_type_a_use_item_brings_in_resolves_into_its_module` checks that an alias and a nominal type a
`use` item brings in resolve to their declarations in the other module, through an import, a run
and a rename.

## Module syntax

A top-level `import` or `run` with its `use` clause, `pub` on a value binding, a `def`, or a type
alias, and a qualified value, type, label, or tag lower ([docs/modules.md,
"Imports"](../../../docs/modules.md#imports), [docs/modules.md,
"Runs"](../../../docs/modules.md#runs)).
A module lowers once, and linking creates each run of it from that lowering ([docs/modules.md, "A
module lowers once"](../../../docs/modules.md#a-module-lowers-once)). Lowering resolves each
qualified form against the module's import names and run names (`ccl/lower/modules/scope.rs`): a value
to the raw name `m::f`, which creating the module's run resolves to the binder in `m`'s run, a type
to the type its alias names, spelled through `m`, and a label to a `Label` of the module it names.
An import's `use` name for a value lowers as a raw name, which the same scope resolves. A run's is
a `let` at the `run` statement. A `use` name for a type is an alias, in scope throughout the module
for an import and from the statement down for a run. A `run` statement lowers to a
[`Run`](ir.md#run--a-run-statement-before-linking) node over the rest of the module, below a `let`
per argument. A value `param` lowers to a `let` at the head of its module's chain, of its default,
which creating a run or a shared import replaces with its argument ([docs/modules.md,
"Runs"](../../../docs/modules.md#runs)). A shared import's arguments are bound at the head of its
chain, one shared import per module and distinct set of arguments ([docs/modules.md,
"Imports"](../../../docs/modules.md#imports)). A Module-typed `param` lowers to a `let` per entry of
its Module type, which creating a run binds to the argument's members, and a top-level binding of a
module to nothing ([docs/modules.md, "A Module type is not a
`Type`"](../../../docs/modules.md#a-module-type-is-not-a-type)). A sink is declared, and registered
by each run of the module.

An unavailable `use` member retains its module and original spelling rather than a guessed
declaration category. A dependent constructor pattern or requirement fails with
`LoweringError::UnavailableMember`, whose cause is the earlier module error. Statement recovery
contains the failure, and compilation omits its duplicate diagnostic. An unavailable instance head
skips the whole instance before its declaration or bodies are checked
([docs/modules.md, "The module interface"](../../../docs/modules.md#the-module-interface)).

The rest of the module syntax parses ([chl-spec.md](../../../docs/chl-spec.md), "9. Modules") and
does not lower yet: `@RenamedFrom`, `@Discard`, `pub` on a mutable variable, and a write to another
module's member. `refuse_module_syntax` (`ccl/lower/module_syntax.rs`) walks the whole module,
every block and every expression, and reports one `LoweringError::Unsupported` per construct, and
the module lowers nothing when it reports. A path with a capitalized qualifier segment,
`Price::discounted`, is refused as a method reference rather than as module syntax
([chl-spec.md](../../../docs/chl-spec.md), "6.8 Nominal types and methods"). A module that
uses refused syntax therefore reports only those refusals, and none of the lowering errors its
other statements would raise.

### Sink domain contracts

A sink retains its required input domain independently of the inferred response expression.
Inference defers comparisons against rigid Feed channel domains until channelization assembles
their contributions. After that substitution, the compiler compares the sink's actual and
required domains in both directions using the existing subtype solver. A partial Feed cannot
satisfy an HTTP route's complete response contract by passing through the deferred comparison.
A domain mismatch is a source-attributed compilation error before operator conversion.
