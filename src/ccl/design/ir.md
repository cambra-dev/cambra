# CCL IR — the typed AST

CCL is the typed expression tree between CHL source and the dataflow operator graph. Lowering
constructs `TypedExpr` nodes, inference resolves their `Type` slots, and later passes transform the
tree before operator conversion. This document specifies the node vocabulary and the invariants
needed to read or transform it. See the [design index](README.md),
[lowering](lowering.md), [type inference](type-inference.md), and
[optimization](optimization.md) for the surrounding passes.

---

## Key design decisions

### Purity invariant: CCL is a pure value language

Every `TypedExprNode` denotes a value. Type inference, rewriting, and planning may duplicate or
reorder expressions; a node therefore cannot execute I/O or dispatch a sink as a pipeline effect.
`Defer` is a pure placeholder for a deferred output. `LoweringContext` records its sink binding,
and `compile_program` assembles the `SinkConsumer` at the program boundary. Source registrations
follow the same boundary rule. The [CCL invariant](../CLAUDE.md) applies to new node variants.

### Less normalized than ANF

Compound expressions may occur directly inside other expressions. `f(x + y)` can be represented as
`(x + y) ▷ f`; no `Let` is required between the addition and the application. `Let` names a value
when the lowering or a later pass needs a shared binding or a scope. The tree is less normalized
than strict A-normal form, leaving nested expression structure available to later rewrites.

### Stack use in tree walks

Program nesting sets the depth of a recursive descent through expressions. A walk can use a loop
with an explicit stack, or check the remaining thread stack at each recursive step.
`TypedExpr::walk_children` and `walk_children_mut` perform this check for callbacks that recurse
through them, as does `scope::for_each_scoped_item` for scope-aware walks. Duplication checks the
stack at each expression it copies. A direct descent through `TypedExprNode` fields needs its own
loop or a call to `util::ensure_sufficient_stack` on the recursive path.

### Structured names and α-uniquification (Barendregt convention)

`Name` distinguishes source spellings, minted binder identities, compiler binders, and references
inside dependent types (`ccl/names.rs`):

| Variant | Identity and use |
|---|---|
| `Raw(String)` | Source spelling before uniquification; lexical scope distinguishes equal spellings. |
| `Unique { base, uid, home }` | Source binder minted by `uniquify`; `uid` distinguishes binding sites, while `base` retains the source spelling and `home` the imported module or run whose top-level member it binds ([docs/modules.md, "Names carry their home"](../../../docs/modules.md#names-carry-their-home)). |
| `Synthetic { kind, uid }` | Compiler binder with a fresh `uid`; `kind` identifies its origin (`Pair`, `Mono`, `FloatedDefer`, `SolverArg`, or `Component`). |
| `Reserved(ReservedName)` | Special name: `__elem^𝑛`, a reference to a refinement's element, indexed by the refinements between it and that refinement ([type-inference.md, "A refinement's element is referenced by index"](type-inference.md#a-refinements-element-is-referenced-by-index)). |
| `PiBound(PiRef)` | Bound reference in a function type's codomain; its de Bruijn index determines equality, while its spelling hint is display metadata. It is never a term binder. |

Lowering can produce two `Let` binders spelled `x` for successive source assignments. The
`uniquify` pass mints an identity for each source binding site and resolves bound uses according
to lexical scope. A reference to the second binder then differs from a reference to the first,
even though both display as `x`. `Unique` and `Synthetic` draw identifiers from the same fresh-id
space; a synthetic name records compiler origin rather than claiming a source declaration.

Structural comparison of copied, already-minted terms preserves binder identity. Independently
lowered α-equivalent terms can have different `uid`s and need not compare equal. The comprehension
phase therefore runs after `uniquify`, so the generator source it copies into a loop-join predicate
is already minted and the copy keeps its `uid`s. Lowering's own copies, such as a chained
comparison's middle operand, are taken before `uniquify`, which mints each copy separately.
Linking uniquifies each run's copy of its module's chain alone, with the members its qualifiers
reach and the module's `use` names beneath its binders ([docs/modules.md, "A module lowers
once"](../../../docs/modules.md#a-module-lowers-once)).
`uniquify` does not mint again at an already-minted binding site, so a predicate shared by `Rc`
keeps one `uid` at every site it occupies. No pass may mint fresh uids on an equality-mediated path:
copying must preserve the identities that refinement deduplication and other structural comparisons
use. Within this mint-once, copy-preserving representation, structural comparison implements the
α-equivalence checks without another scope analysis. It does not identify independently minted
α-equivalent trees.

Copies keep their binders' identities, so two copies of one binding site can meet in one scope:
a specialization clone's argument and the body of another clone of the same definition, or two
copies of one value under one writer. A rewrite that moves a `let` binder into a scope it did not
occupy therefore renames it first (`refresh_let_binder` in `ccl_utils.rs`): the binder gets a fresh
`uid` of the same kind (`Name::refreshed`), and its reads follow, in terms and in type slots. The
kind stays because later rules read it, such as `Name::is_anf_temp`. A substitution that copies a
term holding two copies of one binding site gives both one fresh name
(`scope::freshen_bound_names`), so the copies stay copies of one site: `channelize` leaves a loop's
binder in the loop and in each channel it builds over the loop's source.

At the post-`uniquify` checkpoint, every binding site must be `Name::Unique`, not merely a minted
name. A surviving `Synthetic` binder there indicates that a pass minted it too early. The check
does not require globally distinct uids, since copied binding sites retain their original identity
(`assert_all_binders_minted` in `uniquify.rs`).

`Name::base()` is for display. Scope and identity checks use the variant and its fields, such as
`is_elem()` for the reserved refinement binder. Dependent function types close references to a
`PiBound` index; its hint can differ between references that compare equal. See
[type inference](type-inference.md) for the locally nameless refinement representation.

### Binding structure lives in one place

`ccl/scope.rs` defines term binding with `for_each_scoped_item`. It yields direct children with
their enclosing binders and yields the name occurrences made by the node itself. Free-variable
analysis, `Subst::rewrite_expr` and inference's `check_scope_valid` use that walk. The scope rules
are:

| Node | Binder scope |
|---|---|
| `Lambda` | `params` bind in `body`, and each in the types of the ones after it. Its argument is the product of their types: the one's, the tuple of several, or the unit for none. A lambda of other than one parameter takes a parameter list, which inlining substitutes call by call, so past inlining every lambda left binds one parameter. |
| `Let`, `MutDecl` | `binding` binds in `body`; `bound_expr` or `init` is outside its scope. |
| `LetRec`, `DefGroup` | Every group binder binds in every definition and in `body`. |
| `For` | `position` and `target` bind in `body`, and `target`'s type is in `position`'s scope; `iter` is outside their scope. |
| `Case` | A branch pattern's payload binder binds in that branch's `guard` and `body` only. |
| `Comprehension` | A generator's `target` binds in its own `guards`, in every later generator, and in `element`; its own `iter` is outside its scope. |
| `Feed`, `Define` | `name` is a use of an enclosing binder. |
| `Borrow`, `MutWrite` | The place root is a use of an enclosing binder. Each index expression is in the enclosing scope. |
| `Transact` | Keys and writer footprints are history-record labels, not variable uses; the node binds nothing. |

`Binders` borrows binder slots without allocating a list and implements the `shadows` check for
each child. A comprehension's binders come into scope one generator at a time, so its covering
scope is a prefix of its generators (`Binders::Generators`) and the prefixes nest: each scope
extends the one before it, and the last one matches `walk_bound_names`. Every other node's scopes
are disjoint, and their concatenation matches `walk_bound_names`. A `For`'s position is a name with
no type slot: its type is the domain of `iter` (`mut_elim::loop_domain`). `Transact` labels are
emitted as `KeyRef`, distinct from the `VarRef` occurrences that free-variable analysis counts.

The walk yields a type slot that a binder of the node scopes over, a `For` target's type under the
position, as a `TypeSlot` item with those binders. The node's other type slots sit in its own scope,
and `TypedExpr::walk_ambient_type_slots` reaches them; a walk reading the names a type reads takes
both. The predicates those slots carry require the caller's type walk.

The immutable walk lists children in `TypedExpr::walk_children` order. It groups each binder's
children consecutively, so `for_each_scoped_item_mut` can announce a scope once and pair it with the
mutable child walk. Tests in `scope.rs` check child order, name occurrences, the split of type
slots, and agreement with `TypedExpr::walk_bound_names`. The scope and binder enumerations are
exhaustive over node variants; adding a binding form requires declaring its scope and its binder
slot. `uniquify` walks its own mutable environment because it mints names before descending, but
checks its result against `walk_bound_names`.

`Subst` is simultaneous: a replacement is not substituted into another replacement during the
same application. `Subst::rewrite_expr` restricts mappings under binders that shadow their keys
and asserts that a replacement cannot be captured by a crossed binder. Its in-place discharge
keeps the replaced occurrence's root `NodeId` and freshens replacement interiors. Transport mode
(`Subst::apply_expr_inner`) constructs a new tree and records new node identities. Both modes
visit refinement predicates in type slots as well as expression children. A substitution may be
vacuous in the expression children yet still affect a predicate or a witness reference in a type.

### Every stored type is well-scoped

Every type slot is well-scoped at every phase: each name free in it is bound by a term binder
around the slot's node. A program reads no name free: a source lowers to `Source(name)` and a sink
to a binding. The term binders are the ones [Binding structure lives in one place](#binding-structure-lives-in-one-place)
lists. Inside a type, that type's own binders bind too: a Pi binder over its codomain, a dependent
tuple's component over the components after it, `__elem` over a refinement's predicate, and a
held term's binders over that term. A sum binds its witnesses within its own type and nowhere
else, and a generalized type's `Poly` binds its type parameters within that type and nowhere else.

The rule does not change from phase to phase. Lowering and elimination change which form a term
takes, not what binds where:

- A morphism's binder binds within the morphism's own type. A morphism after it in a chain names
  no binder of an earlier one
  ([A chain names each position](type-inference.md#a-chain-names-each-position)).
- A morphism lambda elimination lifts out of a parameter's scope receives in its input every value
  its term reads. Where only its type reads the parameter, through what the morphism receives, its
  type is generic in that part ([Generalized types](type-parameters.md#generalized-types)).
- A view of a collection before lambda elimination is written with its position bound,
  `λ 𝑟 → 𝑟 ▷ __hist ▷ 𝑠₁ ▷ … ▷ 𝑠ₙ` (`ccl_utils::pointwise_view`), as a loop over a collection is
  (`λ 𝑟 → (𝑟 ▷ 𝑥𝑠) ▷ (λ 𝑥 → body)`).

An opaque `let`'s name is the one exception, and only until mutability elimination. While
inference runs, a read binder's definiens is a mutable variable no type may name, so a type lifted
past the `let` keeps the binder's name (`Typing::close_let_type`). Mutability elimination names the
value each read took and makes every opaque `let` transparent
([A read is named while inference runs](mutability.md#a-read-is-named-while-inference-runs)).

[dependent-types.md](dependent-types.md) maps the forms that bind inside a type.

`well_scoped::assert_well_scoped` checks the rule in debug builds at every boundary `settle` checks,
type parameters included, and `infer::debug_assert_no_free_witness` checks witnesses. A function's
binder, read by index, is checked too: no unnamed function's codomain reads the function, since such
a reference counts the function as its binder and has no name to read. In debug builds
`Expr::with_ty` checks the top of each type it stores (`Type::assert_indices_bound`), which reports
a type where it is built, and `assert_well_scoped` checks every type slot at every depth at each
boundary, however the slot was written. A rebuild whose codomain may read its binder states the
function with `Type::fun_over`, which binds it exactly when the codomain reads it, and a chain hands
each morphism the codomain before it read by name (`ccl_utils::chain_type`).

### Source locations on substituted parameter projections

A function's parameters are binders of its `Lambda`, each a `TypedBinding` with its own occurrence.
The named fields of a constructor pattern of several parameters are not: `bind_parameters`
substitutes a projection of the arm's payload binder for each use, so `w` in
`case Shape::rect(w, h): w` becomes a projection. The outer `Apply` of the substituted projection
keeps the field occurrence's `NodeId` and source span. Its `Proj` child carries the field's
declaration span from the substitution template, tagged `lower.param_proj`, which is the label a
definition lookup identifies a substituted projection by. A definition lookup can therefore
distinguish the use site from the declaration.

Replacing each field with an inner `let w = payload.0` would introduce `Let` nodes that lambda
elimination lifts to function-valued bindings, whose `zip(.0, .1)`-shaped morphisms need reductions
that simplification does not implement. Direct projection substitution avoids that form.

### Application shape

`Apply` has one function child and one argument child; its symbolic form places the argument first:
`𝑎 ▷ 𝑓` means `𝑓(𝑎)`. A one-argument CHL call uses one `Apply`. A multi-argument call
`f(a, b)` packs `(a, b)` into one argument, including calls with borrowed parameters. The
function's parameter list binds the tuple's components.

At the IR level, a curried application forms a chain: `𝑏 ▷ (𝑎 ▷ 𝑓)` has an outer application
whose function is the inner application. CHL call lowering currently requires a named target, so
the source spelling `f(a)(b)` is rejected. Curried functions that survive inlining may require a
`curry` combinator that operator conversion does not currently compile. The ordinary tupled
lowering avoids that form; see [lowering](lowering.md).

### `Comprehension` — the surface comprehension node

`Comprehension { generators, element }` carries `[element for … if …]`: one `Generator` per `for`
clause, holding its `target`, its `iter`, and the `if` clauses that follow it before the next `for`.
Lowering builds it; `ccl/comprehension.rs` is the phase that eliminates it, between `mut_read` and
inference.

The phase is placed there because the encoding below is a refined `Cast`, and A-normalization
leaves a refined cast's value as it finds it: the cast's value and its target's predicate hold two
copies of one generator source, and naming a sub-expression under the cast would rewrite only one
of them (`ccl/anf.rs`, "Five recognition contracts: positions a `Let` must never sit between").
Built at lowering, a comprehension reached inference un-normalized. In surface form its element
normalizes like any other term, and the copy the phase takes afterwards is a copy of the normalized
one.

### Lambda/Apply encoding of collection iteration

Collection iteration uses ordinary function nodes in two shapes. A single-generator comprehension
such as `[f(x) for x in xs]` becomes an outer lambda over an iteration position: `λ __iter_record →
__iter_record ▷ (xs ▷ unbox) ▷ (λ x → f(x))`. The first application reads the source at that
position, through `unbox`; the second maps its element through the body. Several generators build
one collection over tuples of positions ([Several generators](#several-generators)).
`ccl/comprehension.rs` builds both, and the `__iter_record` binder it mints is a `Synthetic`:
α-uniquification has already run, so a raw spelling would shadow its twin in a nested comprehension.
A feed-only or yield-only statement loop without loop-carried mutation is built at lowering as `xs ▷
unbox ≫ (λ x → body)` (`lower/loops.rs`) and indexed by the comprehension phase to the same form, `λ
𝑟 → (𝑟 ▷ (xs ▷ unbox)) ▷ (λ x → body)` (`ccl_utils::loop_parts` reads one). Both forms use existing
function nodes; mutation and transaction loops instead retain a structured `For`. `lambda_elim`
removes the lambdas and produces point-free combinators; operator conversion builds the dataflow
operators. See [lambda elimination](optimization.md#lambda-elimination-ccllambda_elimrs) and the
[operational lowering model](/docs/operational-semantics/lowering.md).

#### Several generators

A comprehension over several generators is the comprehension over the first generator of the
comprehensions over the rest, flattened by `uncurry(𝑛)`:

```text
[e for a in S for b in T]
  ⟹  (λ r → r ▷ (S ▷ unbox) ▷ (λ a → λ r' → r' ▷ (T ▷ unbox) ▷ (λ b → e))) ▷ uncurry
```

`uncurry(𝑛) : ((𝑘₁ : 𝐴₁) ⤇ (… ⤇ ((𝑘ₙ : 𝐴ₙ) ⤇ 𝑉))) ⇒ (((𝑘₁ : 𝐴₁) × … × 𝐴ₙ) ⤇ 𝑉)`, where each
`𝐴ᵢ` may read the keys outside it, turns the `𝑛` nested collections into one collection keyed by
the tuple of their positions, one component per generator; `uncurry` alone is `uncurry(2)`. Where
an inner generator's source reads an outer element, as in `[x for xs in xss for x in xs]`, its
keys depend on the outer key and the tuple is dependent
([type-inference.md, "4.8 Dependent tuples"](type-inference.md#48-dependent-tuples)); elsewhere it
is the plain tuple. Each level is a one-generator encoding.

The filters of every generator form one filter, stated as the same nest over the filter's value,
flattened the same way and read at the element: `__elem ▷ ((λ r → … (λ b → p)) ▷ uncurry(𝑛))` on
a cast of the flattened collection. The filter is a collection keyed as the result is, so reading
it at `__elem` is an application at the domain, which `uncurry(𝑛)`'s scheme types whether or not
the tuple is dependent. It is not split across the levels: join planning reads the equalities
between generators off the one filter over the tuple (`planning/join.rs`). A source that may be a
sum is bound ahead of the whole nest, so the filter's copy of it reads the name its level reads. A
source that reads an outer element is bound ahead of its own level instead, inside the element
binder it reads: the level's domain is the source's projection, and A-normalization would name a
source left in place inside the level, out of the domain's scope.

### `MutDecl` — the mutable variable introduction

`x := init` introduces overwrite storage with `MutDecl { storage, binding, init, body }`.
The storage kind distinguishes a local induction accumulator from a run-owned cell
(`x: Cell(V) := init`) before inference chooses or specializes any history domain. The binder is
live only in `body`; the seed `init` is evaluated outside its scope. `MutWrite { place, value }`
writes a [place](#borrow--a-place-argument). The mutability phases eliminate these nodes into a
causal `LetRec` or, for sequential positions, shadowing `Let`s.

`MutDecl` is the node that introduces a mutable variable in an expression body. A `Let` over a
mutable initializer binds the value read from it; `b = a` does not create a mutable alias. A
`Lambda` parameter may also bind a mutable history as a borrowed parameter; it introduces no
storage. Lending a cell's content uses the same place argument as an induction accumulator and
requires a transaction. This distinction is structural and remains available after source
annotations are cleared by inference. See [mutability](mutability.md) for read and write rules.

### Type aliases resolve where they are declared

`LetType { name, ty, body }` is the type alias `name = ty` declared over `body`, where `ty` is a
type or a Module type, each of whose entries holds a type ([docs/modules.md, "A Module type is not a
`Type`"](../../../docs/modules.md#a-module-type-is-not-a-type)). It binds no value: lowering
substitutes `ty` at every use, so nothing refers to `name`. The node holds `ty` where the
alias is declared, because a refinement predicate in `ty` reads values, as `Pos = {Int where _ > k}`
reads `k`, and those names resolve in the declaration's scope, not at a use under a local `k`.

Every use shares `ty`'s predicate terms, and uniquify rebuilds a shared predicate once. A use in a
statement lies in `body` ([chl-spec.md, "6.7 Type-alias
statements"](../../../docs/chl-spec.md#67-type-alias-statements)), so uniquify reaches the
`LetType` first and the use takes the resolution made there. Two uses lie outside `body`:

- `nominal::bind_constructors` binds each constructor around the whole module, so uniquify reaches a
  constructor's parameter type first. Lowering refuses a constructor parameter type whose refinement
  names a binding (`lower_parameter_type`), so every predicate reached there is closed and resolves
  the same in both scopes.
- A run's value argument is bound in a `let` above its `Run` node, annotated with the parameter's
  type with the type arguments substituted, and linking puts each type argument's `LetType` where
  that node stood, so uniquify reaches the annotation first. Only the run's other arguments are
  bound between the two, spelled `__run::…` (`argument_name`), which no source writes, so each
  free name resolves the same at both.

A debug build asserts that a use uniquify reaches before its alias's `LetType` resolves each free
name as the `LetType` does. Uniquify then replaces the node with `body`. No pass after it sees a
`LetType`, and each has an unreachable arm for one.

### `Run` — a `run` statement before linking

`Run { name, module, statement, arguments, modules, types, body }` is the `run` statement at
`statement` that declares the run `name` of `module`, over `body`, the rest of the declaring module.
`arguments` names the parameters it passes value arguments for, each bound in a `let` above the
node, and `modules` holds each module argument: its parameter, the module as the declaring module
spells it, and the argument's span. `types` holds each type argument with its parameter and span,
and linking puts a `LetType` of each where the node stood, so uniquification resolves its
refinements in the declaring module's scope. A module lowers once, before any run of it exists, so
the statement cannot stand for the run's chain yet. Linking creates the run and replaces the node
with its chain around `body` ([docs/modules.md, "A module lowers
once"](../../../docs/modules.md#a-module-lowers-once)). No pass after linking sees a `Run`, and each
has an unreachable arm for one.

### `Abstract` — a value known only by its type

`Abstract` is a leaf with no definiens. In a module's chain it is bound by the `let` of a parameter
with no default, or of a member a Module-typed parameter's Module type names ([docs/modules.md,
"Runs"](../../../docs/modules.md#runs)). Each run binds the parameter to its argument, and refuses a
run that passes none, so the linked program holds no `Abstract`.

In a module's check tree it stands for any parameter, or for a member a parameter's Module type
names ([docs/modules.md, "Checking a module on its
own"](../../../docs/modules.md#checking-a-module-on-its-own)). Inference gives it a fresh type, so
the `let` that binds it states its type: an exact annotation binds it at the annotation, and with
none its uses settle it. Under a polymorphic annotation it is generalized as a function definition
is, and each use's copy takes that use's instance. Inference is the last pass a check tree reaches,
so every pass after inference has an unreachable arm for an `Abstract`.

### `Cast` — explicit refinement acquisition

`Cast { value, target }` attaches a refinement to a function's domain. Lowering constructs it for
loop guards and `groupby`, and `ccl/comprehension.rs` for comprehension filters. The emitted target
has the shape `{𝐷 | 𝑝} ⤇ 𝑉`, often with holes for 𝐷 and 𝑉.
The resolved type is written to the wrapping
expression's `ty`. Keeping `target` in the node lets type and predicate walks find it without
treating a call annotation as a hidden operand.

`emit_cast` decomposes the value as a function and rebuilds it with the target's domain
refinements and function kind. The result restricts where the function is used; it does not
establish that an arbitrary scalar satisfies a new predicate. An `Int` to `{𝑥: Int | 𝑝(𝑥)}`
conversion is a value-level narrowing and is outside this rule. The current implementation
honors function-domain refinements, not a general conversion to every supertype. It constructs
the refined-domain function instead of demanding `value <: target`: the refinement relation does
not admit `unrefined <: refined`, and a data-function domain is invariant, so function variance
does not supply that edge either. Nested domain refinements compose in the rebuilt domain.
Planning uses the refinement for `Restrict`, while operator conversion discards the `Cast` wrapper
after the restriction is planned. See
[dependent refinements](type-inference.md#45-dependent-refinements-via-pi-types) and
[optimization](optimization.md).

### `Case` only — no `IfThenElse`

`Case { scrutinee, branches }` represents `if`/`elif`/`else`, conditional expressions, and
variant matches. Each ordered `Branch` has an optional tag `pattern`, a Boolean `guard`, and a
`body`; the first matching pattern with a true guard wins. `if` and `elif` lower with no
scrutinee or patterns. An else arm has a true guard. A variant match supplies the scrutinee and
per-tag payload binders; a branch without a pattern is its default arm. A pattern-only branch
carries a literal true guard. See [variants and match](lowering.md#variants-and-match).

Inference constrains a pattern's payload binder from the matching scrutinee tag. With no default
arm, the match must cover the scrutinee's tags; a default arm permits other tags. Every guard must
have type `Bool`. Each body flows into one result type variable, so the result is the arms' join.
Different scalar types currently produce an incompatibility error. Data-collection arms at
different domains can coalesce to a dependent sum, while shared refinements can survive the join
(`infer::emit::emit_case`, `infer::solver::coalesce`).

### Other expression forms

The remaining nodes supply values or mark source structure for a later phase:

| Nodes | Contract |
|---|---|
| `Lit`, `Var`, `Builtin` | Literal, named reference, and compiler primitive reference. `Builtin` avoids magic variable spellings for combinators. |
| `BinOp`, `UnaryOp` | Typed scalar operations with expression operands. |
| `Tuple`, `Record`, `List` | Positional product, named product, and source list construction. Elements may be expressions. |
| `VariantCtor` | Tag and payload construction, dual to a `Case` pattern. |
| `NominalCtor` | A nominal type's constructor applied to its payload, typed by the declaration rather than as a variant ([nominal-types.md](nominal-types.md#constructors)). |
| `Method` | A method call's unresolved function, with a reference to each candidate, and the obligation that selects one once a call waits for its receiver's type; inference replaces it with the one its receiver's type names ([nominal-types.md](nominal-types.md#method-calls)). |
| `TraitFn` | A function read from an instance of a trait, the compiler's or a declared trait's, typed by the trait's signature at its operand types; coalescing replaces it with the function of the instance those types match, a term the compiler builds or a use of the binding a declared instance's `def` lowers to ([type-inference.md](type-inference.md#trait-functions)). |
| `DefGroup` | An `impl` or `instance` block's functions, which reach each other in any order; inference rewrites the group into the `Let`s that bind each after the functions it calls ([type-inference.md](type-inference.md#a-definition-group-is-emitted-in-the-order-its-references-need)). |
| `Proj` | First-class tuple or record projection; applying it to a value gives field access. |
| `Compose` | Function composition in application order, built by lowering and lambda elimination. |
| `ExprStmt` | Statement expression followed by its continuation. |
| `For`, `MutWrite`, `Begin` | Pre-phase loop, mutable write, and transaction-block structure; mutability phases consume them. A `Begin` is its body's value: `Unit` in statement position, the block's value on an assignment's right-hand side, and its outcome where an exception escapes it. |
| `Feed`, `Define`, `Defer` | Deferred-output write, definition, and placeholder; `channelize` resolves them. |
| `Error` | Recovery placeholder accompanied by lowering errors; compilation stops before inference. |

`Source` is specified under [source injection](#source-injection). `Transact`, `LetRec`,
`LetType`, and `Aggregate` have their own sections because their typing or phase ownership needs
more than a node description.

### `Copair` and `DisjointJoin` — two collection-combining operations, not one

`Copair` and `DisjointJoin` differ in result domain and definedness. Their types describe
different operations:

| Node | Input collections | Result domain | Definedness |
|---|---|---|---|
| `Copair` (`⊎`) | `𝐴 ⤇ 𝑉`, `𝐵 ⤇ 𝑉` | Tagged sum `𝐴 + 𝐵` | Tags keep all positions distinct. |
| `DisjointJoin` (`⊔`) | Partial maps on one 𝐷 | The same 𝐷 | Operand positions must be disjoint. |

`Copair` is the collection operation behind `a ++ b` and behind a channel fed from several sites.
`emit_copair` assigns each operand of a new copairing an anonymous `FieldKey::Index` tag in a
`Type::Variant` domain and joins their codomains. A channel's copairing tags each operand by its
feed's site ([sites.md](sites.md#channel-tags)), and `emit_copair` keeps the tags a recorded
copairing's type holds. Thus
`xs ++ xs` retains both copies of every row. `TypedExpr::copair` flattens nested value-form
copairings at construction; a let-bound operand can still contain its own tagged domain. The
point-free `Builtin::Copair` form may arise when lambda elimination lifts an inside-lambda
value-form copairing. A `++` over a lambda parameter currently fails at the post-elimination type
check, so this point-free fed form does not reach operator conversion through that route.

`DisjointJoin` joins partial collections over one domain without adding tags. `lambda_elim`
introduces it for `Case` fan-outs whose first-match arms partition the fed input. Inference
requires a shared domain; the type does not itself prove positional disjointness. Operator
conversion uses the flat merge that relies on that property. A copairing of the same arms would
instead create a positional variant domain, which would not have the domain expected by a
consumer of the original input. The node distinction records the operation at construction
rather than inferring it from whether conversion received a fed input.

Without a fed input, operator conversion builds a tagged union for `Copair` and a flat union for
`DisjointJoin`. With a fed input, it supports the disjoint join and rejects `Copair`: tagged
demultiplexing and re-tagging of a fed copairing is not implemented. An inline union-domained
generator beside another generator reaches this rejection. The let-bound spelling reaches runtime
and fails in union-key lookup instead. The respective tests are
`an_inline_union_generator_beside_a_second_generator` and
`a_let_bound_union_generator_beside_a_second_generator` in
`tests/it/compilation_pipeline/scalars_collections.rs`.

### `Realized` — a conditional collection's gated legs

`Realized { legs, staged }` is a conditional collection after planning realizes it, typed as the
sum `Σ (σ : 𝐾). σ ⤇ 𝑉` the conditional had. Each leg is the sum's body at one candidate, `𝑑 ⤇ 𝑉`
for some `𝑑 ∈ 𝐾`, with its domain refined by the leg's first-match gate; several legs may share a
candidate, and every candidate has at least one. The check after planning holds the legs to that
(`check_realized`); the gates' disjointness is assumed, and the flat merge checks it at run time.
Operator conversion merges the legs under the key bound `extent_of` gives the sum
(`UnionOperator::new_flat_over`), so the value is the leg holding rows, keyed by its own keys. It
is standing: no input feeds it.

`staged` is the conditional the node replaces, held as a type holds a term: term walks do not
reach it, and id enumeration does (`TypedExpr::walk_held_terms`). Normal form reads the node as
`staged`, so a consumer's type holding the conditional equals the type rebuilt over the realized
tree
([Predicates are compared by normal form](type-inference.md#predicates-are-compared-by-normal-form)).

It differs from a `DisjointJoin` in its typing and its runtime. A disjoint join's operands share
one domain and are merged where an input splits them; a realized conditional's legs are over
distinct candidates of a sum and are merged under the sum's bound. See
[Compiling a conditional collection](collections.md#compiling-a-conditional-collection).

### `Borrow` — a place argument

`Borrow(place)` denotes a call-duration borrow, written `&x`. Both `Borrow` and `MutWrite`
carry a `Place`, consisting of a `PlaceRoot`, its source occurrence, and a path of projections.
An empty path denotes the whole place. A binding root names a declaration without reading its
value. A reference root evaluates a Ref operand and reaches its cell's content. A field projection
carries its field key; a collection projection carries an index expression. The reference operand
and index expressions are its children, the operand first and the indices in path order. They are
unordered among themselves (`docs/chl-spec.md`, "Ordering within a statement").

`Type::as_place` classifies mutable and deferred places and exposes their ordinary read type.
`ParameterMode` records whether the parameter borrows. Inference checks projected writes and
loans along the path ([mutability.md](mutability.md#surface-marker-nodes-for-mutwrite-begin-feed)).
A cell loan has the ordinary mutable-place type of its selected content and does not carry its
commit domain. The root type supplies the typed read and the target for substitution.
Dependent application reads the selected value; the borrow marker is not a value term.

After inference, `check_places` refuses a borrow reaching a value parameter, an exclusive place
reached twice in one call (`exclusive_borrows`), two unordered parts of one statement sharing a
place one writes (`unordered_accesses`), and a function writing a captured induction variable
(`captured_induction_writes`). A borrowed parameter is an ordinary binder of its function, so a
function capturing it cannot outlive the call (`InferCtx::escaping_results`). Beta reduction
consumes the marker when substituting the lent place for the parameter. A substitution of a place
argument composes the actual path with every path from the formal, supplies pure projected reads
for value occurrences, and retargets root-level capabilities. No `Borrow` reaches channelization or
planning.

### The program's outputs are a trailing `Record`

A program's outputs are its sinks. A program that binds a sink ends in a `Record` of the
sink-bound names, appended by lowering at the tail of the root `Let*` chain so each output is in
scope of the bindings above it. The node is an ordinary `Record`, the one a record literal lowers
to.

The `cambra` executable compiles a program for its sinks (`ProgramOutput::Sinks`, the default in
every build). Lowering reads
the root as a module, a chain of statements ending in the unit, and the `Record` replaces that unit
(`append_outputs_at_tail`). The compile refuses a program whose root causes no `AffectWorld`
after inference (`InferError::NoOutput`, `docs/chl-spec.md`, "9.17 No trailing expressions"). Only
a contribution to a feed a sink binds causes `AffectWorld`, so every program that reaches
conversion binds a sink. Which conversion entry point runs is read off the sink registry, the same
fact lowering read when it decided to append a `Record` at all.

A test can compile a program for its value instead (`ProgramOutput::Value`, in test builds only),
which is its root's last statement. A program that binds no sink then has that one output, `main`,
and no `Record`. One that binds a sink takes the `Record` as the body of an `ExprStmt` whose
effect is the last statement, and `channelize` collapses that `ExprStmt` to its body
(`drop_expr_stmts`), so the value is dropped.

An output is an iteration site by the rule a product's components follow
(`planning::iterate`'s `mark_component_source`).

### `Transact` — the domain-parameterized recurrence carrier

`Transact { keys, writers, domain, parameter }` is the recurrence carrier for mutable accumulation
loops and transactions. It denotes a record whose fields are key histories, each of type `𝐷 ⤇ 𝑉`
over the shared sequencing domain 𝐷. A read of key `k` projects `__hist.k`. Each `TransactKey`
carries its initial value, the seed: what the key holds before the domain's first position. Each
`WriterSite` carries an iteration source, a point-free decision body, and read and write key lists.
Its decision is the record `{writes: {𝑘: …}, __to_<defer>*}`, each write and tap `` `fired(𝑣) `` or
`` `idle ``. The store's feedback and
scheduling belong to the compiled operator, while the node denotes the resulting history record.

`planning::plan_loops` constructs `Transact` from a recognized causal `LetRec` after lambda
elimination. An induction group has one writer with the accumulator footprint; a transaction group
can have multiple writers with separate read and write sets. Operator conversion selects the
position-driven induction store for a concrete iteration domain and the concurrent commit store for
a commit domain `Type::Txn(R)`. The node carries the domain so conversion can choose the engine
without reconstructing it from the writer expressions.

`parameter` is `None` for a top-level `Transact`, whose writers take the snapshot tuple alone. A
**nested** `Transact`, an inner loop's, sets it to the `(enclosing, position)` pair `lambda_elim`
merged the two loops' binders into, and is the top-level `Transact` lifted pointwise over that
parameter 𝑃: each writer's body takes `(𝑃, (snap…, item))`. Each `init` is `enclosing ⇒ 𝑉`, a
morphism of the enclosing position alone, so the inner loop seeds from wherever the enclosing one
had got to, and an enclosing position whose inner loop runs no position has a seed all the same. The
source is curried instead, `enclosing ⤇ (domain ⤇ item)`, one collection per enclosing position. An
item that reads the pair, a group read at the inner loop's key, reads its halves there: the
enclosing value by the curried function's binder and the position by the collection's own key. A
writer's body then takes the dependent pair `(𝑝 : 𝑃) × (snap…, item)`, the item reading `𝑝.0`
and `𝑝.1`, and a body generic in the item's domain is instantiated at it. The
`Transact` then denotes one history record per enclosing position, `enclosing ⇒ {key: 𝐷 ⤇ 𝑉}`, and a
variable read is the morphism `__hist ≫ .key` of the enclosing parameter. The parameter is stated
rather than rebuilt from `enclosing` and `domain` because the pair carries refinements neither
component does. Operator conversion realizes it as one store per enclosing position (see
[*Induction stores as a changelog*](../../interpreter/design-operators.md#induction-stores-as-a-changelog-inductionstore-and-storedenseread)).
Symbolic rendering: `transact under 𝑃 (k = init, …) { … }`.

See [mutation loops](lowering.md#mutation-accumulation-loops)
and [loop planning](mutability.md#loop-planning-plan_loops-letrec-patterns--transact).

### `LetRec` — causal mutually recursive definition groups

`LetRec { bindings, body }` scopes every binder over every group definition and over `body`.
`mut_elim` and `transact_phase` turn mutable state into such groups; `channelize` also constructs
`Feed`-kind groups for assembled channels. A mutable history definition reads
strictly earlier positions through `get_prev_seq` or `get_prev_txn`; trailing reads use
`final_read`. Feed outputs can be carried through the group's decision record before
channelization gathers them. The symbolic form is
`letrec 𝑏₁ = 𝑒₁; …; 𝑏ₙ = 𝑒ₙ in body`.

`check_letrec_causal` rejects a cycle in the group's reference graph made entirely of
non-causal references. A guarded reference must occur in a previous-value accessor's history
slot; a reference in the accessor's position or default argument remains non-causal. The check
looks at value dependencies, including binder shadowing, rather than type-slot predicates.
`plan_loops` recognizes causal induction and transaction groups and produces `Transact`; it also
flattens acyclic channel groups into ordinary `Let`s. A raw `LetRec` reaching operator conversion
is unsupported. See [the history model](mutability.md#the-model-histories-and-causal-recursion)
and `ccl/letrec.rs`.

### `TypedExpr` — type slot on every node

Every expression is a `TypedExpr` with a `TypedExprNode`, a `ty` slot, an optional
`user_annotation`, and a `NodeId`. `TypedExpr::new` stamps a `Type::Hole`; inference replaces it
with a registered inference variable or a resolved type. `TypedBinding` carries a name, a `ty`
slot, and an optional source annotation. Inference checks annotations and clears both expression
and binder `user_annotation` slots before downstream passes. No persistent `declared` field exists;
the binder's resolved `ty` is the type at which references are bound. See
[the binder slot](type-inference.md#the-binder-slot-and-why-annotations-do-not-outlive-inference).

`NodeId` tracks provenance, not expression equality: `TypedExpr` comparison ignores it. `duplicate`
freshens node identities, while `clone_preserving_ids` and `preserve` carry an existing identity
through a rebuild (`Duplicate`, `src/ccl/expr.rs`). A substitution's in-place replacement keeps the
occurrence root and copies the replacement's interior as the substitution's `Ids` states. Passes
that rebuild nodes must decide which identities survive so the lowering projection can still
attribute diagnostics; see
[provenance](provenance.md).

### Type vocabulary

`Type` contains both durable value types and temporary inference or phase markers. The main
durable forms are:

| Form | Meaning |
|---|---|
| `Base`, `UIntRange` | Scalar types and dense finite index domains. |
| `Fun` | A function `𝐴 ⇒ 𝐵` or data collection `𝐴 ⤇ 𝐵`; an optional named binder scopes over the codomain. |
| `Tuple`, `Record` | Positional and named products. A record's field names are `Label`s. |
| `DepTuple` | A dependent tuple, each component's type reading the ones before it ([4.8](type-inference.md#48-dependent-tuples)). |
| `Variant` | Tagged sum; source tags use `FieldKey::Name`, while anonymous positional sums use `FieldKey::Index`. `Openness` distinguishes a complete tag set from an open requirement. |
| `Refinement` | A base type restricted by a nonempty set of predicates; construction flattens nested refinements. |
| `DataSource`, `Txn` | An external source's nominal domain and the transaction sequencing domain. |
| `Nominal` | An application of a `type` declaration to its type arguments ([nominal-types.md](nominal-types.md)). |
| `Poly`, `Param` | A polymorphic type over type parameters, and a parameter ([type-parameters.md](type-parameters.md)). |
| `WitnessRef` | Reference to a dependent-sum witness, inside the sum's own type; realization replaces it with the candidate a leg chose. |
| `WitnessProjection` | `σᵢ(𝑐)`, the `i`th witness of the sum the term `𝑐` holds: how a type outside the sum names it ([Projecting a sum's witness](collections.md#projecting-a-sums-witness)). |
| `FamilyApp` | A family parameter applied to terms, `𝐷₁(𝑘)` or `V(k)`: a type per value of the binders it is applied to ([Generalized types](type-parameters.md#generalized-types), [nominal-types.md, "Family parameters"](nominal-types.md#family-parameters)). |
| `Family` | `\𝑘: 𝐾 -> 𝑇`, a type for each value of its binders: a nominal type's argument at a family parameter ([nominal-types.md, "Family parameters"](nominal-types.md#family-parameters)). |

A `Label` (`src/ccl/label.rs`) is a record field label or a variant tag: a spelling and the module
it belongs to ([chl-spec.md, "9.12 Field labels and tags belong to a
module"](../../../docs/chl-spec.md#912-field-labels-and-tags-belong-to-a-module)). Record types
and terms, projections, variant constructors and patterns, and `FieldKey::Name` all hold one. The
root module's labels have no module path, and they share that namespace with the labels the
compiler builds for itself and with the tags of nominal types' constructors (`nominal::ctor_tag`),
`Option`'s `some` and `none` among them. A run's top-level mutable variable is labeled in its run
(`Name::field_key`). At run time, where records are keyed by strings, a label is its
`Label::runtime_key`: `name`, `module::name` for another module's label, and `@run::name` for a
run's, whose `Display` is `run::name`.

A data function can carry witness binders in its `FunKind`: for example, `Σ (𝐷 : [𝐷₀, 𝐷₁]). 𝐷 ⤇ 𝑉`
ranges over two possible collection domains. The witness reference survives inference and is
resolved by planning's realization step; it is not an inference placeholder. Outside the sum's own
type the witness is named through a term, `σᵢ(𝑐)`, and the collection is read as `unbox(𝑐)`. Its
binder range is a `TypeKind`, separate from the `Type::Variant` used for tagged values. The
positional `Variant` used by `Copair` is thus a data domain, while the Σ records a choice of domain
for one collection. See [type inference](type-inference.md) for witness subtyping and consumption.

### Transient types and inference slots

| Form | Created for | Resolution |
|---|---|---|
| `Hole` | Unrelated unknown slots created by lowering and constructors. | Inference replaces each slot; a survivor is an error. |
| `SharedHole(id)` | Lowering positions that must share one inferred type. | Annotation normalization maps equal ids to one inference variable. |
| `BoundedHole(𝑇)` | An annotation slot constrained below 𝑇. | Annotation normalization creates an inference variable with an upper bound. |
| `Infer(var)` | Solver variable with level and bounds. | Coalescing resolves it where required; strict typecheck rejects a survivor. |
| `History` | Place type of a mutable variable or feed over a domain. | Mutability phases or `channelize` erase it to a function type. |
| `ChanDom(name, level)` | Nominal domain of a defer channel. | `channelize` substitutes its assembled domain. |

`Hole` has no identity, while `SharedHole` links positions before inference. Neither is a value
type. `BoundedHole` is also an annotation obligation, not a union of all subtypes of its bound.
`Infer` may remain temporarily where a value has not been exercised; strict typecheck requires a
fully resolved tree before operator conversion. Lowering does not mint solver variables.

`History { function, history_kind }` denotes a place over the data function
`function : domain ⤇ value`. `Overwrite` is a mutable variable, rendered `Mut(value, domain)`:
ordinary reads yield its value, and its phase builds carry-forward histories. `Append` is a feed
channel, rendered `feed(domain ⤇ value)`: reads yield the whole collection, with no off-path
carry. The domain and value are invariant in the type relation. Lowering can construct histories
for declarations and parameters, and inference propagates them. `Type::feed`, `Type::mutable`,
`Type::history` and `Type::history_keyed` own construction, all through `Type::history_over`. Their
argument order is `(domain, value, kind)`, even though `Mut` displays the value first.

The function's binder names the position, and the value may read it: `Type::history_keyed` builds
`(𝑘 : domain) ⤇ value`, the type of a feed in a loop whose row at each position reads that position
([A history's value may depend on its position](type-inference.md#a-historys-value-may-depend-on-its-position)).
`ChanDom` is minted when inference types a
defer binding; its introduction level lets specialization freshen a channel introduced inside a
generalized definition while retaining a captured outer channel. See
[`Mut` as a type](mutability.md#mut-is-a-ccl-type) and
[`Feed` as a type](mutability.md#feed-is-a-ccl-type).

---

## Aggregation

### `Aggregate` — first-class aggregation node

`Aggregate { input, kind }` identifies a fold independently of a function name. CHL `sum(xs)`,
`max(xs)`, and `min(xs)` lower to this node. `OperatorSchemes::aggregate` supplies the whole
input-to-output type; `emit_aggregate` applies that scheme to the inferred input. A collection input
has data function type `𝐷 ⤇ 𝑉`. `Sum` requires `Int` elements and yields `Int`. `Max` and `Min`
yield the element type and also require `Orderable` of two elements. `Drain` consumes any element
type and yields `Unit`; `Sole` yields the element type and requires at most one input element at
runtime. Operator conversion dispatches by `AggregateKind`, without inspecting a call-site variable
name.

`AggregateKind` also defines the output extent, seed, fold, and partiality. `Sum`, `Max`, `Min`, and
`Drain` use total folds with an in-band identity. `Sole` has an `Option(𝐴)`-like accumulator:
empty is represented by an empty column, one element by a length-one column, and adding another
element faults. `is_partial` states that distinction, and `initial_accumulator` checks that the
seed representation agrees. The duplicate-key check for map construction uses this `Sole` law
(`ccl/aggregate.rs`).

---

## Source injection

`Source(name)` is a value reference to an externally registered data source. Lowering builds it
for a std module's source declaration (`std::http::serve`'s `_requests`), a std function that
acquires a source (`std::io::stdin::lines`), or a source call the host registers. Inference gives it
a data function type with a nominal `DataSource(name)` domain and the registered element type.
Operator conversion resolves that domain to the registered source extent and reader.

The node is `Source(name, paths)`. An empty `paths` reads each value whole. Each path is a list of
keys through nested tuples and records, and names one leaf of the value. One path makes the node's
type the data function from `DataSource(name)` to that leaf's type. Several make it the data
function to the tuple of the leaves' types, in the order of `paths`. Lowering and inference make
whole reads. [Projection pruning](optimization.md#projection-pruning) makes projected reads, after
the last `simplify`, with the paths sorted and none a prefix of another. Inference sees whole reads
only. The post-planning check derives the type of a projected read from the registered source type
(`projected_source_type`), requires it to be a subtype of the type the pass stamped, and raises
a missing-field error where a path steps through a key the type does not carry. Operator
conversion reads it with `MapResultWithSource::projecting`, which asks the source for the column
through `DataSourceDomainExtentImpl::get_fields`, which takes the same paths as field names. A
source overrides it to read the leaves alone; the default moves the leaves out of the result of
`get`.

`GlobalContext` coordinates the lowering, inference, and conversion registries. The lowering
registry makes names available while constructing the tree; `compile_program` registers sources
with inference and conversion after lowering has discovered them. The conversion registry
shares a materialized source extent across references to the same registered source. Sink
bindings remain outside the expression tree as described by the purity invariant.

## Readings

`Reading(kind)` is the body of a `@Builtin` std function whose value comes from outside the program,
`std::time::clock` or `std::random::next` (`docs/chl-spec.md`, "Inputs from outside the program").
Lowering supplies it as the function's body, chosen by the function's path, and refuses `@Builtin`
outside a std module's top level (`builtin_body`). Inference types it `Int` and records
`ObserveWorld`.

A reading has one value per position and call path. The call path is the call's site
([sites.md](sites.md)): its place, reached through each call of a function inlining copied it
through, outermost first (`Reading::site`). Its place is the `@Builtin` function's. Inlining extends
it at each call of a named function and of a function value a beta reduction substitutes
(`reached_through`, `substitute_function`), because each call is a call of its own. A copy of a data
value is the same evaluation, so every other pass copies the site with the term, and the copies
mutability elimination makes of one evaluation are one reading.

The position is the positions of the loops around the call, outermost first, and a loop's position
is its key. `ObserveWorld` elimination (`src/ccl/observe_world.rs`) makes it the reading's operand.
It runs at the end of inlining, once the loops around each reading are the loops around its
evaluation, and before a let-bound collection's definition is substituted where the collection is
read (`inline_list_element_reads`). A loop is a collection over its source's positions,
`λ 𝑟 → (𝑟 ▷ 𝑠) ▷ step`, and a `For` binds its `position`, so under the loops with positions
`𝑟₁ … 𝑟ₙ` a reading becomes `(𝑟₁, …, 𝑟ₙ) ▷ reading(std::time::clock)`. A loop's source is evaluated
outside the loop, so a reading in the source does not take the loop's position. A compute lambda is
not a loop: after inlining it stands where it is applied, and its body runs at the position of the
application. A reading under no loop keeps no operand and has the one position outside every loop.

After the rewrite a reading's value depends on its operand's value and its site alone, so every
later pass copies, moves and merges it as any term, and `lambda_elim` needs no rule of its own:
`reading(std::time::clock)` is a morphism like any builtin.

A comprehension's filter is a refinement of its loop's domain, whose element `__elem` is the loop's
position, so a reading in a filter takes `__elem` as its operand. One rewrite of the predicate
serves every type that carries it. A filter under another loop would also take that loop's position,
which would make the filtered domain's type depend on it. Inference gave no type that dependence,
so the elimination refuses such a filter as an internal error. A group's membership refinement
holds its key function under the loop over the groups, so a reading in a key function is refused
the same way.

A `For` body that reads its position reads it off the writer's item. Mutability elimination's
induction writer takes `(𝑟, 𝑟 ▷ iter)` as its item (`fold_induction_loop`), and the transaction
phase zips the position into a block's source (`build_zip_source`).

Equality of terms includes the site, so two calls are unequal terms and nothing that merges equal
terms makes them one call. `content_hash` hashes only the kind: a reload pairs readings by
where they sit in the tree, as it pairs any other leaf.

Operator conversion compiles `reading` to `Readings` over its operand, and a `Reading` with no
operand to `Readings` at the one position with no keys. Every `Readings` of one site reads one
`ReadingSource`, which holds the value taken the first time any of them asks for a position, keyed
by the position's components: a record's fields in order, and any other value itself. Copies of a
call agree at whichever rows each evaluates them. A reload keeps a call's readings where it keeps
the operator the `Readings` stands in, an unchanged binding, output or store
(`src/ccl/design/program-evolution.md`, "2. Keep the operator at a corresponding node"); a
rebuilt `Readings` reads a source of its own, which has taken none.

A copy may be evaluated under more loops than its call stands in: channelize evaluates a binding
fed under an inner loop at the inner loop's rows. A row's key path, read component by component,
then begins with the position's components, and `Readings` asserts it at every row. The source
drops a position once each reader's releases cover every key of its rows that begins with the
position's components (`Extensions`), so a position stays while any inner row extending it may
still be read.

## Primitives

`Builtin::Primitive(p)` is the body of a pure `@Builtin` std function, such as
`std::string::len` (`docs/chl-spec.md`, "9.16 The std root"). `crate::primitive` holds what each
primitive computes on one row's values (`primitive::row`) and the types it reads and answers, below
both CCL and the interpreter. Lowering chooses the primitive by the function's path
(`builtin_body`). The body applies the primitive to the one parameter, `𝑥 ▷ primitive(𝑝)`, or to the
tuple of the parameters, `(𝑥₁, …, 𝑥ₙ) ▷ primitive(𝑝)`, as the point-free `Builtin::BinOp` takes its
operands.

The declaration is the primitive's type. Lowering stamps the declared `𝐴 ⇒ 𝐵`, or
`(𝐴₁, …, 𝐴ₙ) ⇒ 𝐵`, on the node (`stamp_primitive`). Inference takes it as it takes any builtin's
stamped type, and types its predicates as a written annotation's. A refinement the declaration
writes is taken as given, so `len`'s `{Int | __elem >= 0}` is the type of every call's result.
Lowering refuses a declaration that leaves a parameter's type or the result type unwritten, and one
whose result type reads a parameter. It also refuses one whose parameter count, or whose types
under any refinement, differ from the implementation's (`Primitive::signature`): a base type for
each parameter, and a base type or std's `Option` of one for the result. That check supplies no
type.

Inlining copies the body to each call, and lambda elimination keeps the primitive point-free. At
every arity, operator conversion applies it as `FunctionDef::Primitive`, and the scalar-expression
compiler as `Instr::Prim`, with one operand per parameter. Both run one loop per primitive over
the operands' columns (`apply_primitive_views`), and answer the column the primitive's result type
shapes, a union for an `Option` ([design-operators.md, "Pointwise
functions"](../../interpreter/design-operators.md#pointwise-functions)).

The refinement encoding has no reading of a primitive's application (`smt.rs`, `Path::of`).
A predicate that still applies a primitive after constant folding proves nothing about the
application, including its declared result refinement.

The link-time constant evaluator reads a pure primitive as a constant function over its parameters.
It folds an application at constant values using the primitive's row implementation. An
application over a module's unresolved constant parameters remains a term until linking supplies
them. A primitive returning std's `Option` answers a nominal constructor term, identified by its
declaration, constructor and arguments. Capability checking applies to these calls as to ordinary
function calls.

## Exceptions

`Raise { value }` raises `value`, and `Try { body, handlers }` evaluates `body` and, where it
raises, the first handler whose type catches the exception (`docs/chl-spec.md`, "Exceptions").
Lowering builds them from `raise` and `try` (`lower_try`). Inference types a `Raise` by its context,
records `Raise(𝐸)` with `𝐸` the value's type, and decides catching by type
(`capabilities::Catch`). Both nodes live from lowering through inlining. `exceptions::eliminate` replaces
them right after inlining, where each `raise` stands in the tree it escapes through, and no later
phase meets either.

Inlining keeps every term that may raise. A binding whose definiens may raise stays bound rather
than being moved to its one use or dropped, because the exception is raised whether the value is
read or not. The definiens' capabilities say whether it may raise (`CapabilitySet::may_raise`).

Elimination writes an expression that may raise as its **outcome**, a value of
``{`__ok{𝑇} | `__raise𝑖{𝐸𝑖} …}``: `𝑇` is the expression's type, with one arm per exception type that
can reach the `try` around it, and each exception type takes one tag throughout the program. What
reads the value matches on the outcome. A statement after one that may raise, and an operand written
after one, sit in the `` `__ok `` arm, so they run only where nothing before them raised. A `try`
matches its body's outcome: an exception a clause catches runs that clause, and any other passes on
to the `try` around it.

- An `if` whose guard may raise splits at that guard,
  `{𝑔₁ → 𝐴₁; …; true → let 𝑐 = 𝑔ᵢ in {𝑐 → 𝐴ᵢ; …}}`, so the guard is evaluated only where the guards
  before it failed. `𝑎 and 𝑏` and `𝑎 or 𝑏` with a `𝑏` that may raise are the `if`s they denote.
- A loop whose body may raise carries the first exception out in a mutable variable of its own,
  `__loop : Mut(𝑆, 𝐷)` over the loop's positions `𝐷`, with `𝑆` the outcome of a `Unit`. An
  iteration runs where `__loop` holds `` `__ok ``, and one that raises writes its exception there.
  The history domain projects the source's witnesses through its value, as an ordinary mutation
  loop's domain does. A computed sum source is bound before the history declaration so those
  projections name one value. `__loop` is an accumulator, so it orders the loop's iterations.
  A loop that only feeds reaches elimination as the collection
  `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)`, since lowering chooses that form before inference says whether
  a call in the body raises; with a body that may raise it is
  eliminated as that loop, over the positions `𝑟` names.
- A comprehension whose elements may raise is the collection of its elements' outcomes, scanned in
  position order by such a loop. Its value where nothing raised is each outcome's `` `__ok ``
  payload. A filtered comprehension's outcomes keep the `Cast` that filters it, so a position the
  filter drops raises nothing. A comprehension over several generators, `nest ▷ uncurry(𝑛)`, is
  read as the collection of its positions, `λ 𝑘 → 𝑘 ▷ (nest ▷ uncurry(𝑛))`, and its outcome at a
  position is the nest's with each element replaced by its outcome, flattened the same way, so
  the scan runs over the flattened positions in order.
- A comprehension whose filter may raise evaluates the filter once per position, into a collection
  of its outcomes, `__filter`. A second collection reads `__filter` at each position and holds the
  element where the filter held, as `{ℎ → `__kept(𝑒); true → `__dropped(unit)}`, or raises the
  filter's exception. That collection is scanned as one whose elements may raise, so its first
  exception in position order escapes. The value reads each kept element from it, cast to where
  `__filter` holds, which replaces the filter in every type that carries it.
  `__filter` is bound as high as its free variables allow, so those types are in its scope. Where
  one is not, a lambda's type stating the domain in terms of its parameter, the filter's pure form
  replaces it instead: the filter with each exception read as `false`, which agrees with it
  wherever nothing raised, and which the cast evaluates a second time.
- An element or a filter may raise where its capabilities hold a `Raise`: inference has already
  removed from them each exception that a `try` in them catches. A node that holds a `raise` or a
  `try` is still walked, to find those to replace. A comprehension whose element and filter hold
  only `try`s that no exception escapes is eliminated in place, with no outcomes, no scan and no
  `__filter`. A filter's capabilities stay on its predicate, in the `cast`'s type, so they are
  read there. Elimination answers an outcome only where the input's capabilities hold a `Raise`,
  which a debug assertion checks at each `elim` that does not return a collection.
- A refinement predicate can hold a copy of a term that holds a `raise` or a `try`. Elimination
  replaces each such predicate with its pure form: the predicate with every `try` in it
  eliminated in place and each exception that escapes it read as `false`. The types inside a
  predicate's terms, such as a lambda parameter's type, take their pure form too. A predicate is
  an expression and cannot hold a statement. A predicate is read only where the program reached
  the value it describes, so nothing in its copy raised there. The pure form of a comprehension
  in a predicate whose elements may raise is therefore its collection of outcomes read at each
  position's `` `__ok ``, without the scan.
- A function an inlined call passes on stands in the tuple of the call's arguments,
  `(𝑓, 𝑥) ▷ .0`, and is applied where it stands (`ccl_utils::projected_element`).
- A match on an outcome whose producer ends in an `if` or a `match` with each branch ending in a
  different constructor moves into those branches, where each constructor selects its arm
  (`dispatch`). No value then passes through the sum, a collection included.
- A `Begin` keeps its node, and its body is eliminated in place: a `try` in it becomes paths of
  the transaction, as an `if`'s branches are, so a clause's writes and feeds commit as a branch's
  do. A `Begin` whose body may raise becomes the outcome of its body, with `commits_on` set to
  `` `__ok ``: the code after it matches the outcome, and the transaction commits the block's
  writes and sends its outputs only where the outcome is `` `__ok ``
  ([mutability.md](mutability.md#a-block-an-exception-escapes)).


### Symbolic parameter lists

A lambda binds a list as `λ (𝑥, 𝑦) → body`, or `λ () → body` for none. `args(𝑎, 𝑏)` passes
its arguments, and `args()` passes none. A tuple remains one argument. Inlining eliminates
parameter lists before later phases require single-parameter lambdas.
