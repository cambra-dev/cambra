# Optimization & compilation passes

After inference, the compiler rewrites typed CCL into an operator graph. `context.rs` runs
`inline`, transaction rewriting, `mut_elim`, refinement erasure, `channelize`, `lambda_elim`,
`planning::plan_loops`, and `planning::run`, in that order. Lambda
elimination runs `simplify` internally; planning also runs it before and after iteration-site
marking.
`interpreter/operator_conversion.rs` then converts the planned CCL to `TileOperator`s. The
transaction and mutation phases are described in [mutability.md](mutability.md); the AST is
described in [ir.md](ir.md).

---

## Inlining Pass (`ccl/inline.rs`)

`inline_compute_lambdas` runs on the typed CCL tree after inference and before transaction
rewriting, channelization, and lambda elimination. It visits `Let` bindings and performs three
rewrites: it removes safe variable aliases, expands eligible function bindings at their uses,
then relocates bindings read in list elements. Expanding a call while its source lambda is still
present lets the pass substitute
the actual argument into the function body. This is required for supported calls to scalar and
collection-producing UDFs, not merely a performance optimization. A surviving scalar-domain
function binding would need iteration over a non-enumerable extent. A surviving nested lambda
can instead produce `curry` over a lambda body, for which operator conversion has no general arm.
Beta-reducing the user-argument lambda avoids those forms before lambda elimination. A function
passed around without a call is still substituted as a value; substitution alone does not
beta-reduce it.

### Alias inlining

For `let y = x in body`, the pass can replace free uses of `y` with `x` and remove the `Let`,
regardless of whether `x` denotes a scalar, function, or collection. The replacement is
conditional. The pass skips the alias shortcut if its whole-body check finds a rebinding of `x`
by a `Let`, lambda parameter, `LetRec` binder, or loop target. It also skips the alias shortcut if
the body contains a mutable write to `x`. Substitution across such a write could turn a read of
the value captured at `y`'s binding site into a read of the later value. These checks are
conservative: a matching rebind or write can block alias removal even if no particular use would
be affected. The binding remains eligible for the function-inlining check that follows. Removing
an alias here also keeps lambda elimination from lifting that alias into a `const(x)` wrapper.

Alias substitution revisits the resulting body. A substituted place can make a tuple literal
projectable after the first visit, so returning the substituted tree alone would leave the same
place unresolved when reached through an A-normalization alias.

At equal types, alias collapse renames the binder, so each occurrence keeps its type. A Feed's
row type can describe a binder inside the continuation, and copying that type into the
continuation as a term replacement would capture it. A binding at a different type is substituted
as a term.

### Function binding eligibility

The second rewrite checks the type of the bound expression. It expands a `Type::Fun` binding
unless its `FunKind` is `Data`; a non-function binding remains in place. The function's domain is
not the criterion. A function accepting a collection, a scalar-domain UDF, a tuple-argument UDF,
and a curried function can all qualify. A `Data` function represents a collection, including one
over a finite index domain, and remains bound. Alias removal has precedence, so a plain `Var`
binding can disappear even when its type is `Data`.

An opaque binding named in a type remains bound: its name denotes a value without exposing its
definition, so substituting only its term uses would leave the type referring to a removed binder.

### Collection sharing

Keeping a collection binding preserves a sharing point. Operator conversion compiles a surviving
`Let` bound expression into an operator behind `Memo` and gives uses branches from `FanOut`.
Substituting the collection at every use would instead give downstream compilation separate
copies of its expression, which may duplicate its work. Conversely, an expanded function body
appears at each use, trading that possible duplication for call-site specialization. The pass
has no use-count or cost test; its type-kind rule makes this decision uniformly. A collection
substitution could sometimes enable fusion with its consumer, but this pass does not make that
tradeoff. These restrictions describe function-binding expansion; the separate list-element
rewrite below can copy a bound value into a literal element. The type-level decision is described in
[Generalizing a collection is filter pushdown](type-inference.md#generalizing-a-collection-is-filter-pushdown).

### Substitution and beta-reduction

A curried call can retain a computed earlier argument in a sharing `Let` around the next lambda.
For a compute-function application, the named-call reducer continues beneath that binding and
keeps it around the remaining application. This preserves one computation of the argument and
exposes the next lambda to the existing beta-reduction rule. Collection applications keep their
bindings.

For an eligible binding, the pass substitutes the bound expression at free occurrences of its
name and removes the `Let`. At a call whose function position is that name, including a chain of
applications for a curried call, it reduces an application when the substituted function is a
lambda: the argument replaces the lambda parameter in its body. An argument that is a
computation, read more than once in the body, is bound instead, `let 𝑥′ = argument in body[𝑝 :=
𝑥′]` for a fresh `𝑥′` (`is_shared_computation`): a copy at each read computes it at each read,
and the copies compound across nested inlined calls, a function reading its parameter twice
inlined `𝑛` deep computing `2ⁿ` paths. A variable, a literal, a product former and a compute
function are still substituted, the former because its projections fold only where they meet it
and the compute function because it is inlined at its uses. If the substituted function is not
a lambda, the application remains. Substitution respects binders that shadow the function
name and also visits refinement predicates stored in type slots, where a use may otherwise be
missed by the ordinary expression walk.

An anonymous application is left for later passes: lambda elimination's rules read its shape,
and a group-by's partition applied to its key is recognized as a lambda of its own.

Beta reduction consumes a `Borrow` argument before substituting its place into a named
parameter. Value arguments retain their source-position reads: a later explicit mutable borrow
blocks inlining a read binding across that call. Deferred borrows do not impose that ordering.

Beta-reduction has a further condition for a refined outer parameter: the argument's type must
entail the parameter's refinements. The pass asserts when it cannot establish that condition,
since dropping the parameter without preserving its precondition would be unsound. The query runs
under the binders enclosing the call, a transparent `let` at its definition too
([The scope a query runs in](type-inference.md#the-scope-a-query-runs-in)): an argument naming a
binder, `__anf + 2` where `__anf = 1 + 3`, is decided by what the binder is. For
multi-argument UDFs lowered with a tuple parameter, substitution can leave
`Apply(Tuple(...), Proj(Index(i)))`. A tuple that holds a function or a feed's read is folded here
([Functions held in products](#functions-held-in-products)), and
`simplify::try_literal_tuple_projection` folds every other such shape later. Both folds read only a
bare literal, so beta-reduction floats the `Let` chain wrapping an argument out around the reduced
body: `(let 𝑥 = 𝑒 in 𝑣) ▷ (λ 𝑝 → body)` reduces to
`let 𝑥 = 𝑒 in body[𝑝 := 𝑣]`. A-normalization produces that chain whenever a call passes a
compound argument, as in ``ap(\x -> x * 10, `some(2))``. Substituting the whole chain at each
read of `𝑝` would leave a function component inside an unfolded tuple, which op-conversion
compiles as a tuple element with no input. Each floated binder is renamed fresh: a specialization
clone copies its definition's binders, so the body may bind the name the argument's chain does.
Finally, the pass revisits the reduced result, so newly exposed `Let` bindings can undergo the same
inlining checks.

### Moving a binding into a list element

`inline_list_element_reads` replaces each read of a `Let` binder inside a list element with
that binder's definiens, dropping the `Let` when no reader remains. A read anywhere inside the
element moves, since A-normalization names a former's components on the statement spine:
`[(a: 1 + 2)]` arrives as `let __anf = 1 + 2 in [(a: __anf)]`. An opaque binder named in a type
is left in place. A list literal's elements
are a value position: op-conversion compiles the whole literal to one table read at
graph-build time, so an element is sequenced against nothing and the move changes no
order. A definiens reading a mutable variable the body may write stays bound, because the
read would otherwise move past the write. Two mentions count as a write: a `MutWrite` to
that variable, and a place lent to a callee, whose body this pass has not expanded at
the binding it is rewriting.

The relocated definiens carries A-normalization's bindings for its own compound
sub-values, and `flatten_anf_bindings` substitutes each into its one use as the element is
placed. Without it, a nested constant reaches the element position as a `Let` chain around
the value former — ``[`a(`b(4))]`` as ``let __anf = `b(4) in `a(__anf)`` — and
op-conversion reads only the constant formers there (`expr_to_value`), so a program whose
element is a constant is rejected as a computation. The flattening is scoped to what moves,
to A-normalization's own binders, and to a binder read once; an element that is a
computation still reaches that rejection spelled as the computation it is.

A predicate carries its own copy of the `Let` chain riding the term, so both rewrites
descend into refinement predicates. Rewriting one copy alone leaves a node's type
describing a collection its value no longer is, which the `post-inline` check reports as a
domain mismatch.

### Functions held in products

A tuple or record that holds a function has no tile, because a tile carries values and not
functions. The inliner takes such a product apart until each function it holds sits in call
position, where it inlines as a let-bound one does. A product **holds a compute function** when
one of its components is a compute function or is itself a product holding one.

The same product rewrites separate Feed collection reads before channelization
(`holds_function_or_feed`). A component expression can carry a reference type while its
product's recorded type contains ordinary read values. Nested literals are inspected through
their component expressions too. Splitting keeps unrelated scalar fields independent of a
Feed's contents and keeps each computed component bound once.

Two rewrites do it:

- **A projection of a literal is folded.** `(𝑎₀, …, 𝑎ₙ).𝑖` becomes `𝑎ᵢ`, and likewise a record
  literal's field, when the literal holds a function or a feed's read
  (`fold_product_projection`). The literal is folded whichever component is read: folding only
  the function and feed components would leave `(f=𝑔, k=1).k` with `𝑔` inside it. This is how a function passed to a
  multi-argument function reaches its call, since the parameter is a component of the argument
  tuple.
- **A let-bound literal is split.** `let 𝑟 = (𝑘₀=𝑎₀, …) in body` becomes one `let` per component,
  with each `𝑟.𝑘ᵢ` in the body replaced by that component's binder (`split_product_let`). A
  function component then inlines, and a collection component stays bound once, so nothing is
  recomputed per use. The split applies only when every use of `𝑟` is a projection. A whole use,
  such as `𝑟` placed in a list, leaves the binding as it is.

A lambda that reaches call position through a fold, as in `use(\x -> x + 1, 1)`, is beta-reduced
there (`beta_reduce_folded_call`). A lambda written in call position is not this case: lowering
binds it first (`lower::exprs::lower_expression_call`), so it inlines as a let-bound lambda, and an
anonymous `Apply(arg, Lambda)` that no fold produced is left for `lambda_elim`.

After inlining, the function of every call to a compute function is a lambda, a projection or a
builtin. Any other function was chosen from run-time data: a conditional over functions, a field
of a product chosen by one, or an element of a collection of functions. `check_calls_resolved`
refuses such a call, at the call's span, before the transactional slice runs. A function that no
call consumes, such as a program's result, has no tile either, and compilation fails in planning
or at operator conversion.

### Limitations

- **Unapplied or partially applied compute functions:** An unapplied nested lambda can leave a
  `curry` over a lambda body, which operator conversion cannot compile. A partial application such
  as `add(1)` can eliminate that combinator but still leave a compute-function result: debug
  planning rejects it at the data-site assertion, while a build without that assertion attempts
  to iterate its non-enumerable `Int` domain. Binding each application and ultimately consuming the
  result, `x = add(1)` followed by `x(2)`, lets inlining eliminate both parameter layers, and so
  does the chained spelling `add(1)(2)`.
  Curried data functions are different: grouping constructs them through `converse`, and the
  runtime represents them with nested `DataFunction` tilings.
- **Collection bindings:** A `Type::Fun` with `FunKind::Data` is not expanded by the function
  rewrite, regardless of its domain. A safe plain-variable alias can still be removed by the
  earlier alias rewrite. A surviving `Let` compiles through `Memo` and `FanOut`.
- **Body duplication:** An eligible function body is copied at each use in the CCL tree. The pass
  has no use-count or cost test.
- **Recursive UDFs**: unsupported (already noted in `operator_conversion.rs`).

---

## Refinement Erasure (`ccl/erase_refinements.rs`)

Refinement erasure runs after `mut_elim` and before `channelize`. It removes every refinement from
every type slot except inside a data function's domain, which is the extent planning and
op-conversion iterate. A data function lambda's parameter is bound at that domain and keeps its
refinements. Within a kept domain, the refinements on its components stay as well: join planning
reads a nested comprehension's guard off the component of the product domain that carries it. A
Σ's witness kinds stay, since each candidate is a data function's domain. A nominal type's
arguments stay whole, since the declaration may place one at a domain, as `Groups(K, V) = (k: K)
|=> V(k)` places `K`.

Every type check from this phase through planning runs in `infer::CheckMode::RefinementBlind`,
which selects `Derivation::RefinementBlind` for the constraint walk. That walk compares refinements
only inside the domain edge of two data functions, and inside the kind premise between their Σ
binders. Everywhere else it relates a refined type by its base, and a `UInt` or a range by the
`UInt` a range `0..𝑛` refines. A proven lookup's key, erased to `UInt`, meets its list's domain
`0..𝑛` this way. Each check entry point takes the mode as a parameter, and the pipeline
(`ccl/context.rs`) passes it at every boundary. `planning::run` takes it too, and its
`FragmentChecker` checks every term a rewrite builds in it. A rewrite's term stands inside the
program and can read binders around it, as a group-by key reads a collection bound before it. The
fragment check puts every name read free in its term or type slots in the telescope
(`check_fragment`). This checks the fragment's typing under its outer binders; it does
not supply facts about their values or verify the fragment's placement in the program. The closed
post-planning check verifies placement: a name that escaped its binder into a type trips
`enforce_bound_scope`, and `assert_well_scoped` audits it in debug builds.

Proven lookup keeps its option extraction through refinement erasure. The earlier type check
establishes membership, and the runtime projects the same `some` payload that checked lookup
supplies. See [The checked lookup's refinement](collections.md#the-checked-lookups-refinement).

---

## Lambda Elimination (`ccl/lambda_elim.rs`)

`lambda_elim::run` removes term-level `Lambda` nodes from the channelized, typed tree. It
translates the body of each outermost lambda once, against an environment of the names in scope
([Elimination against an environment](#elimination-against-an-environment)), then simplifies the
result to a fixed point. The rules use the Cartesian closed category structure described in
[operational lowering](/docs/operational-semantics/lowering.md). Refinement predicates in type
slots remain pointful until planning compiles them.

### Output nodes introduced

The pass represents composition with `TypedExprNode::Compose`, and projections with
`TypedExprNode::Proj`. It rewrites non-composition binary operations to an application of
`Builtin::BinOp(op)` to a tuple, and unary operations to an application of `Builtin::Neg` or
`Builtin::NotFn`. These rewrites apply both inside and outside lambdas.

| Source expression | Point-free CCL shape |
|---|---|
| `𝑓 ≫ 𝑔` | `Compose([𝑓, 𝑔])` |
| `.0`, `.field` | `Proj(Index(0))`, `Proj(Field("field"))` |
| `𝑎 + 𝑏` | `(𝑎, 𝑏) ▷ add` (`Apply(Tuple([𝑎, 𝑏]), Builtin(BinOp(Add)))`) |
| `-𝑎`, `not 𝑎` | `𝑎 ▷ neg`, `𝑎 ▷ not_fn` |
| `λ 𝑥 → 𝑥` | `id` |
| `λ 𝑥 → 𝑐`, where `𝑐` reads no name the environment holds | `𝑐 ▷ const` |
| `λ 𝑥 → 𝑒 ▷ 𝑓` | `⟨λ𝑥→𝑒, λ𝑥→𝑓⟩ ≫ apply` |
| `λ 𝑥 → λ 𝑦 → 𝑒` | `𝑠 ≫ curry(𝑔)`, where `𝑠` selects what `λ 𝑦 → 𝑒` reads |

The eliminated function retains its inferred `FunKind`. If its result type refers to the
eliminated parameter, the point-free function type retains the binder as a dependent function.
`Builtin::Zip` pairs point-free functions: `⟨𝑓, 𝑔⟩` is
`Apply(Tuple([𝑓, 𝑔]), Builtin(Zip))`. Records of functions use the corresponding record-shaped
`Zip` application. There is no separate `Zip` AST node. `Builtin::Compose` is a first-class
composition function; it differs from the `TypedExprNode::Compose` chain.

The other combinators introduced here include `Curry`, `Const`, `Apply`, `Map`, aggregation
builtins, and the point-free `Copair` form. `Builtin::Copair` appears as
`Apply(Tuple(arms), Builtin(Copair))` when a copair is lifted out of a lambda. A value-position
`TypedExprNode::Copair` remains a value-form node. Planning later introduces `Iterate`, `Restrict`,
`StrengthOver`, `CurryOver`, `Converse`, `Uncurry`, and the domain transformations used by join
plans; `simplify` introduces `StrengthOver` as well. Lambda elimination does not introduce iteration
sources.

### Elimination against an environment

Elimination translates a term against an **environment**: an input that the translation is a
morphism of, and, for each name in scope, a morphism of that input that reads the name. A name
translates to its read, so no rule substitutes into a term. The body of an outermost lambda
`λ 𝑥 → 𝑏` is translated over the input `𝑥`, with the environment `{𝑥 ↦ id}`. A term that reads no
name the environment holds translates to `𝑒′ ▷ const`, where `𝑒′` is the term with its own lambdas
eliminated.

A binder adds its name to the environment. Its read depends on the binder:

- A lambda's parameter, or a `case` arm's payload, is read by a path of projections.
- A `let` binder is read by the morphism that the `let` binds, a morphism of the same input
  ([`Let` inside a lambda](#let-inside-a-lambda)).
- A history `ℎ`, which a `letrec` binds, is a function of the input that the group is translated
  over. It is read as `𝑟 ≫ ℎ`, where `𝑟` reads that input: `id` in the group itself.

```text
λ x → let a = x.0 + 1 in λ y → a * y
  ⟹  let a = (.0, 1 ▷ const) ▷ zip ≫ add in a ≫ curry((.0, .1) ▷ zip ≫ mul)
```

The inner lambda reads `a` and not `x`, so its pair holds `a`'s value beside `y`.

#### A closure captures what it reads

A lambda inside the term, `λ 𝑦 → 𝑏`, is a **closure**. Its **captures** are the names free in it
that the environment holds, `𝑧₁, …, 𝑧ₖ` in the order the environment binds them. A closure with no
captures is a constant. The nested-lambda rule translates any other closure to `𝑠 ≫ curry(𝑔)`.

One walk over the term before elimination records, for each binder of a lambda, a `let` or a
`match` arm, the names its scope reads free (`free_names::ScopeReads`). It builds each scope's
names from the scopes inside it, so it visits each node once. A closure's captures are the recorded
names of its binder that the environment holds. Elimination reaches each scope as the walk found
it, and a debug build checks each answer against a walk over the closure. A walk per closure would
visit the rest of a block at each statement that binds a collection, `𝑛²` nodes for `𝑛`
statements, because the environment still holds names that the rest never reads. A name that binds
two scopes with different reads has no record, and the captures of its closure come from a walk
over the closure (`free_names::among`).

Each capture has a **value**: the read of `𝑧ᵢ`, or for a history, the read of the input the
history is a function of. A value that is another capture's value followed by further steps is read
through that capture's value. The closure holds each value that extends no other once, as
`𝑣₁, …, 𝑣ₘ`:

- `𝑠` is `⟨𝑣₁, …, 𝑣ₘ⟩`, or `𝑣₁` where `𝑚 = 1`.
- `𝑔` is `𝑏` translated over the pair `(𝐶, 𝑌)`, where `𝐶` is the codomain of `𝑠` and `𝑌` is the
  type of `𝑦`. Its environment reads `𝑦` as `.1`. It reads `𝑧ᵢ` as `.0 ≫ .𝑗`, where `𝑣ⱼ` is the
  value `𝑧ᵢ`'s value extends, followed by the steps that extend it and, for a history, by `𝑧ᵢ`.
  Where `𝑚 = 1`, `.0` takes the place of `.0 ≫ .𝑗`.

The closure takes the **whole input** in three cases. It is then `curry(𝑔)`, and `𝑔`'s environment
reads each capture as `.0` followed by its read in the enclosing environment:

- `𝑠` is the identity: `id`, or `⟨.0, …, .𝑛-1⟩` over an input of `𝑛` components. A capture whose
  value is the input itself makes `𝑠` `id`, since every other value extends it.
- The type of some `𝑣ⱼ` is dependent, `(𝑝 : 𝐼) ⇒ 𝑇(𝑝)`. Its slot would also need the parts of the
  input that `𝑇` reads.
- The type of `𝑦` reads a capture
  ([Binding a value beside the input](#binding-a-value-beside-the-input)).

A history is captured as its input rather than as its value. Inside the group's definitions, the
history's value at the current input is the value being defined, so capturing that value would be
a read that is not causal ([The model: histories and causal
recursion](mutability.md#the-model-histories-and-causal-recursion)).

A `let` binder that a closure reads is captured by value. In a chain of `let`s, as a block of writes
lowers to, each continuation therefore takes the values that the rest of the chain reads, and not
every value bound before it.
`a_block_of_indexed_writes_compiles_to_a_program_linear_in_its_writes` pins the program's size.

#### Binding a value beside the input

Some constructs bind `𝑦` to a value that a morphism `𝑚` of the input computes, and translate a term
`𝑏` with `𝑦` in scope. Each translates to `⟨𝑠, 𝑚⟩ ≫ 𝑔`, with `𝑠` and `𝑔` as for the closure
`λ 𝑦 → 𝑏`. Two constructs take this form:

- a collection `let` that reads the environment ([`Let` inside a lambda](#let-inside-a-lambda)),
  with `𝑚` its translated definition;
- a `case` arm whose body reads both its payload and the environment, with `𝑚` the translated
  scrutinee followed by `variant_project(𝑐)`.

Where the type `𝑌` of `𝑦` reads a name the environment holds, the pair is the dependent tuple
`(𝑥 : 𝐼) × 𝑌(𝑥)` over the whole input `𝐼`, which the zip `⟨id, 𝑚⟩` states. A selection `𝑠` short
of the identity would pair `𝑥 ▷ 𝑠` with a value whose type reads `𝑥`, and `𝑔`'s domain could not
state that type over its first component. So the closure takes the whole input. The rule covers
the closure `λ 𝑦 → 𝑏` as well, whose application exponential beta rewrites to the same zip
([A precomposed curry](#a-precomposed-curry)).

#### Types read the input

A type that reads a name the environment holds reads the input in that name's place. Elimination
types each morphism it builds `(𝑝 : 𝐼) ⇒ 𝑇′`. Here `𝐼` is the input and `𝑝` its binder. `𝑇′` is the
term's type, with each name `𝑧` that the environment holds read as `𝑝 ▷ 𝑟`, where `𝑟` is the read
of `𝑧`. In an outermost lambda, `𝑝` is the lambda's parameter, whose read is `id`. Inside a closure,
`𝑝` is a fresh `__pair`.

The type of `𝑦` can carry a filter that reads a capture. The filter lifts onto the pair
([Lifting a filter onto the pair](type-inference.md#lifting-a-filter-onto-the-pair)), and reads
each capture at `__elem` as `𝑔`'s environment reads it at the pair. Where a refinement that stays
on `𝑦`'s type reads a capture, the closure takes the whole input `𝐼`, the pair is the dependent
tuple `(𝑐 : 𝐼) × 𝑌(𝑐)`, and the refinement reads `𝑐 ▷ 𝑟` in place of a capture whose read is `𝑟`
([Where a dependent tuple is born](type-inference.md#where-a-dependent-tuple-is-born)).

#### A precomposed curry

A closure that captures less than its whole input is a precomposed curry, `𝑠 ≫ curry(𝑔)`. It equals
`curry(⟨.0 ≫ 𝑠, .1⟩ ≫ 𝑔)`, and each rule of `simplify` that matches `curry(𝑔)` matches it with `𝑠`
in front:

- exponential beta, `⟨𝑎, 𝑠 ≫ curry(𝑔)⟩ ≫ apply ⟹ ⟨𝑠, 𝑎⟩ ≫ 𝑔`;
- a generator that reads the enclosing scope ([A generator over a sum composes with its
  source](#a-generator-over-a-sum-composes-with-its-source));
- `uncurry` ([`uncurry` of an eliminated nest](#uncurry-of-an-eliminated-nest)).

Elimination emits `𝑠 ≫ curry(𝑔)` rather than the equal `curry(⟨.0 ≫ 𝑠, .1⟩ ≫ 𝑔)`. The second form
puts `𝑠` inside `𝑔`, where zip distribution copies it into each arm that reads a capture.

Planning's recognizers of `curry(𝑔)` (`planning/correlated.rs`, `planning/groupby.rs`) rewrite the
`curry(𝑔)` node, and `𝑠` stays in front of the rewrite. A nested writer's decision head zips its
parameter with the snapshot slots, `⟨𝑠, ⟨slot₀, …⟩⟩`, where `𝑠` selects what the body reads. Loop
planning moves `𝑠` into the writer body as `⟨.0 ≫ 𝑠, .1⟩ ≫ body` (`split_induction_compose` in
`planning/loops.rs`).

### Conditional expressions and filters

A value-selecting `Case` inside a lambda becomes a `DisjointJoin` of arms. Each arm first
applies `filter_values` to the fed input using its first-match condition, then computes the
arm value. This keeps a partial operation in an arm from running at positions rejected by
that arm's guard. Each arm is typed as the eliminated lambda, binder included: the arm's value
is typed as the whole `Case`'s, which can read the lambda's parameter through another arm, as
a boxed arm over a group at the loop's key does. A scalar `Case` in value position uses a
one-element iteration domain: each arm lifts its value over that domain, restricts it by its
first-match condition, and the arms are unioned. `final_or_default` extracts the selected value.
Its fallback is the exhaustive final arm. A collection-valued `Case` remains for
conditional-collection planning.
For a scalar pattern match, the branch condition comes from the scrutinee's tag.

For a source followed by `λ x → Case { guard → action; true → unit }`, the `Compose` rule
attaches the guard as a refinement of the source domain and composes the eliminated action
after it. This recognition requires the two-branch `Case` at the lambda body's root. Planning
later materializes the refinement at an iteration site. A leading `Let` around the `Case`
does not match this filter rule and takes the general lambda-elimination path.

### A parameter only the type reads: the Pi-constant form

A lambda eliminates to the Pi-constant form `const(body) : (𝑥: 𝐷) ⇒ body.ty` when its parameter
occurs in `body.ty` and not in the body's value (`is_free_in_value`), and `body.ty` is not a data
function whose domain reads the parameter. A refinement on a collection's domain is a filter, which
determines which entries exist ([A refinement on a collection's domain is
data](type-inference.md#a-refinement-on-a-collections-domain-is-data)), so a parameter there varies
the body as one free in the value does. Neither shape that carries such a filter takes the
Pi-constant form:

- The body is a lambda whose binder's type reads the parameter, as in
  `λ r → λ i : {0..3 | 𝑝(r)} → 𝑒`. The nested-lambda rule lifts the refinement onto the pair it
  forms.
- A cast inside the body reads the parameter, under a node whose type does not, as in
  `λ r → cast(λ i → 𝑒, {0..3 | 𝑝(r)} ⤇ Int) ▷ sum : Int`. `lambda_elim` rewrites the cast to
  `λ i : {0..3 | 𝑝(r)} → 𝑒`, which reduces to the first shape.

A cast that is a lambda's whole body is not rewritten. Its type is `body.ty`, so the cast arm binds
the parameter there with a Pi, and `groupby`'s partition `λ k → cast(…)` keeps the shape planning's
group-by recognizer reads.

Pairing and currying can introduce a parameter for a point-free body that only the body's type
reads, and the same rule applies to it.

### `Let` inside a lambda

Inside a lambda, `let 𝑣 = 𝑑 in 𝑏` translates to `let 𝑣 = 𝑑′ in 𝑏′`. `𝑑′` is `𝑑` translated, and
`𝑏′` is `𝑏` translated with `𝑣` read as the bound morphism `𝑣`. Both are morphisms of the same
input, which operator conversion fans to the bound expression and the body. A `Let`'s type is
reclosed over its new definition if a refinement in the result refers to the binder. The `Let`
node contains `binding`, `bound_expr`, and `body`; it has no `bound_ty` field.

A collection `𝑑` that reads the environment is the exception. Bound by a `Let`, it would be a
collection-valued function of the input, read at each use by applying it, and operator conversion
has no operator for that. Elimination binds it beside the input instead, as data: `⟨𝑠, 𝑑′⟩ ≫ 𝑔`
([Binding a value beside the input](#binding-a-value-beside-the-input)).

### A generator over a sum composes with its source

A comprehension over a Σ-typed collection lowers to a lambda whose key ranges over the source's
witness, `λ k : σ → (k ▷ 𝑆) ▷ 𝑓`. The witness is a reference `σ` where the lambda is itself a sum,
and a projection `σ₁(𝑐)` where `𝑆` is the unboxed source `unbox(𝑐)`. Before elimination,
`compose_sum_generators` rewrites each such generator to `𝑆 ≫ 𝑓` when `k` is free in neither `𝑆` nor
`𝑓`. The composite takes its kind from `𝑆`, retaining its sum and using `𝑓`'s codomain. A filtered
generator is left to the cast-wrapped arm, since the filter's refinement reads the key. The one
exception is a filtered generator over its source's own domain ([A filtered generator over a group
composes with the group](#a-filtered-generator-over-a-group-composes-with-the-group)).

The rewrite keeps the witness out of the nested-lambda rule. That rule turns `λ 𝑥 → λ 𝑦 → body`
into `𝑠 ≫ curry(𝑔)` with `𝑔` over the pair `(𝐶, 𝑌)`. For a Σ-typed inner lambda, `𝑌` is `σ`. Its
binder sits on the inner lambda's type rather than on the pair, and the key's witness depends on
the pair's first component, which `Type` has no dependent pair to state. After the rewrite the
inner lambda is the element function `𝑓`, over the source's values, which carry no witness.

Where `𝑓` reads nothing from the enclosing scope, elimination leaves `⟨𝑆, 𝑓 ▷ const⟩ ≫ compose`.
`simplify` rewrites this to `𝑆 ≫ map(𝑓)`, or to `𝑆` for `id`. Where `𝑓`'s result reads its input, as
`unbox`'s keys read the sum it unboxes, `map(𝑓)` is typed by the element:
`(𝑐 : 𝐶) ⇒ ((𝑎 : 𝐷) ⤇ 𝐵(𝑎 ▷ 𝑐))` for `𝑓 : (𝑥 : 𝑋) ⇒ 𝐵(𝑥)`. Where `𝑓` reads the enclosing scope,
elimination leaves `⟨𝑆, 𝑠 ≫ curry(𝑔)⟩ ≫ compose` with `𝑔` over `(𝐶, 𝑉)`, which `simplify`
rewrites to `(𝑆, 𝑠) ▷ strength_over ≫ map(𝑔)`, and to `𝑆 ▷ strength_over ≫ map(𝑔)` where `𝑠` is
`id`. `(𝑆, 𝑠) ▷ strength_over` pairs each value of `𝑆` with the value of `𝑠`
([A strength pairs only what its body reads](#a-strength-pairs-only-what-its-body-reads)).
`strength_over : (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ 𝑉) ⇒ (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ (𝐴, 𝑉))` pairs each input with
each value of its own collection under that value's key, so the witness binds once, by the outer
sum, and no dependent pair is needed. An `𝑆` whose keys are a projection through its input,
`(𝑥 : 𝐴) ⇒ (σ(𝑥 ▷ 𝑝) ⤇ 𝑉)`, keeps its binder, and `map(𝑔)` reads the projection by it.
Operator conversion compiles `strength_over` to `Product::per_row_values_at`, which pairs each row
with the values of its own collection. Both rules are scoped to a generator's source
(`a_generator_source`), because planning's recurrence recognition reads a history through the
unrewritten form. A generator's source is a morphism to a sum, one ending in `unbox`, or a read
collection whose domain its scope narrows (below), followed by any `map`s a filter on the generator
leaves. A history over a projected domain has the type an unboxed source has, so the source is
recognized by its last morphism.

A generator over a group composes with the group the same way. Its key ranges over the group's
own domain, `{𝑖 | 𝑆[𝑖] ▷ 𝑘 == 𝑔}`, whose refinement reads the group's key `𝑔`. Composing a
generator with its source needs only that the key ranges over the source's own domain.
`compose_sum_generators` also composes such a generator where two more conditions hold:
- a refinement on that domain reads a binding outside it, as the group's key, or the list a
  let-bound filter reads (`ccl_utils::refinement_reads_its_scope`);
- the source is read, not built: a variable or a field of one.

`a_generator_source` admits the source it leaves, a read collection of that kind. The inner
comprehension of `[[sum([x + y for x in g]) for g in groupby(𝑆, 𝑘)] for y in 𝑌]` then pairs each
`(y, group)` with the group's values, `.1 ▷ strength_over`, rather than ranging over every row of
`𝑆` and finding the group's rows again by their key. Where a closed filter refines the domain, the
generator keeps the iterate-and-restrict site that elimination compiles. A collection the term
builds, as a filtered comprehension reading the enclosing value, keeps its correlated site.

A correlated inner comprehension over a collection every row reads is the same shape with that
collection constant: planning rewrites its `curry(𝑔)` to `const(𝐾) ▷ strength_over ≫ map(𝑔)`, where
`𝐾` is the collection the inner comprehension ranges over (`src/ccl/planning/correlated.rs`). A site
whose type is dependent stays one node, `(const(𝐾), 𝑔) ▷ curry_over`, since the chain has no
spelling for a domain narrowed by its input (`src/ccl/ops.rs`, `Builtin::CurryOver`).

#### A filtered generator over a group composes with the group

A filtered generator over a group, `[𝑓(x) for x in g if 𝑝(x)]`, lowers to a lambda under a cast to
the filtered domain: `cast(λ k → (k ▷ g) ▷ 𝑓, {𝐷 | __elem ▷ g ▷ 𝑝} ⤇ 𝑉)`.
`lambda_elim::split_filtered_generator` splits it into the filtered group and the element function:

```text
cast(λ k → (k ▷ g) ▷ f, {D | r} ⤇ V)   ⟹   cast(λ k → k ▷ g, {D | r} ⤇ W) ≫ f
```

`𝑊` is `g`'s value type. The split applies where `over_its_source` holds of the generator, as for
[an unfiltered generator over a group](#a-generator-over-a-sum-composes-with-its-source), and three
more conditions hold:
- each refinement reads `g` only at its own element, `__elem ▷ g ▷ 𝑞`, and the filter function `𝑞`
  reads no name besides the program's constants: names a `let` outside every lambda binds to a
  value that reads only constants;
- `g` reads the parameter of the innermost lambda around the generator;
- the element function reads a name that is not a constant and that `g` does not read, as `y` in
  `x + y`.

Under these conditions elimination leaves the filtered group a read of `g` followed by `id ▷ map`,
whose codomain carries the filter. `a_generator_source` admits a read followed by that `map`, so the
strength pairs each `(y, group)` with the values the filter keeps. Planning then materializes the
filter as `filter_values` under the `map` (`src/ccl/planning/per_group_filter.rs`).

Each other filtered generator keeps its correlated site. A filter reading a name that is not a
constant, as `x > y` in a comprehension over `y`, a `let` in a loop body, or a `let` in a `match`
arm that reads the arm's payload, would make the filtered group read the enclosing value, a
correlated site of its own. A filter that aggregates the group, as `x >= max(g)`, reads the whole
group rather than one value, and planning cannot materialize it as a filter on the values. A group
bound outside the innermost lambda, as `g` in
`[[sum([x + z for x in g if x > 2]) for z in 𝑍] for g in 𝐺]`, is paired with that lambda's
parameter, so its filtered group would be a correlated site too. A generator over a collection built
from the group, as `[z * 2 for z in g]`, is refused by the read-not-built condition. An element
reading only the group and the program's constants, as `sum(g)` in `[sum(g) for x in g if x > 2]`,
has no value for a strength to pair, and keeps the per-group filter that planning materializes
(`src/ccl/planning/per_group_filter.rs`).

#### A pair naming a sum's witness is refused

`lambda_elim::run` refuses a `curry` whose argument's type still names a witness free once
simplification has run: the nested-lambda rule reached a Σ-typed inner lambda that
`compose_sum_generators` did not rewrite.

### `uncurry` of an eliminated nest

Elimination turns each level of a two-generator comprehension
([ir.md, "Several generators"](ir.md#several-generators)) into the forms above, and `simplify`
rewrites `uncurry` of the result into a morphism of the pair `(𝑎, 𝑏)` (`try_uncurry_curried`):

- `curry(𝑔) ▷ uncurry ⟹ 𝑔`;
- `(𝑠 ≫ curry(𝑔)) ▷ uncurry ⟹ ⟨.0 ≫ 𝑠, .1⟩ ≫ 𝑔`;
- `(𝑠 ≫ ⟨𝑡 ▷ const, curry(𝑔)⟩ ≫ compose) ▷ uncurry ⟹ ⟨.0 ≫ 𝑠, .1 ≫ 𝑡⟩ ≫ 𝑔`, an inner level
  over a sum composed with its source;
- `(𝑠 ≫ 𝑐 ▷ const) ▷ uncurry ⟹ .1 ≫ 𝑐`, an inner collection that reads nothing of the outer
  element.

The last law drops `𝑠`, so the pairs are enumerated from the domain the type states. It does not
fire where a component's keys only a collection holds (`keys_only_in_the_data`): a witness
projection, which no extent enumerates, or a membership in a collection, whose keys a source
planning built enumerates and no type does once planning is done. Planning enumerates those pairs
through the unrewritten term.

At `𝑛 > 2` levels each law pairs the first two keys as above and leaves `uncurry(𝑛 − 1)` of the
rest over that pair beside the remaining keys:
`(𝑠 ≫ curry(𝑔)) ▷ uncurry(𝑛) ⟹ ⟨⟨.0 ≫ 𝑠, .1⟩, .2, …, .(𝑛−1)⟩ ≫ (𝑔 ▷ uncurry(𝑛 − 1))`, and the
constant inner collection `⟨.1, …, .(𝑛−1)⟩ ≫ (𝑐 ▷ uncurry(𝑛 − 1))`. Product beta and zip
distribution act on zips of any arity, which reduces the reshaping zip into the element.

Operator conversion compiles `uncurry(𝑛)` to `𝑛 − 1` binary `Uncurry` operators, each past the
first followed by `FlattenTupleDomain` at position 0, which splices the tuple already built open
beside the next level's key. Composed beneath the levels of an enclosing comprehension, the same
operators act at the innermost of them, each row's nest on its own (`Uncurry::new_at`,
`FlattenTupleDomain::new_at`).

### Zip distribution copies only atomic parts

`⟨𝑓₀, …, 𝑓ₙ⟩ ≫ ⟨𝑔, ℎ, …⟩ ⟹ ⟨⟨𝑓₀, …, 𝑓ₙ⟩ ≫ 𝑔, ⟨𝑓₀, …, 𝑓ₙ⟩ ≫ ℎ, …⟩` puts a copy of the left zip on
every arm, and product beta then selects, in each copy, the parts that arm reads. Point-free terms
have no sharing, so a copy of a subterm evaluates it once per copy; the rule may copy what is
atomic, and anything else only where product beta consumes every copy but one.

An atomic (`is_atomic`) term is a projection, a variable, a literal, a builtin that does not read a
whole collection, a chain, list or tuple of atomic terms, or the constant of an atomic term. It holds
no application, so a copy repeats only the calls the term names as steps: a builtin's on one row's
value, a function variable's, or a list's lookup. A builtin reads a whole collection
(`Builtin::reads_a_whole_collection`) when it iterates its argument, as an aggregate or a re-keying
does, when it is an iteration source, or when it is `insert`, which builds the updated collection
whole. A copy of such a step would repeat the read.
`copies_a_component` reads each arm of the right zip against the left zip as product beta and
const reduction will: an arm that projects into a zip reads one of its parts where product beta
drops the others, and reads the zip whole where it keeps them, as it does beside a part that
narrows the keys; a constant reads nothing where const reduction drops what precedes it; an arm
that does anything else reads what it reaches whole. The distribution is refused when a non-atomic
part is read by two arms, or by one arm beside another that reads a zip holding it. The zip then
stays where it is, its parts are evaluated once, and the arms project them.

`try_apply_zip` (`⟨𝑥, ⟨𝐹, 𝐺⟩ ≫ zip⟩ ≫ apply`) copies its argument `𝑥` into both legs, atomic or
not: it is one of the β-laws that return an application to first order, so it does not refuse, and
an `𝑥` that computes is evaluated once per leg.

Without the refusal a block of indexed writes doubles with every write. Each write reads the
collection it replaces twice, for its lookup and for its insert, and a copy for each read gives a
term of size 2ⁿ for 𝑛 writes, which the passes after it (planning, operator conversion) then
walk and type. `a_block_of_indexed_writes_does_not_double_the_program_per_write` pins the refusal.

---

## Planning (`ccl/planning/`)

Planning turns point-free CCL into explicit iteration and filter chains. `context.rs` first
calls `planning::plan_loops` to recognize causal `LetRec` groups as `Transact` nodes. Both
induction loops and transaction groups use this carrier; its domain selects the runtime
engine during operator conversion. `planning::run` then performs these rewrites in order:

1. Realize collection-valued conditionals.
2. Recognize pointful keyed-aggregate sources and rewrite them using `converse`.
3. Simplify point-free expressions before inserting iteration sources.
4. Fold closed scalar computations with `const_fold::fold_constants`.
5. Mark iteration sites, choosing a hash join where its predicate matches.
6. Compile remaining refinement predicates throughout the tree.
7. Insert `map(filter_values(𝑞))` for supported refinements on inner, per-group collections, and
   refuse a narrowing none materializes (`reject_unmaterialized_narrowings`).
8. Simplify the planned expression again.
9. Prune projections: push the leaves each source's chain reads into the source.

Constant folding evaluates supported operations through the runtime's `src/scalar_ops.rs` kernel
on one-element columns. Compile-time scalar evaluation limits new strings and integer magnitudes
to 64 KiB (`src/constant_eval.rs`). Multiplication and exponentiation check a lower bound on the
result before computing it and check its actual size afterward. Primitive evaluation checks repeat
and replacement lengths before allocating. Planning leaves a declined computation in place.
A link-time constant requires a value and reports whether the operation is undefined or exceeds
the result limit.

The second simplification removes identities and nested composition introduced by join
planning. Structural rules that could discard an iteration source guard themselves against
subtrees containing `iterate`. A planned `restrict` is protected because its upstream contains
`iterate`; the guard does not independently recognize `restrict`. Predicate compilation follows
the group-by and join recognizers because they inspect inference's pointful predicates.

### Conditional collections

A collection-valued guard `Case` carries a sum over its possible domains. For a witness with
finitely many named candidates, conditional planning restricts each arm by its first-match
condition and unions the arms. Exactly one arm contributes data. The result is a `Realized`
node typed as the source sum, each leg the sum's body at one candidate; it is introduced after
type inference. Every other witness is materialized: its
`box` stays standing, the value carries its own keys, and operator conversion bounds the domain
from the witness's kind. `box` is the identity at runtime, so a sum over one candidate compiles to
the operators its collection does. A `for` loop over a sum is refused by name, since its history
would name the witness outside its binder. See
[collections.md](collections.md#compiling-a-conditional-collection).

### Loop recognition

`plan_loops` recognizes the point-free causal form emitted by mutation and transaction
rewriting. It turns each supported `LetRec` group into a `let __hist = Transact { keys, writers,
domain } in body`, then rewrites history reads to that binding. Each writer has an iteration
source, a decision body, and read and write key sets. For transactions, the recognizer factors
the normalized decision at its snapshot reads and independent source inputs rather than requiring
the source to occupy a particular zip slot. See
[Loop planning](mutability.md#loop-planning-plan_loops-letrec-patterns--transact).
The recognized transaction writer's decision carries the entry keys its proposal validates
and updates. See [Map entry commits](mutability.md#map-entry-commits).
The transaction recognizer takes the commit domain from the guarded history bindings. Operator
conversion sends a commit domain `Txn(R)` to the commit engine and an induction domain to the
induction store. The transaction recognizer retains feed taps alongside writes in the history
record. Guard-free, acyclic
channel groups emitted by `channelize` instead flatten to dependency-ordered `Let` bindings.
An unrecognized causal group panics at compile time; there is no fallback recognition strategy.

### Hash Joins

At an iteration site with a refined tuple domain, `try_hash_join_rewrite` delegates to
`convert_loop_join` and `plan_loop_join`. The same planning path handles every arity of at least
two. `split_join_conditions` splits the pointful predicate's top-level `and` tree into equalities
and residual predicates; it does not extract join conditions from inside other Boolean forms.
Each equality side must depend on exactly one distinct tuple arm. `replace_tuple_project_with_id`
removes that arm's tuple projection to obtain its key function.

`spanning_tree_children` builds a breadth-first tree rooted at arm 0. A disconnected equality
graph makes the entire site fall back to loop iteration; it does not produce a partial hash join.
`build_join_plan` combines each child subtree with the accumulated probe side, choosing build and
probe order from that tree without a cost model. Every `JoinPlan::Loop` leaf represents one arm.
Each `JoinPlan::Hash` groups the build side by its key with `converse`, probes that group, and uses
`uncurry` and `map_domain` to restore the pair domain.

Additional equalities crossing a join become residual predicates. `collect_arms_used` identifies
the arms required by each other predicate, and `reindex_for_domain` adapts it to the selected
node's flat domain. Predicates run at the first node containing all their required arms;
single-arm predicates can be pushed to a leaf. A residual with no referenced arm currently hits
the `TODO support constant predicates in joins` assertion.

The domain must have exactly one refinement for this recognition path. With multiple refinements,
the attempted conversion retains the others around the base, which then fails `convert_loop_join`'s
bare-tuple match and leaves ordinary iteration and filtering.

`join_plan_to_expr` emits the tree as CCL. A leaf starts with `iterate`; a hash node uses
`converse`, `uncurry`, and `map_domain`. Nested joins may need `flatten_domain` to make
their tuple domain flat. `convert_loop_join` applies `permute_domain` when breadth-first
arm order differs from the source tuple order. A residual predicate applies `restrict`
to its leaf or joined stream. The join output thus has the same tuple order and filters
as the loop it replaces.

### Keyed Aggregates

`recognize_groupby_sites` matches the dependent-refinement source produced for a keyed
aggregate such as `sum(x) for x in groupby(xs, key_fn)`. The source describes a group
through a key equality on its element domain. The rewrite computes keys over the source,
groups them with `converse`, and maps the value function over each group. The group keeps
the key-dependent refined domain, so a later aggregate sees only its members. If the
pointful shape does not match, the site retains ordinary iteration and restriction.

### Iteration-Site Marking (`insert_iterate_markers`)

`insert_iterate_markers` visits positions that operator conversion compiles with no
upstream input. These include the program's collection-valued result, collection-valued
`Let` definitions, aggregate and grouping inputs, `Transact` writer sources, collection
merge operands, and function-typed fields in a value-position `Record`. `Zip` instead
fans an existing input to its tuple or record operands. For `final_or_default`, only its
stream operand needs iteration; the default is a scalar. A top-level `Let` is traversed
through its definition and body rather than prefixed with an iteration source. Its
definition is compiled even when the body never uses it.

`wrap_with_iterate` first checks whether a site already has an iteration source or an
operator that internalizes iteration. It then attempts the hash-join rewrite. Its default
source is `(true ▷ const) ▷ iterate` over the unrefined domain, followed by one applied
`p ▷ restrict` for each refinement in `application_order`, then the value-producing
body. An unrefined site has only the initial `iterate`. The type of `restrict` is a
function transformer: it narrows the upstream collection's domain and preserves its
values. Accordingly, `upstream ▷ (p ▷ restrict)` applies the transformer to the
upstream function; composing it as a morphism would have the wrong input type.

A `restrict`'s predicate is compiled at the site it filters. The refinement on the narrowed domain
states the predicate as compiled, and the `restrict` applies it planned
([Planning a lifted term](#planning-a-lifted-term)). The `restrict` lifts the predicate as the site
stated it before compilation, so the lifted term reaches planning's phases with its nested
refinements bare, as a term in the tree does: a group-by in a conditional's guard is recognized by
the partition's bare equation.

`Builtin::Iterate` requires no upstream input and compiles to `IterateExtent`. A
nontrivial predicate on that builtin adds a `Restrict` operator; the planner's default
source uses the trivial predicate, so each later refinement is represented by its own
applied `restrict`. `Builtin::Restrict` consumes its upstream input. Already marked
chains, collection-typed bound variables, and combinators that create iteration from
their arguments are not prefixed again. A bare sum witness has no iteration extent;
conditional planning must realize it or the unresolved case reaches a compile error.

The complete `is_iteration_bearing` skip cases are:

- Value-position `Tuple`, `Record`, `Copair`, and `DisjointJoin` nodes.
- A `Var` whose function kind is `Data`.
- An `Apply` headed by `Iterate`, `Restrict`, or `FilterValues`, or by a builtin whose
  `iterates_arg` property is true, including the domain-transforming combinators.
- An `Apply` whose function position is not a builtin, such as a projection, variable, or curried
  application; its conversion path rejects an additional upstream input.
- A `Let` whose bound value and body are both skip cases. Op-conversion feeds the `let`'s input to
  both sides.

Recognizing a `restrict`-led chain is necessary for repeated planning walks: its upstream already
has an iteration source, and another wrapper would stack a second one.

### Planning a lifted term

A refinement predicate is a term that planning reads in two ways. As the refinement a type
carries, it is compiled to point-free form and stays a statement: it holds no planning, and two
types stating one predicate compare equal. Where planning lifts it into the tree to run, it is a
term like any other.

Planning runs one list of phases, `PlanningPhase`: conditional realization, group-by recognition,
correlated filters, `simplify`, correlated pairing, constant folding, the iteration walk, predicate
compilation (`compile_refinement_predicates`), per-group filters, and a last `simplify`. The
program runs every phase (`run`). A term lifted into the tree during one of them runs, where it is
lifted, the phases the tree ran before it, since those phases do not rewrite inside a predicate
while the term sits in one; the tree runs every later phase on it. Whether the lifting phase also
runs at the lift depends on the order its walk rewrites in (`PlanningPhase::reaches_its_lifts`):

- A top-down phase rewrites a node and then descends into what it built, so its own walk reaches
  the term. Realization's gates, a group-by key, a correlated pair's filter, and a dependent
  tuple's key family are lifted this way, by realization, group-by recognition, correlated filters
  and correlated pairing.
- A bottom-up phase has walked a node's children before it builds there, so the term runs that
  phase at the lift. The iteration walk lifts a `restrict`'s predicate (`planned_restrict`) and a
  hash join's keys and residual predicates, and the per-group filter phase lifts a filter's value
  predicate.

So each phase runs once on a lifted term, and `plan_lifted(term, lifted_during, witnesses)` reads
the phases off `lifted_during`. The walk does not treat a lifted term's root as an iteration site:
a consumer applies the term per element. A hash join plans its keys and residual predicates once
the join is built: the join typechecks each piece as it builds it, against neighbours that state
their predicates bare, and a planned term states its own compiled. It plans them against a copy of
the witness decisions, kept only if the join is. Realization records which witnesses it realized
once for the whole program (`Witnesses`), because a lifted term names the witnesses of the tree it
came from.

Every lift point-frees its term through `eliminate_lifted`, which runs the passes between inference
and planning that skip a predicate. Refinement erasure removes the lifted term's value facts before
lambda elimination and retains the data-domain refinements that planning executes. The predicate
shape rule keeps mutable-variable forms out of a predicate (`debug_assert_predicate_shape`), but a
generator called in a filter or a key leaves its `defer` block there. For a term holding a `defer`,
`eliminate_lifted` first runs channelize, which turns the block into the loop feeding its channel.
After refinement erasure and lambda elimination, letrec recognition (`plan_loops`) reads that loop
as the collection it builds. Until a predicate is lifted, its
`defer` block is source form: channelize reports an error in it (`check_predicate_defers`) without
rewriting it, its residue check skips it, and the typecheck before planning checks it at
`Strictness::PreChannelize`. Planning compiles every predicate, so the check of planning's output,
`Strictness::Planned`, takes no predicate holding a `defer`.

A `restrict` applies its predicate planned and states it as compiled (`make_restrict_stating`). A
predicate that aggregates a correlated or filtered comprehension,
`if sum([z for z in zs if z > x]) > 1`, runs as the `strength_over` site and `iterate`/`restrict`
chain planning gives it anywhere else, and the refinement states the `cast` its source was written
as.

Realization reaches a conditional inside a refinement as it reaches any other, where it stands.
A filter whose predicate holds its own copy of a conditional source reads the realized copy, which
answers at each key as the source does (`a_filter_over_a_same_domain_conditional_is_applied` in
`tests/it/compilation_pipeline/comprehensions.rs`). A lifted term that applies a `++` at its
element rather than iterating it is refused (`refuse_a_union_applied_at_the_input`).

### Per-group value filters

`insert_per_group_filters` handles a refinement on the domain of a collection returned by a
function, where that refinement depends on the function's input collection. The ordinary
iteration walk sees the function's own domain and cannot materialize this inner one.
When each added predicate reads that input collection, planning converts the added
conditions into a value predicate 𝑞 and inserts one `map(filter_values(𝑞))` before the function.
A predicate reads the input by the function's binder: `[v for v in r.xs if v > 1]` over rows `r`
narrows `.xs ≫ map(id)`, whose `map` reads its input as its own binder. A spelling of the binder
that reads back to it counts (`ccl_utils::normal_form`): simplification leaves `(𝑔 ▷ ⟨id, 𝑓⟩).0`
where a pairing it removed stood. The value predicate does not read the input, since the filter
is handed the values alone. The function may head a chain, whose input comes from outside it, or
stand alone, a component of a `zip` that pairs a filtered comprehension with an aggregate of the
same row: the filter goes before it, in a chain built in its place for the second.
The operator filters each group's elements independently. `reject_unmaterialized_narrowings`
refuses a narrowing no per-group filter materializes, at every element of a chain and at a site
standing alone, since operator conversion would compile the site without its filter. A
`curry_over` site whose morphism begins with `filter_values`, a correlated filter on the pair,
performs its narrowing.

### Projection pruning

`projection_pruning::run` rewrites a chain `source(𝑆) ≫ 𝑓₀ ≫ …`, where `source(𝑆)` is read
whole, to `source(𝑆, [𝑝₁, …, 𝑝ₙ]) ≫ 𝑓₀′ ≫ …`. A path 𝑝ᵢ is the chain of projections through
nested tuples and records that reaches a leaf the head 𝑓₀ reads, such as `.1` or `.1 ≫ .0`.
For `sum([b.1 + b.2 + b.3 for b in source3()])`:

```text
source(source3) ≫ ((.1, .2) ▷ zip ≫ add, .3) ▷ zip ≫ add
source(source3, [1, 2, 3]) ≫ ((.0, .1) ▷ zip ≫ add, .2) ▷ zip ≫ add
```

The head reads the record through a projection, the leading projections of a composition, the
arguments of a zip, and the elements of a tuple or a record of functions. A constant and a
literal read nothing. Any other head may read the record whole, and the source stays whole.

The paths depend only on which leaves the head reads. They are sorted, so `b.2 - b.0` and
`b.0 + b.2` give the same `source(𝑆, [0, 2])`. No path lies inside another: where the head reads
`.1` whole and `.1 ≫ .0`, the source reads `[1]` and the longer read becomes `.𝑘 ≫ .0` on the leaf.
A path goes through tuples, records and dependent tuples only, and ends before a projection whose
type is dependent, so the step that crosses a variant, a collection or a box stays in the head.

The new head 𝑓₀′ takes the leaf (one path) or the tuple of leaves (several) as its input: each
path becomes the projection of its position, or `id` for one path. A head that is then the
identity on what the source yields is dropped: the projection itself, and the zip of `.0 … .𝑛−1`
in order. The reader fetches only the leaves ([`source(𝑆, paths)`](ir.md#source-injection)).
The pass follows the final `simplify` so every projection it sees is the planned one. No
`simplify` rule introduces a projected source, so every rewrite before the pass matches a
source read whole.

### A strength pairs only what its body reads

Projection pruning prunes a strength's paired value the way it prunes a source. It rewrites
`𝐹 ▷ strength_over ≫ 𝑏 ▷ map` to `(𝐹, 𝑝) ▷ strength_over ≫ 𝑏′ ▷ map`. The body `𝑏` takes a row
`(𝑥, 𝑣)`, and its reads of `𝑥` are the paths after a leading `.0`. They are collected from the
shapes a source's head is read through. A read of `𝑣`, `.1`, prunes nothing. The part `𝑝` is
the kept path, or the `zip` of the kept paths, as projections of the enclosing value. `𝑏′` reads
`.0`, or `.0 ≫ .𝑖`, in their place. The strength is natural in the value it pairs, so selecting `𝑝`
before pairing gives the same collection as selecting it in each row after pairing.

```text
.1 ▷ strength_over ≫ ((.1, .0 ≫ .0 ≫ .0) ▷ zip ≫ add) ▷ map
    ⟹  (.1, .0 ≫ .0) ▷ strength_over ≫ ((.1, .0) ▷ zip ≫ add) ▷ map
```

`Product::per_row_values_at` copies the paired value into each row it pairs. An enclosing value
holding the collection the strength iterates is copied once per value of that collection. A row
holding a collection cannot enter the scalar kernel, which reads only rows of plain values. With the
part, the rows hold only what the body reads. A body that reads `.0` whole, or reads nothing of it,
keeps its strength as it is. A correlated group's enclosing value is a dependent tuple,
`(key : 𝐾) × (g : …)`, so a path goes through a dependent tuple too, and ends before a projection
whose type is dependent.

---

## Compilation

`interpreter/operator_conversion.rs` converts planned CCL to tile-dataflow operators.
`Compose` passes each operator's output to the next. The conversion arms distinguish
expressions that consume an upstream stream from expressions that compile their own
input. Planning supplies `iterate` at the latter sites, so conversion does not infer
iteration from a refinement type. A surviving `Lambda` or `LetRec` violates the pass
boundary and is rejected.

| Planned CCL | Operator behavior |
|---|---|
| `f ≫ g` | Compile `f`, then feed its result to `g` |
| `id`, `map(g)` | Pass the input through; `map` compiles `g` with that input |
| `const(c)` | `MapResultToConst` on the input |
| `zip(f, g)` | Share input through `FanOut` and combine results with `Zip`, unless the enclosing chain is element-wise (see [Element-wise chains](#element-wise-chains)) |
| `zip((a: f, b: g))` | `zip_arms_named_at` selects `Zip` or `MakeRecord`, unless the enclosing chain is element-wise (see [Element-wise chains](#element-wise-chains)) |
| `.n`, `.field` | Project a tuple or record field |
| `add`, `neg`, and other scalar builtins | Apply the corresponding scalar operator |
| `primitive(𝑝)` | `MapResult` applying `FunctionDef::Primitive(𝑝)` to its argument, the value or the tuple of the values ([ir.md, "Primitives"](ir.md#primitives)) |
| `(true ▷ const) ▷ iterate` | `IterateExtent` over the declared domain |
| `p ▷ iterate`, nontrivial `p` | `IterateExtent` followed by `Restrict` |
| `upstream ▷ (p ▷ restrict)` | Filter the upstream with `Restrict` |
| `filter_values(p)`, `map(filter_values(p))` | Filter fed values or each inner collection |
| `copair`, `disjoint_join` | Combine collection arms through union operators |
| `List` | `MapResult` over an index stream |
| `Lit`, value-position `Tuple` or `Record` | `Constant` or `MakeRecord` |
| `Source(name)` | `MapResultWithSource` reads the registered source using the supplied upstream input |

### Collection equality

Equality on operands carrying collection levels converts to the existing `MapResult` binary
operation rather than a fused scalar program. Its kernel can decide a mismatch in a partial
tile, and withholds an undecided row. See
[Collection equality](../../interpreter/design-operators.md#collection-equality).

### Element-wise chains

`operator_conversion::fusable_prefix` reads each `Compose` chain at every position where an input
operator exists. `convert_lifted` reads the function a node lifts over its input's elements (`𝑓` in
`𝑓 ▷ map`) as a chain at the lifted level, of one element when it is not a `Compose`.
`fusable_prefix` takes the longest prefix that is a function of the input column built from `id`,
projections, closed constants (a literal, or a tuple, record or variant of them), binary and unary
scalar builtins, std primitives, `variant_wrap`, `zip`s of such chains, and `let`s whose definiens
and body are such chains, and reads of the variables they bind. It converts the prefix to
`MapResult(input, Constant(FunctionDef::Scalar(program)))` (`interpreter/scalar_expr/parse.rs`,
`fuse_prefix`). The program is a straight-line sequence of instructions over slots. Equal
instructions share a slot, so a value is computed once however many times the chain expresses it,
and a field path is read from the input as one slice. The arms of a `zip` in the prefix read the
same input, so the fused chain has no `Memo`, `FanOut`, `Zip` or intermediate pair. A `let` in the
prefix reads its definiens once, at the rows the `let` reads, and each read of its variable reads
that value whatever the variable is applied to. Conversion compiles an unfused `let` the same way:
it fans the input to the definiens and the body, and reads the variable off the bound operator. So
the wrap lowering puts around a function's result, `let __output = 𝑒 in __output`, reads as `𝑒`, and
a function call inlined into a chain fuses with it. An unfused `let` converts its definiens as a
chain, of one element when it is not a composition, so a definiens fuses even where its body does
not. A variable the prefix does not bind is read from an operator outside the program, so the prefix
ends before it. A prefix is taken only when it holds at least two operations: `id`, a composition, a
`let` and a variable count as none, a `zip` as two, and every other element as one. A `zip` alone
meets the count, so `(x, x)` and the one-field `(a=x)` fuse. A lone unary operation keeps its own
conversion, since it is one operator either way. A filter's predicate has no minimum
(`scalar_expr::fuse_predicate`). The `Filter` evaluates a fused predicate over its input's values,
so fusing even one operation removes the `Memo`, the `FanOut` and the predicate's second stream. A
read of a `Bool` in each element is the program of that one read. A comparison of two records, `==`
or `!=`, is read as one comparison per field both records carry, joined by `and` or `or`. Each
record is read from the input, a constant, or built by a `zip` in the prefix. Two variants built in
the prefix or held as constants compare their payloads when their tags agree, so the program builds
no union. Two variants of different tags differ at every row, and two `unit` values are equal at
every row, so those comparisons are decided while parsing. A decided field that cannot change the
join is left out, and one that can decides the whole comparison. A comparison decided as a whole, a
record against a non-record, a union read from the input, and an ordering of records or of variants
have no program, and the prefix ends before them.

A ``variant_wrap(`𝑐)`` or a variant constant yields a union column with the one arm `𝑐`, which holds
every row. An absent arm reads as an empty one, so the program builds no other arm. A union with an
arm that holds a collection is a union of tiles, not a column, so its wrap and its constants stay
operators. The union's extent comes from the node's codomain (`OpConversionContext::extent_of`),
since the payload names only its own arm. A ``variant_is(`𝑡)`` of a union read from the input is the
one operation that reads a union column: `Instr::Is` answers, row by row, whether the row carries
`𝑡`, from the rows its arm lists. A test of a union that the prefix built is decided while parsing,
since such a union holds one arm. No other operation reads a union column, so the prefix ends before
a `variant_project` outside a conditional, or a comparison that reads a union from the input. A
primitive answering an `Option` yields a union column with the arms `none` and `some`. It is the
prefix's result, a field or payload of a product or variant the prefix builds, or the input of a
conditional.

The prefix ends before the first element outside that set. An aggregate, a lookup, a store read,
a constant that is not closed, and a conditional whose arms are not proved to split the rows
([A conditional in an element-wise chain](#a-conditional-in-an-element-wise-chain)) stay operators.
Conversion also declines when the input is a bare product, whose fields are tiles, or when its
values at the current level hold a collection, since neither is a column. An input column of base values, records and unions is
taken. A chain over it reads base fields and copies union fields.

Of the prefixes the parse reads, conversion takes the longest that ends at an operation or at a
`zip`. A prefix that ends at a `zip` yields one column of records, `Tiling::Scalar` of a record
extent, with a field per arm: `_0`, `_1`, … for a tuple and the arm's name for a record. An arm
that is itself a `zip` is a column of records inside it. An arm that reads a record from the input,
or is a record constant, is the record column of its base fields, copied or repeated block by
block. A `Unit` field is a `Units` column, and a union field read from the input is copied. The
`Zip` path yields a record of tiles where the fused map yields a column of records, which is the
tiling `Tiling::from_extent` gives a record of base values. A projection reads either layout
(`selects_a_tile`). `Converse` inverts only a column. A `groupby` keyed by a product that fuses,
such as `(e.a, e.b)` or `(e, e)`, groups by the fused column. A key that keeps its `Zip`, such as
`(e.a, sum(xs))`, is a record of tiles, on which `Converse` panics.

`build_product` uses the node's extent to distinguish a record of tiles from a collection of
records. A record extent uses `MakeRecord`; a function extent uses `zip_arms_named_at`, which
pairs the components over their ambient iteration. `Transact` is intercepted at its enclosing `Let`
and compiled as a shared history store. End-to-end cases are in
`tests/it/compilation_pipeline/`.
See [Operator Conversion](../../interpreter/design-operators.md#operator-conversion-interpreteroperator_conversionrs)
for the operator-level contracts.

#### A conditional in an element-wise chain

A value `if` and a `match` reach conversion as a `DisjointJoin`, `𝑎₁ ⊔ … ⊔ 𝑎ₙ`, whose operands
are partial maps over the input's domain ([Conditional expressions and
filters](#conditional-expressions-and-filters)). When each operand is a gate followed by an
element-wise chain, and the gates split the rows, the join fuses into the enclosing program as one
`Case` instruction. It applies a `CaseFn`, whose arms each hold a gate and a body program
([Conditional programs](../../interpreter/design-operators.md#conditional-programs)). An operand
takes one of three forms:

- `(𝑔 ▷ filter_values) ≫ 𝑒`, where `𝑔` is an element-wise chain yielding `Bool`. The arm holds the
  rows where `𝑔` holds.
- ``𝑠 ≫ variant_project(`𝑐) ≫ 𝑒``, where `𝑠` is an element-wise chain yielding a union read from
  the input, or a union the program built before the conditional, as its input or a `let`
  variable's value. A primitive answering an `Option` builds a union, and so does a conditional
  whose arms construct one. The arm holds the rows whose value of `𝑠` carries `𝑐`, and `𝑒` reads
  the payload.
- ``(𝑓, 𝑠 ≫ variant_project(`𝑐)) ▷ zip ≫ 𝑒``, a `zip` of which exactly one item projects, such as
  ``(id, 𝑠 ≫ variant_project(`𝑐))``: the arm holds the same rows, and `𝑒` reads the pair of the
  other items and the payload.

The operands are parsed as chains of the enclosing program. Equal expressions share an identity
for gate proofs. Each arm's gate and result are then outlined into programs of their own.
An input path, or a computed column held by the value entering the conditional or by a `let`
variable in scope, becomes a capture.
All other computations used by an arm are copied into its program, including equal expressions
interned by a sibling. A payload path becomes the arm's payload field. Outlining discards the
temporary instructions and leaves the conditional's result in the enclosing program. A conditional
that builds a record or a union and passes a union read from the input through one arm is not
fused, since the copied column may carry fields its extent does not name.

The gates must split the rows: every row belongs to exactly one arm. Without that the join is not
element-wise, since a row in no arm leaves the output and a row in two arms is answered twice.

- `lambda_elim`'s first-match gates, `𝜋ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁` with a final guard of `true`
  (`synthesize_arm_predicate`), split the rows by construction. Each arm tests only its guard `𝑔ᵢ`
  on the rows no earlier arm took, and the last arm takes the rest.
- Other gates of the first form are proved by their truth values. Each gate is a formula of `and`,
  `or` and `not` over atoms, the `Bool` slots no such operation produces. Equal comparisons are one
  atom, because equal instructions share a slot. Every assignment of truth values to the atoms must
  make exactly one gate hold. The proof assigns one atom at a time and evaluates every gate on the
  partial assignment as true, false or undecided. A branch ends once every gate is decided, and the
  proof fails once two gates are true or every gate is false. It visits at most 4096 search nodes
  (`SPLIT_BUDGET`), a compile-time budget: a conditional whose proof needs more is not fused. Each
  arm then tests its whole gate.
- Gates of the second and third forms split the rows when they read one `𝑠`, name distinct tags,
  and name every tag of `𝑠`'s extent.
- A join that mixes the two kinds of gate is not fused.

A `𝑠` that a `variant_wrap` or a variant constant in the chain builds carries one known tag, so
the arm naming it holds every row and the others hold none: the join reads as that arm alone, and
the program builds no `Case`. Each arm's
result must have a column, as a prefix's result must, and the layout of the join's type. The
result's extent is the join node's codomain (`OpConversionContext::extent_of`), so arms that wrap
different tags yield one union column holding each arm's tag. A `DisjointJoin` counts as one
operation, and its arms' elements count as the elements of a chain do. A conditional inside an arm
is a `Case` inside that arm's body.

`[x // 2 if x > 0 else 0 - x for x in source1()]` plans to:

```
((id, 0 ▷ const) ▷ zip ≫ gt) ▷ filter_values ≫ (id, 2 ▷ const) ▷ zip ≫ floor_div
  ⊔ ((id, 0 ▷ const) ▷ zip ≫ gt ≫ not_fn) ▷ filter_values ≫ (0 ▷ const, id) ▷ zip ≫ sub
```

The second gate negates the first one's guard, so the gates have the first-match shape: the first
arm takes the rows where `x > 0`, and the second takes the rest. The join fuses to one map, and
`floor_div` runs only on rows where `x > 0`.

### `Let` nodes compile to a shared binding, not `Apply(Lambda)`

Operator conversion compiles the bound expression, places `Memo` behind a `FanOut`, and
binds that handle in a scope. Each `Var` use takes a branch. A binding aligned with the
surrounding iteration reads its branch directly; a free binding used under an input is
applied pointwise through `MapResult`. The `Let` arm can fan a surrounding input to both
the definition and body, as required by `Let` expressions produced inside lambda
elimination. The bound expression is compiled even if unused, so planning marks a
collection-valued definition as an iteration site. The binding's type must be resolved
before conversion.

A bound morphism must have the upstream input it requires. A bound `.0`, or a chain headed by one,
fails conversion when that input is absent; the binding can also hide a chain head from planning's
iteration-site recognizers. `simplify::try_let_morphism_inline` substitutes a function-typed
A-normalization binding used once into that use, exposing the chain to both passes. Before its
fixpoint, `simplify` rewrites every such binding in two walks over the tree
(`inline_read_once_temps`), so a chain of bindings costs no walk per binding.
