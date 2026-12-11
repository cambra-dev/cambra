# Cambra's Inference Algorithm

Cambra infers CCL types with directional subtype constraints. This document specifies constraint
emission, bound propagation, type materialization, and the handling of polymorphism and refinements.
The [glossary](#7-glossary) defines the terms used in the implementation.

---

## 1. Algorithm Overview

The solver follows Lionel Parreaux's *Simple Essence of Algebraic Subtyping* (ICFP 2020): it
records subtype constraints as bounds on inference variables, then materializes types according to
polarity. Cambra's implementation supports structural records and variants, refinements, and
use-site specialization.
The paper's principal-type result does not establish that every accepted Cambra expression has a
representable principal `ccl::Type`.[^1] Incompatible untagged alternatives are rejected here.

Constraint emission traverses the CCL AST, writes a `ccl::Type` on each node, and relates produced
types to expected types. The notation `constrain(lhs, rhs)` means `lhs <: rhs`; the code calls
`constrain_subtype`. The solver works on `ccl::Type` itself. An unknown is `Type::Infer` with
shared, mutable bounds, not a separate internal type language (`infer/emit.rs`,
`infer/solver/constrain.rs`).

### Bounds and constraint propagation

The inference solver represents an unknown type with `Type::Infer(Rc<InferVar>)`. The shared
`InferVar` lets every occurrence refer to the same unknown. It has an identity (`uid`), a level,
and mutable lower and upper bounds, along with other inference state (`src/ccl/infer_var.rs`). In
the explanation below, `constrain(lhs, rhs)` is shorthand for the directional subtype requirement
`lhs <: rhs`; the implementation entry point is `constrain_subtype`, whose recursive engine is
`constrain_go` (`src/ccl/infer/solver/constrain.rs`).

A bound records one side of a subtype fact. A lower bound `L` on an unknown `α` means `L <: α`; an
upper bound `U` means `α <: U`. For example, when a type is required to fit an expected type, the
solver checks the subtype relation between the produced type and that expectation. If the expected
type is an inference variable, the produced type can become one of its lower bounds. If the
produced type is a variable and the expectation is concrete, the expectation can become one of its
upper bounds.

For ordinary compatible-level cases, adding a bound also checks the bounds already recorded on
that variable, so the new relation is propagated transitively. With a variable on the left, the
solver adds the right-hand type as an upper bound and recursively checks each existing lower bound
against it. Those lower bounds must also be subtypes of the new upper bound. With a variable on
the right, the solver adds the left-hand type as a lower bound and recursively checks it against
each existing upper bound. The new lower bound must satisfy every upper-bound requirement already
on the variable. This describes the principal bound-propagation work; dependent substitutions,
refinements, and other solver behavior are outside this schematic account.

When both sides are variables at the same level, the left-variable arm takes precedence. For
`v <: w`, it records `w` as an upper bound of `v`, then checks `v`'s existing lower bounds against
`w`. It also records `v` in `w`'s incoming variable adjacency, distinct from `w`'s content bounds.
The source has already delivered the content to the receiver. A rendering reads the adjacency to
name parameters; compaction follows it for a recursive-type check. The graph stores variables,
not bounding types, and has no substitution. An expansion memo cannot answer a read under an
active adjacency cycle that was absent from the earlier expansion.

An edge under a substitution states a fact about an instance of `w`, so it stays on `v` alone.
Across levels, the deeper variable alone holds the content edge. A positive proxy carries
adjacency at its own level to the corresponding source proxies, without adding content bounds.
Lowering a receiving variable below an adjacent source drops that adjacency entry.
Different levels may also require extrusion before recording the edge
(`constrain_go` in `src/ccl/infer/solver/constrain.rs`).

Constraint-order independence is an intended property: applying the same constraint set in
different orders should either coalesce to equivalent variable types or reject in every order. The
particular constraint that reports failure may depend on order. The explicit bound updates and
later graph traversal are part of how the solver handles this property, but the algorithm
description alone does not establish it for all inputs.

Funkind variables are separate from ordinary type inference variables. When two
funkind variables meet, `constrain_fun_kind` records their relation on both variables and joins
their pin classes. Resolution reads the class
([Kind edges form pin classes](#kind-edges-form-pin-classes)), so a pin that arrives later or
through another related variable reaches every member.

The current kind information forms a lattice with `Unpinned` as bottom and `Conflict` as top.
`Compute` and `Data` are incomparable; `Data` is below `Plain` and each `Sum(n)`. `Plain` conflicts
with every `Sum(n)`, and sums with unequal arities conflict. Join is commutative, associative, and
idempotent (`KindPin::join` in `src/ccl/ty.rs`).

#### Constraint-order checks

The order-independence fuzz test compares a baseline with eight shuffled orders for each of 2,000
generated constraint sets by default; `CAMBRA_FUZZ_N` configures the set count. This is evidence
from coverage, not a proof for all inputs (`solving_is_independent_of_constraint_arrival_order` in
`tests/it/constraint_order_fuzz.rs`). A separate test,
`a_shared_kind_var_resolves_the_same_way_in_every_order`, checks all 24 permutations of one
four-constraint case, demonstrating delayed kind propagation for that case rather than proving
the general property.

### Positions and Polarity

A **position** is a type's location within another type. A function domain and codomain are
positions, as is each record or tuple field. Its **polarity** is determined by the path from the
outermost type, which starts positive:

- A function codomain preserves polarity; its domain reverses it.
- Record and tuple fields preserve polarity.

In `(𝐴 ⇒ 𝐵) ⇒ 𝐶`, the path to `𝐴` crosses two domains.
Its polarity is positive. Polarity follows the whole path through nested functions.

Bounds have a union or intersection interpretation, but `ccl::Type` has no general untagged union
or intersection constructor. Compaction merges compatible shapes at each position:

- At a positive occurrence, compaction reads the variable's lower bounds. Compatible record bounds
  retain their common fields; variant bounds retain the tags either value may carry.
- At a negative occurrence, it reads upper bounds. Compatible record requirements combine their
  fields; variant requirements retain only tags acceptable to both consumers.

These are the polarity-selected contributions, not the complete materialization rule. At an entered
negative position, compaction also reads lower bounds, even when upper bounds already supply a
shape. The resulting type accounts for both supplied values and consumer requirements. See
[Coalescing](#coalescing-from-bounds-to-types) for the distinction from shape recovery.

The solver stores bounds instead of constructing union or intersection nodes. `compact_type` merges
their structural contributions, and `coalesce_compact` reports an `IncompatibleBounds` error if a
position contains incompatible concrete shapes such as `Int` and `String` (see
[Coalescing](#coalescing-from-bounds-to-types)).

### Levels, Schemes, and Let-Polymorphism

Levels distinguish variables local to a generalized function from variables captured from its
surrounding scope. A `PolyScheme` freshens the former at each use and preserves the latter.

Larger level numbers denote deeper inference scopes. Emission enters one level deeper for every
`let` right-hand side and every `MutDecl` initializer, then restores the surrounding level before
checking the body. The decision to generalize a `let` follows emission of its right-hand side;
it does not control that level increment (`in_let_rhs` in `infer/context.rs`, `infer/emit.rs`).

- Every inference variable records the level it belongs to: where it was minted, or the level of
  the monomorphic binding that claims it
  ([A monomorphic binding's variables sit at its level](#a-monomorphic-bindings-variables-sit-at-its-level)).
  A `PolyScheme` stores the binding's cutoff level. Instantiation freshens variables above that cutoff and preserves
  variables at or below it (`infer/solver/scheme.rs`).[^2]
- Bound recording cannot place a deeper variable directly on a shallower variable's bounds.
  **Extrusion** makes a proxy at the shallower level and relates it to the original with a
  polarity-appropriate bound (`infer/solver/constrain.rs`). The level it compares counts each
  function type's funkind and capability variables (`type_level`), and each of those above
  the shallower level gets a proxy too.
- Every sort crosses levels by one rule (`proxy_of`, the `Proxied` trait). A proxy is a fresh
  variable at the shallower level, related to its original by an edge in each direction asked
  for: a positive proxy (`original <: proxy`) holds what flows into the original, a negative one
  (`proxy <: original`) what the original demands, an invariant position both. A sort says how
  its proxy is minted and what crossing the edge gives it: a type variable's proxy copies the
  bounds on that side, a funkind variable's the knowledge on that side, and a capability
  variable's takes what the edge pushes. One proxy stands for an original at a level in a
  direction while the scope that minted it is live, and a proxy for one direction is given the
  others it is asked for rather than another being minted (`solver/proxies.rs`). During emission a
  scope at a level is a `let`'s right-hand side, which closes when its variables are generalized
  at the binding; a later scope at that level is another, and a proxy minted inside a closed one
  stands in nowhere else. After emission every walk of the graph is a scope of its own, so a
  proxy one specialization's pin related carries nothing into another's.

For a schematic `let id = λ x → x`, if `x` has type `α` above the binding cutoff, separate uses
receive independent copies such as `β ⇒ β` and `γ ⇒ γ`. See
[Let-Polymorphism is Freshening (Instantiation)](#31-let-polymorphism-is-freshening-instantiation)
for the binding and specialization rules.

### Coalescing: From Bounds to Types

**Coalescing** resolves the bound graph into `ccl::Type` using
`compact_type` → `simplify_type` → `coalesce_compact`. These functions are defined in
`infer/solver/`; `infer/solve.rs` sequences them. For each variable, compaction first traverses
bounds on the side selected by polarity:

- Positive occurrences read lower bounds.
- Negative occurrences read upper bounds.

The opposite side has two roles. Shape recovery can supply a shape when the polarity-selected
bounds leave the entered position undetermined. Separately, a negative position merges lower-bound
information with its upper-bound requirements whether or not shape recovery is needed. Within an
invariant position, that merge also applies when the walk reaches the variable through a bound
chain. `compact_type_polarity_only` disables both opposite-side reads. See
[The collapse happens at the position](#the-collapse-happens-at-the-position) and
[Invariant positions](#an-invariant-position-reads-both-sides-however-the-walk-reached-it).

An unresolved position can remain `Type::Infer`; a structural collision is an error.
Generalized definitions are materialized through their use-site specialization clones, which lets
the output tree carry monomorphic types. See
[Pass 2: Coalesce and Write-back](#pass-2-coalesce-and-write-back).

### Example: Bounding and Typing

The Python-like functions below are schematic constraint examples, not runnable CCL source. They
show where bounds arise and which results Cambra can materialize.

#### Incompatible lower bounds

```python
def get_status(is_ready):
    if is_ready:
        return 200     # Type: Int
    else:
        return "Wait"  # Type: String
```

The condition requires `is_ready: Bool`. If both branches feed one result variable `α`, the branch
constraints give it lower bounds `Int` and `String`. The schematic algebraic result is
`Bool ⇒ (Int ⊔ String)`. Cambra's `ccl::Type` has no such untagged union. Materializing the
positive result position reports `IncompatibleBounds` (`infer/solver/coalesce.rs`). A tagged
`Variant` can carry alternatives with a discriminator (see
[Information Flow and Type Mapping](#4-information-flow-and-type-mapping)).

#### Compatible upper bounds

```python
def extract_info(user):
    name = capitalize(user.name)  # capitalize() requires a String
    age = math_add(user.age, 1)   # math_add() requires an Int
    return name
```

Suppose `capitalize` requires `String` and `math_add` requires `Int`. The field uses impose record
requirements on the parameter variable `β`: schematically,
`β.upper = [{name: String}, {age: Int}]`. The parameter is negative in the function type, so
compaction combines these compatible upper bounds into a record with both fields. The schematic
result is `{name: String, age: Int} ⇒ String`. Name-keyed fields materialize as `Type::Record`
(`infer/solver/coalesce.rs`).

#### A generalized identity function

```python
def identity(x):
    return x
```

The body gives `x` and the result the same variable `α`, yielding `α ⇒ α` before a call
constrains it. If bound as a qualifying `let`, this type becomes a `PolyScheme`. Each use receives
a fresh instance. Coalescing creates a specialization for each distinct use-site instantiation and
shares one when the specialization key matches (`infer/context.rs`, `infer/solve.rs`). Every
generalized definition, used or not, is also checked alone before its binding is removed (see
[Checking a definition alone](#checking-a-definition-alone)). A use whose type
remains unresolved can survive inference as `Type::Infer` and fail the strict post-inference check.
A `PolyScheme` holds a quantified `PolyType` (`infer/solver/scheme.rs`), as a written
`Type::Poly` does ([type-parameters.md](type-parameters.md)).

### Roadmap and Current Prototype Status

A `let` whose RHS is a `Lambda` generalizes when its type contains variables above the binding
level and its function kind is not `Data` (`should_generalize` in `infer/context.rs`), and so does
one whose RHS names a generalized binding
([A name of a generalized binding](#a-name-of-a-generalized-binding)). Each use
instantiates the scheme. During coalescing, `specialize_use` freshens a copy of the definition,
pins it against the use's live type, and coalesces the copy. A `SpecKey` identifies uses that can
share one specialization; the resolved type alone is not the key (see
[Keying a specialization](#keying-a-specialization)). A collection-valued binding is not
generalized (see
[Generalizing a collection is filter pushdown](#generalizing-a-collection-is-filter-pushdown)).

Exact `𝑥 : 𝑇` and bounded `𝑥 <: 𝑇` annotations apply to `let` and function parameters.
A bounded annotation becomes a fresh inference variable with an upper bound. The
`normalize_annotation` step erases the pre-inference `Type::BoundedHole` marker (see
[Annotation kinds: exact and bounded](#annotation-kinds-exact-and-bounded)).

Structural variants represent tagged alternatives, including named and positional sums. The
solver handles their subtype relations and pattern-match requirements (see
[Information Flow and Type Mapping](#4-information-flow-and-type-mapping)). Refinements also remain
on the lattice: structural predicate equality matches them, and `smt_sub` can discharge a remaining
entailment requirement within its supported fragment (see
[Semantic entailment as a fallback](#semantic-entailment-as-a-fallback)). A function type may carry
an optional Pi binder, allowing a result refinement to refer to its argument. Dependent
application discharges that binder; group-by lookup uses this mechanism (see
[Dependent refinements via Pi types](#45-dependent-refinements-via-pi-types)).

Trait obligations for operators are implemented. Operator signatures state requirements such as
`Addable` and `Orderable`. The inference solver narrows base-type candidate instances before
materialization; `Equatable` additionally handles tuple and record equality componentwise (see
[A product is answered off the table](#a-product-is-answered-off-the-table)). This is separate from
a general nominal-type system (`infer/schemes.rs`, `infer/solver/traits.rs`).

`ccl::Type` quantifies only a whole `let` annotation, `Type::Poly`
([type-parameters.md](type-parameters.md)); a polymorphic type inside another type is not
implemented, and the spec leaves it **[Open]**. The SMT fallback handles linear integer
arithmetic over supported `Int`/`Bool` predicate forms. Both inference and `inline` use `smt_sub`;
inlining uses it to check a refined parameter's precondition before beta-reduction. A predicate
it cannot encode falls back to the structural mismatch, and point-free predicates after
`lambda_elim` do not reach that fallback
(`infer/solver/smt.rs`, `infer/solver/constrain.rs`). These are limits of the implemented paths,
not additional inference passes.
Post-planning checks use structural predicate equality; supporting semantic entailment there
requires an SMT encoding for the point-free forms.

---

## 2. The Inference Pipeline

Inference emits constraints and materializes types while specializing generalized definitions.
These are the two passes described below.
Binder-slot resolution and specialization run inside the second pass, not as later repair passes.

The entry points are `infer` in `infer/api.rs` and `run` in `infer/mod.rs`. Their order is:

1. Normalize registered source types and emit constraints onto the expression tree.
2. Resolve the operand requirements accumulated during emission. This sweep runs before
   materialization, while generalized definitions and their variables remain available for blame.
3. Run `coalesce_pass`, including binder-slot resolution and specialization.
4. Check writable-reference discipline and [reference lifetimes](mutability.md#feed-is-a-ccl-type)
   on the specialized tree, before inlining erases parameter boundaries. If coalescing failed,
   these checks read the kind and capability variables still in the partial tree through the
   same solver.
5. In debug builds, check term-variable scope validity and the absence of free witnesses.
6. On success, clear expression and binder annotations. On failure, retain
   them for diagnostics.

Emission returns at its first error. Coalescing can accumulate multiple errors and returns before
the scope check if it finds any. The requirement sweep also has debug checks around it:
`verify_narrowing_is_complete` audits eager narrowing, and `seal_emission` marks the end of
definition-obligation narrowing. During the sweep, each variable minted by a base deposit must
be an unwatched suspension of an earlier variable, with no additional nonbase upper bounds.
See [Requirements are read together, once](#requirements-are-read-together-once).

### Pass 1: Constraint Emission

`emit_constraints` emits a lowered tree in its lexical environment. `validate_emission` takes a
checkpoint on the solver. The operand sweep starts from variables minted since the checkpoint
and follows their constraints. Capability checks and the watch audit start from records made
since the same checkpoint. The barrier check follows changes throughout the graph. The program's
initial checkpoint precedes all inference allocations.

`emit_node` in `infer/emit.rs` traverses the expression tree, emits constraints through
`InferCtx`, and stores the emitted type in each node's `expr.ty`. Annotation normalization
replaces holes with inference variables and retains refinement wrappers. The normalized solver
type is distinct from the original `user_annotation`, which remains available until successful
inference consumes it.

A stored `Type::Infer` refers to a shared `Rc<InferVar>`. Constraints added later are therefore
visible through types already stored on other nodes. The AST slots refer to the live bound graph;
they are not snapshots of its bounds.

The structural rules are generic over `Typing`. For example, `emit_lambda` binds the parameter
while checking its body, and `emit_apply` checks the argument and function before calling the
context's application rule. The context determines whether an obligation adds constraints or
checks a recorded result. See [The post-inference check](#the-post-inference-check-shared-rules).

For ordinary compute functions, subtyping reverses the domain relation and preserves the codomain
relation. Record subtyping requires the producer to supply every demanded field. Inference-variable
arms record a bound and propagate it against the opposite bound list. These are distinct from data
domain invariance and history invariance; a generic contravariant-function rule does not describe
every function kind. See [Bounds and constraint propagation](#bounds-and-constraint-propagation)
and [Data domains are invariant](#data-domains-are-invariant).

#### An error stops its statement, not the pass

A failed rule returns its error to the nearest enclosing statement: a `let` definition, a `:=`
initializer, or an expression statement. That statement's rule records the error and types its
continuation (`Typing::recover`), so emission reports at most one error per statement, in source
order.

A `let` whose definition failed retains the constraints its annotation declares, provided the
annotation's predicates type. An exact annotation supplies its stated type, with fresh variables
at holes. A bounded annotation supplies its upper bound: no initializer type remains to infer a
narrower subtype. Neither is reconciled against the failed initializer's partial constraints.
Otherwise the name binds at a poison: a fresh variable minted one level inside the binding and
generalized. Each use of a poisoned binding instantiates its own copy, so uses that demand different
types of the failed definition do not conflict. A rule that needs a value's shape as it emits, such
as the checked lookup `m[k]`, still fails on the bare variable, so `Typing::recover` drops the
error of a statement that read a poisoned binding. The failure reports once, at the definition. A
polymorphic annotation whose bounds do not type declares nothing usable: the `let` binds its name
at a poison and does not type its definition, which would lack the bounds and the assumptions the
annotation states. A `:=` whose initializer failed binds the variable at its declared history,
which its writes still constrain.

After any emission error, the run stops before the operand-requirement sweep and Pass 2. The graph
holds the constraints a failed statement recorded before its rule failed, and lacks the rest, so
neither pass can read it: an obligation a failed constraint emptied is no requirement the program
states, and a variable only the failed statement would have bound is no gap in it. Inference instead
starts over (`run_with_params`), with a solver of its own, on a copy of the tree as it was before
emission (`clone_preserving_ids`), in which the expression of each statement recovered from is the
`Error` stand-in: a `let`'s right-hand side, an expression statement's expression, a `:=`'s
initializer, a `def` group member's definition. A statement rule types a stand-in as it types a
failed expression, without reporting it (`Typing::stand_in`): the `let` retains its annotation's
constraints or binds at a poison, and the `:=` at its declared history. Coalesce does not descend
into a stand-in. The graph of the second run holds exactly the constraints of the statements that
typed.

The two checks that read the whole graph before coalesce stop a run too, each after reporting every
failure it finds: the barrier check and the [operand-requirement
sweep](#requirements-are-read-together-once). Inference starts over the same way, leaving out the
statement owning each failure's node. Emission records that ownership while typing each definition
or initializer, including copied annotation predicates and deferred method placeholders. Every
pre-coalesce failure uses this record, including suppressed cascades. Each statement is selected
once per run, so repeated failures cannot skip expression recovery and discard its declaration.
A failure outside every statement leaves nothing out.

A statement recovered from again as a stand-in stands in **bare** in the next run: its declared
type is left out too, so the `let` binds at a poison and the `:=` at a history whose value type is
undeclared. That is a statement whose annotation fails on its own, `def f(x) => {Int where _ == r}`
with no `r` in scope. Each statement goes the two steps at most, and a run that recovers from no
statement an earlier run did not, or recovers only from bare ones, is the last.

Lowering stands the same placeholder in for a top-level statement it fails in, in any module
(`stand_in_for_failed` in `lower/stmts.rs`). A usable annotation or declared mutable history
survives a failed initializer; an annotation that itself fails to lower establishes no type.
Names without a usable declaration bind at a poison, and a statement introducing nothing is an
expression statement of the placeholder. A statement the parser could not read introduces the
names its head binds in the same way. An unreadable sub-expression fails its enclosing statement
with `ParseHole`, and the statement stands in whole. This prevents a partially read value from
contributing constraints ([parser recovery](../../../chl-parser/design-chl-parser.md#threading-partial-asts-through-to-lowering)).
A failed last statement leaves the placeholder as the block's value, which emission types as a
fresh variable. The scope check admits names retained by failed definitions, as it admits
opaque binders: neither has a usable definition to discharge (`ScopeExit::Keep`). Each contained
error carries its own placeholder mark, retained through copying and diagnostic merging. When every
lowering error is marked, the passes reach the earlier of the requested output and inference past
parse, loading and lowering errors, and inference's errors are added to theirs. An undetermined type
is not reported, as in a run that starts over.

A module whose lowering errors all have placeholders retains its interface and chain. Its own check
and its importers read the same recovered declarations. Healthy exports and declared constraints
remain usable, including known positions of partial types and function signatures. A missing entry
in a partially parsed interface supplies a placeholder, since the parser may have omitted its
declaration. Known private entries still enforce visibility. A lowering error without a placeholder
stops compilation after lowering. Any parse, load or lowering error stops compilation after
inference; a recovered chain never reaches later phases or execution.

A module that did not load supplies placeholders for value and type references. A `use` member
records an unavailable state when its declaration category cannot be determined. Constructor
patterns and trait requirements that need the declaration recover their containing statements
without another diagnostic. An unavailable trait head skips its whole instance, including its
function bodies.

An import cycle leaves no link order, so no dependency module is lowered, including modules outside
the cycle. The root's own errors are still inferred, while dependency errors and missing dependency
members remain unchecked.

Each later run's errors are added to the earlier runs', but for those saying the program does not
determine a type (`InferError::is_undetermined`): an unresolved variable or tuple width, or a
method call with no receiver type. The constraints a stand-in removed may be what determines such a
value, and they can raise nothing else, since removing constraints removes conflicts and adds none.
An error matching an earlier run's `InferError::same_defect` at the same node is not added. Restart
copies preserve node identities. Equal messages at different nodes remain separate reports: a later
run can uncover an independent failure at another site.

Module checks continue recovery after coalescing failures too. `RunOutcome` keeps the errors and
the last successful run's result together. It also returns the tree before emission for tracing
earlier errors without retaining another snapshot. That run supplies partial contracts and its
recovered tree. A failed function retains explicit parameter and result constraints for diagnosing
callers,
including bounded and partial annotations. Complete declarations depend on their declared types
rather than their bodies. An omitted body with no complete declaration establishes no inferred
export contract (`unavailable_contracts`); its explicit constraints still check callers. The module
checker carries the omitted statements to later copies of the module's code; see
[modules.md, "Checking a module on its own"](../../../docs/modules.md#checking-a-module-on-its-own).

Check mode shares the rules and does not recover at statements: its rules record a failed
constraint and continue, and an error a rule returns ends the walk.

#### A lambda's parameters

A lambda takes a **parameter list** (`docs/chl-spec.md`, "Parameter lists"). Its domain is the
product of the parameters' types (`Type::params_domain`): the one parameter's type, the tuple of
several, or the unit for none. `emit_lambda` binds the parameters in order, each later one's
annotation emitted with the earlier ones in scope, so the domain of several is the dependent tuple
whose component `𝑘` reads the components before it. The body sees each parameter by its own name,
and so does the function type: one parameter is its whole input (`FunBinder::Whole`), and any
other number is a list binding each component by one name (`FunBinder::Parameters`).

At a call whose callee is unresolved, dependent parameters are not yet known, so inference takes
its arguments whole. Such a higher-order call can reject valid dependent arguments. A written
function type on the higher-order parameter supplies the dependence before that call is emitted.

A function type's binder names the input in one of three ways: not at all, its one parameter by
one name (`(x: A) => B`), or a parameter list, each parameter by one name (`(a: A, b: B) => C`). A
closed codomain reads a whole input as `PiRef { component: None }`; a projection of it and a
parameter of a list both close as `PiRef { component: Some(𝑗) }`. The names are opening addresses
and display spellings. A written function of one tuple naming its components,
`{(a: A), (b: B(a))} => C(a)`, takes the tuple whole and reads a component as its projection,
`(p: {(a: A), (b: B(a))}) => C(p.0)`, the form a message writes it in. **A parameter list's
length is part of the type**, and the only part of the binder that is: the Fun/Fun rule relates
two functions only when both take lists of one length or both take one parameter
(`FunBinder::parameter_count`), and dropping an unread binder keeps a list's length
(`FunBinder::unread`). The codomain edge aligns the two binders name for name
(`Subst::aligned_binders`). A lambda's parameters form one signature, which its first parameter
names (`InferCtx::parameter_groups`): a contribution crossing one of them crosses the signature's
earlier parameters too
([A contribution crosses the binders after its target](#a-contribution-crosses-the-binders-after-its-target)).

A call passing other than one argument passes their list (`TypedExprNode::Arguments`), which
A-normalization may have put under `let`s naming its operands; a tuple passed as one argument is
an ordinary `Tuple`. `emit_apply` reads the list's length, refuses a callee whose type already
states another (`emit::call_arity`, `InferError::CallArity`), and otherwise expects a function of a
parameter list that long, each parameter discharged to its argument (`Typing::apply`). A builtin
takes the tuple of its operands as one argument. The callee is emitted first for a list. Each
argument passes a value or, with `&`, the place it names.

**Where a later parameter's type reads an earlier one, each argument meets its own parameter, the
earlier parameters discharged at the earlier arguments**, as the result is: `f(𝑥, 𝑦)` of
`(𝑎: A, 𝑏: B(𝑎)) => C(𝑎, 𝑏)` takes `𝑦` at `B(𝑥)`, whatever `𝑥`'s type has resolved to when the
edge is drawn. The expected function names its parameters `𝑥ᵢ`, each one's part minted under the
ones before it, and its domain is the dependent tuple naming them; each argument's edge carries the
call's discharge `[𝑥ᵢ ↦ argᵢ]` on its parameter's side (`Typing::apply`,
`context::reads_earlier_parameters`). A list none of whose types reads an earlier parameter takes
its arguments whole, with nothing to discharge: the discharge makes an argument's edge meet another
instance of its parameter's part, which would part what that edge carries, a sum's witness, from
the parameter. Two parameter lists meet with the left's domain read under the
right's names (`constrain::onto_parameter_names`), so a callee's later parameter reads the earlier
one as `𝑥ᵢ`, and the discharge reaches it when the closure carries the callee's bound across to
the argument: a lower view carrying a discharge moves the upper bound through it
(`constrain::bridge_holder_gap`). Meeting the argument tuple's type with the domain instead would
read `𝑎` as any value of `𝑥`'s type, which bounds nothing. A check relates each argument to its
parameter opened at the arguments the same way (`check::parameters_at_arguments`). An argument
known only by its type, `f(one(), 5)` with `one` returning `Int`, bounds nothing, and the call is
refused. Once inference has checked every call, it rewrites each
list to the tuple of its arguments, the empty one to unit (`TypedExpr::erase_argument_lists`),
which is how every later pass passes several values; a predicate reads a list as that tuple too
(`ccl_utils::predicate_term`).

#### A lambda applied where it stands binds its parameter first

An application `𝑎 ▷ (λ 𝑥 → body)` binds an unannotated value parameter at `𝑎`'s structural type
before it emits the body. If a comprehension's source has type `(k: K) |=> V(k)`, the binder at a
key `j` has type `V(j)`. When the argument is an inference variable, a fresh parameter slot
receives it as a lower bound. The slot can receive bounds in the binding's scope, which can name
binders outside the argument's telescope. A borrowed parameter's slot receives the argument's
place and records reads from that place.

#### A definition group is emitted in the order its references need

A `DefGroup`, an `impl` or `instance` block's functions, means the `let`s that bind each function
after the functions it calls, and which those are is decided as the calls are emitted: a method call
names its function only once its receiver is typed. So `emit_def_group` binds each member as a
`let`'s definition, at the group's position, in a scope it opens for the group, and a reference to a
member not yet bound emits that member first (`emit_group_member_for`, from the `Var` rule),
wherever the reference stands. That emission runs as if the enclosing member's had not begun
(`InferCtx::at_group`): the scopes it opened are set aside, and the level, telescope, open `Poly`
parameters and assumptions are the group's. Each member is then bound before the members that name
it, is generalized as a `let` is, and its uses instantiate its scheme, so the members are
polymorphic to each other. A method call waiting for its receiver's type emits the member that type
selects once it is selected ([nominal-types.md, "Method calls"](nominal-types.md#method-calls)).

A reference to a member still under emission is a cycle, an error naming the members from that one
to the reference (`InferError::DefinitionCycle`). Once the body is emitted, the group is rewritten
into nested `Let`s in the order the members' emission finished, each closed over its binder as a
`let`'s body type is, so no pass after emission meets a group. The telescope has every member's
name entered over the whole group, since each is in lexical scope there.

#### Apply is one-way

The ordinary application rule emits a function-shape constraint and an argument constraint:

```text
fn_ty <: (x: domain) ⇒ codomain
arg_ty <: domain
```

This is schematic compute-function notation. `InferCtx::apply` also carries function-kind
information and discharges the dependent result binder to the argument term. Borrowed mutable
arguments and checked lookup have additional rules in `emit_apply`; the two
edges above are not a complete specification of those cases.

The rule does not emit a reverse `domain <: arg_ty` edge to determine a projection's width.
A projection such as `.0` imposes a requirement on one field, not a closed arity. Its emitted
tuple requirement is an open tuple, fresh fillers before the selected field
(`proj_requirement`), which fixes no width ([Tuple width](#tuple-width)).

Projection width is supplied during coalescing, not by reversing the application constraint.
See [Closing the single-sided blind spots](#closing-the-single-sided-blind-spots-no-separate-pass)
for direct projections and [Binder-slot resolution](#binder-slot-resolution) for lambda parameters.

### Pass 2: Coalesce and Write-back

`coalesce_node` in `infer/solve.rs` resolves children and then the enclosing expression.
The walk also fills binder slots, visits predicates embedded in types, and replaces generalized
bindings with their demanded specializations. It runs as two passes, one recording on the graph and
one reading it ([Coalescing in two passes](#coalescing-in-two-passes)).

`resolve_var_type` runs three solver functions:

```text
compact_type → simplify_type → coalesce_compact
```

These functions live under `infer/solver/`; `infer/solve.rs` sequences them. A result need not
be fully determined: unresolved positions can remain fresh `Type::Infer` placeholders.
Materialization is not itself a guarantee that strict downstream type checking will accept the tree.

#### Compaction

`compact_type` follows inference-variable bounds and combines the contributions at each type
position into a `CompactType`. A `CompactGraph` contains the root contribution and a map for
recursive-variable definitions. Contributions include variable identities, atoms, product and
variant shapes, function and history shapes, refinements, and kind information.

Polarity selects the primary bound list: lower bounds at a positive occurrence, upper bounds at
a negative one. Function domains reverse polarity; codomains preserve it. Compatible record
contributions retain common fields in a positive merge and combine required fields in a negative
merge. This describes the shape merge, not an explicit union or intersection type in `ccl::Type`.

The walk also reads opposite-side bounds under two separate rules: position-local shape recovery
and negative-position merging. A negative position can merge lower bounds even when its upper
bounds already provide a shape. See [The collapse happens at the position](#the-collapse-happens-at-the-position).

Generalized definitions follow the [specialization lifecycle](#specialization-scope-and-lifecycle),
including the separate [diagnostic walk of each definition alone](#checking-a-definition-alone).

#### Simplification

`simplify_type` analyzes variable co-occurrence in the compact graph and rewrites variable
identities. It applies four rules:

1. Merge the variables standing at one invariant position, a data function's domain, which is one
   type at either polarity. A group standing at one such position and nowhere else is eliminated,
   as rule 2 eliminates a polar-only variable; any other group stays.
2. Eliminate a non-recursive variable that occurs at only one polarity.
3. Merge variables that co-occur symmetrically. Recursive and non-recursive variables are not merged
   with one another.
4. Eliminate a variable absorbed by the same concrete atom at both polarities.

These operations remove or replace variable contributions, not whole type positions. Concrete
structure remains after a variable is removed; a position with no remaining structure can
materialize as `Infer`. The rules run on ordinary monomorphic types and the instantiated types
of generalized definitions.

The analysis reads the variable sets produced by compaction. A negative-position merge includes
identities from both bound directions, so its co-occurrence set is not just the set of variables
visible in the final rendered type. Refinements belong to positions, not variable identities;
`simplify_reconstruct` retains them while changing the variable sets.

#### Materialization outcomes

`coalesce_compact` converts structural contributions into `ccl::Type`. A concrete shape replaces
the variable contributions at that position. With no concrete shape, the least retained variable
id is looked up in the active inference arena. A successful lookup returns that variable, with
its bounds and scope; otherwise materialization supplies a fresh unresolved variable. Retained
variables still reach their original bound graphs, so materialization does not detach a
polymorphic scheme.

| Contributions at a position | Result |
| --- | --- |
| No concrete shape | The retained arena variable, if available; otherwise a fresh `Type::Infer` placeholder |
| One compatible shape | The corresponding concrete type, with materialized children |
| `UInt` and ranges `0..𝑛` | The greatest at a positive position and the least at a negative one, since `0..𝑚 <: 0..𝑛 <: UInt` for `𝑚 ≤ 𝑛` |
| Distinct incompatible shapes, such as `Int` and `String` | `IncompatibleBounds` |
| Functions whose transaction requirements name different realms, each holding no variable | `IncompatibleBounds`, since a context supplies one transaction (`disagreeing_supplied_once`) |
| A tagged variant shape | `Type::Variant`, retaining its tags rather than treating them as an untagged collision |

Product materialization in `materialize_record` additionally distinguishes field keys:

- Index keys are a dense prefix and materialize by the position's `TupleWidth`
  ([Tuple width](#tuple-width)): `Exactly` as a `Type::Tuple`, `AtLeast` as a
  `Type::OpenTuple`, and `Conflict` as `IncompatibleBounds`.
- Name keys produce `Type::Record`; open versus closed named width is not represented at this layer.
- Mixed index and name keys produce `UnresolvedPartial`.

The solver does not invent an untagged sum to resolve incompatible concrete shapes.

#### Tuple width

A tuple's width is part of its type ([chl-spec.md, "Tuple width"](../../../docs/chl-spec.md#tuple-width)).
`Type::Tuple` is a closed tuple, and `Type::OpenTuple` lists a prefix of positions and fixes no
width. `constrain_go` relates them as the lattice the spec states:

| Left | Right | Rule |
| --- | --- | --- |
| `Tuple` | `Tuple` | equal widths, then position by position; otherwise `Mismatch` |
| `Tuple` or `OpenTuple` | `OpenTuple` | the left lists at least the right's positions, each compared; otherwise `MissingField` at the widest position demanded |
| `OpenTuple` | `Tuple` | `Mismatch` |

An open tuple reaches the left side only as a type parameter's bound, met while its definition is
checked with the parameter opaque.

Compaction keeps a tuple's positions in the `rec` slot beside a `TupleWidth`: `Exactly(𝑛)` for a
`Tuple`, `AtLeast { listed: 𝑛, closed: None }` for an `OpenTuple`. The key sets already merge as
positions do, a positive merge's intersection of two prefixes being the shorter and a negative
merge's union the longer, so the width is the one fact `rec` cannot carry.

A negative merge is the meet: `Exactly(𝑛)` with `AtLeast(𝑝)` is `Exactly(𝑛)` when `𝑛 ≥ 𝑝`, two
open widths meet at the longer, and anything else is `Conflict`. A positive merge joins, except
that two closed widths that differ conflict, so an open width records the closed width a join put
under it (`closed`). A positive merge is then the componentwise combination of the shortest width
listed, whether any width is open, and the closed widths seen, and is `Conflict` exactly when two
closed widths differ. Both merges are associative and commutative
and idempotent (`tuple_width_merge_is_order_independent`), so a position's width does not depend on
the order of its bounds. For idempotence a negative merge keeps a recorded `closed` width only where
both sides record the same one.

A `Conflict` is absorbing and materializes as `CoalesceError::TupleWidthConflict` naming both
widths, so `(1, 2) if c else (1, 2, 3)` is refused at the join rather than read as its common
positions. The error is reported once per position
([diagnostics.md, "One report per defect"](diagnostics.md#one-report-per-defect)).

A width is fixed where a position materializes. A parameter that projections reach reads its
argument's closed tuple from the opposite side
([Closing the single-sided blind spots](#closing-the-single-sided-blind-spots-no-separate-pass)),
and a specialization fixes it per use. An open tuple left on a node or a binder after coalescing
is `InferError::UnresolvedTupleWidth`, which the post-inference wall reports as a user error, once
per tuple (`one_per_value`). A candidate is a node whose subtree raises no other. The
candidates are grouped by the tuple they hold: a variable holds its binder's, a `let` binder holds
its bound expression's, a lambda applied to an argument holds the argument's, and an application
holds the tuple of a function or argument that is itself open, as do a lambda, a cast and a
realization with their body or value. The first candidate of each group in evaluation order is
reported. The unresolved inference variables an open tuple's positions leave on the nodes they reach
are not reported beside it.
Lowering states the width wherever it builds a tuple that the program only projects: a
multi-generator comprehension's iteration record binder (`comprehension::encode`), and each read
of a tuple pattern's payload (`TupleAssignment`).

### Closing the single-sided blind spots (no separate pass)

Projection-domain specialization and binder-slot resolution are operations within
`coalesce_node`. They are not reverse constraints inserted during emission or a post-inference
saturation pass.

A named projection takes the record that states its field requirement. A positional projection
uses an open tuple as an upper bound so that the argument supplies the actual width. After the
children resolve, `specialize_projection_domain` rebuilds a direct `Proj` function type from the
resolved input and its existing codomain:

- In `Apply`, the input is the resolved argument.
- In `Compose`, the input is the preceding morphism's codomain. The walk also rebuilds the
  composition's type from its endpoint morphisms.
- In cast targets and other type slots, `coalesce_type_predicates` reaches these same rules.

The helper applies only to `Proj` nodes. A function hidden behind a `Var` does not acquire a
projection domain through it; generalized bindings use
[specialization](#31-let-polymorphism-is-freshening-instantiation). A lambda's domain instead carries
argument lower bounds and body-demand upper bounds. Negative-position compaction reads both;
[binder-slot resolution](#binder-slot-resolution) then refreshes its parameter from that domain.

Using resolved inputs here avoids tying width recovery to a particular emit-time inference
variable. Freshening a generalized definition creates new variables, whereas the specialized
projection still has the resolved input at its own use site.

A bare domain variable is not the same problem as a structured projection requirement. Compaction
can recover a bare variable from its bounds. A projection's untouched fields may have no relevant
bounds at all, so its complete input shape must come from the expression using it.

#### The collapse happens at the position

`compact_go` can use opposite-side bounds to determine a position whose primary bounds do not
determine a shape. `fallback_allowed` permits this only when collapse is enabled and the walk
entered the variable as a structural position, rather than following another variable's bound
chain. Each structural child starts a new position.

This recovery chooses a materialized type; it is not an additional subtype judgment. From
`L <: c` and `a <: c`, no relation between `L` and `a` follows. Reading `c`'s opposite
side while traversing `a`'s bounds would otherwise attribute another use's information to `a`.

Shape determination treats variants differently at the two polarities:

- At a positive position, a variant contribution records the producer's tags. It counts as a
  concrete shape, so fallback does not replace it with an upper-bound demand.
- At a negative position, upper-bound variant tags describe the arms a body handles. That does
  not determine the tags of the incoming value, so the opposite-side read can still supply them.
- Atom, record, function, and history contributions count as shapes without this variant-specific
  distinction. Variable identities, refinements, and kind information do not by themselves supply
  the concrete shape tested by this condition.

A negative entered position also merges the opposite side when its primary bounds already
determine a shape. `compact_go` first traverses and combines opposite-side bounds at their own
polarity. It then either uses the recovered shape for an undetermined position or merges the
recovered contribution with the primary one at the position's polarity.

When one rigid parameter or closed type supplies the position, closure already checks that
value against each demand. Pinning can deliver the same value several times. In this case
`expand_variable` uses the supplied type for the meet with same-scope demands. Combining
the demands first can lose their input domains. A function returning 6 at 5 and 7 at 6
would then have to return both 6 and 7 at every input.

For example, a grouping key can have singleton `Int@1` below it and `Int` above it. Reading the
demand alone loses the singleton. The negative-position merge retains the contribution needed for
the invariant data domain. Tests include `a_negative_position_meets_both_sides` in
`infer/solver/compact.rs` and `a_groupby_over_a_singleton_element_literal` in
`tests/it/compilation_pipeline/joins_aggregates_groupby.rs`.

This resolves one position. Relating two spellings of an invariant domain is a separate constraint;
see [A shared hole naming a domain states an equation](#a-shared-hole-naming-a-domain-states-an-equation).

For an open variant demand nested under a structural child, the negative merge keeps the closed
producer's tags, meets each payload with the demand's where the demand names the tag, and closes
the marker (`CompactType::merge_variants`). An open arm set requires nothing of the tag set, so this
is the exact meet. `a_settled_negative_position_keeps_a_closed_side_s_tags` checks the reading.

`compact_type_polarity_only` disables both opposite-side rules. It answers which information
arrived along the selected bound direction, without resolving an uninhabited position from its
demands.
[An unobservable variable takes the type of its position](#an-unobservable-variable-takes-the-type-of-its-position)
needs that distinction twice. An unreachable arm can acquire upper-bound requirements without
receiving a value, and a joined variable's reading at a position is what the join's values give it.

##### An invariant position reads both sides however the walk reached it

Inside an invariant position, negative merging also applies to variables reached through bound
chains. Shape recovery remains position-local. The merge condition in `compact_go` is:

```rust
let merge = !pol && (allow_fallback || (st.collapse && pos.invariant));
```

Without the invariant exception, the same domain can resolve differently depending on whether the
walk entered it structurally or followed a bound to it. Invariance then rejects two readings of
what should be one domain.

An invariant domain can have a matching lower and upper bound several edges away.
For example, in `read(K, I, g: K |=> Int, i: I) requires I <: K`, a two-element
list fixes `K` at `0..2`. The argument `i` only has to lie in that range.
When there is a unique closed type bounding the variable on both sides,
`exact_bound_proof` records the first edge of a shortest path to it on each side.
Following those edges reaches the type even in a cycle. The merge keeps the supplying
edge and checks other contributions against the exact type in their original
directions. An incoming adjacency alone supplies no edge for the merge to follow.

A mutable map seeded with one entry exercises the invariant read. Its key has a singleton type, and the
`box` scheme shares a variable between its domain and its sole sum candidate. Following the
resulting chain must retain the same key-domain information as entering the position directly.
A sum's candidate is a data domain, so compaction enters it as an invariant position, as it
does a data function's domain. Entered as a variant position, the shared variable reads one way
as `box`'s argument domain and another as its candidate.
The regression cases include `a_one_entry_seed_reads_as_a_map` and the related keyed-write tests.

The exception does not enable negative merging along every bound chain. An unrestricted read
would revisit nested types more often and would also reach compute-function parameter domains.
The higher-order dependent-application case can present data domains whose predicates differ
only in the spelling of a discharged binder. Structural refinement comparison does not identify
those spellings. See `higher_order_dependent_application_discharges_the_binder` in
`tests/it/type_check.rs`.

##### Compaction traversal cost

`CompactState::components` holds the variables being visited, so a visit does not re-enter itself. A
bound graph shares variables freely: constraining `?a <: ?b` copies `?a`'s lower bounds onto `?b`,
so `?b` reaches `?a`'s bounds twice, and each level of a nested type doubles the walk.
`CompactState::memo` keeps what each variable compacted to, so a walk reads a variable once rather
than once per path that reaches it. An invariant data domain draws both edges between two variables,
so cycles of variables are ordinary ([Data domains are invariant](#data-domains-are-invariant)).

A result depends on more than the variable, and the memo's key holds the rest: the polarity, the
binders the refinement-closing runs against (`st.scope`), whether the walk is at the position
(`fallback_allowed`), and whether the position is invariant. It also depends on the path's
substitution, `subst_acc`, which the key leaves out. The walk reuses the identity's result
where the substitution cannot change any read below the variable. Otherwise it can reuse a
result under the same substitution restricted to the term names read below it, and where those
reads are unknown, under the same whole substitution.

`consulted_below` summarizes those reads through the bounds `compact_go` follows: the
polarity-correct side, the opposite side where it may be read, and a barrier variable's lowers.
The summary includes free term names in refinements and the scopes of their unresolved type
slots. It also records whether witness operations can affect the reached types. Functions,
refinements, witness references, projections and family applications conservatively retain
that dependence. A scalar or structural graph with none of them ignores a substitution's
witness half, so witness eliminations along different paths do not disable sharing of that
graph.

The dependency analysis collects each reached variable and position once, then propagates
names through each bound's substitution until no summary grows. A read of a held `let` binder
includes what its definition reads, including other definitions it reads through the same
substitution. A bound's witness operations
can introduce projections and candidate types. The summary includes the names in those terms
and types, including the scopes of their unresolved type slots. Witness dependence propagates
with the names. A rename cycle carrying `x` back as `y` makes both names consulted. The completed
summaries can be reused from any entry into the graph.
Unknown reads propagate as unknown, and a propagation that does not settle within 64 rounds
also returns unknown. Either case limits reuse to the same whole substitution.

Closing rewrites references to enclosing binders in refinements and held terms
(`RefinementScope::close` and `close_held`). Compaction and specialization keying read
refinements through `RefinementScope::read`. It reduces structural collection reads whose
obligations have settled, then closes the resulting predicate. The original allocation retains
its detached equality; the reading is memoized for the current walk. When `consulted_below` finds that a substitution
leaves every read unchanged, the key represents each unread enclosing binder as an unnamed
crossing. This preserves the distances to the binders the walk reads. The read summary includes
incoming adjacency when compaction follows it.

The stamp pass shares one walk state (`FixedGraph`, entered through `reading_fixed_graph` in
`infer/solver/compact.rs`) across ordinary compactions of the fixed graph.
[Coalescing in two passes](#coalescing-in-two-passes) leaves existing solver variables unchanged
during stamping. Debug builds check writes to existing inference variables. A substitution creates
one suspension per variable and substitution for the duration of the read.

A later compaction can reuse a variable's result when the result contains everything its walk
produced (`CompactState::impure`). Recursive types, join violations and widened candidates also
produce state specific to that walk. A refinement naming a joined binder reads the polarity and
data-domain depth at its join entry. These results serve only the compaction that computed them.
Polarity-only compactions, range projections under a cycle check, and compactions collecting
contribution origins or capability variables each walk with their own state.

##### Cycles of variables

A cycle along one bound chain, with no structural intermediary, makes each variable's result depend
on the others'. The walks over the bound graph (`compact_go` and `spec_key`'s `key_go`) therefore
finish each strongly connected component of the graph before any result inside it is final
(`ComponentWalk`, in `src/ccl/infer/solver/component_walk.rs`). A back edge reads its target's
result from the component's last round in the same substitution and binder context, and nothing in
the first. The walk repeats the component from its root until a round changes no member's result.

A return under another substitution or binder context contributes nothing. Each intermediate
result up to that ancestor depends on the path that caused the cutoff. Within the expansion of
its immediate parent, the same cutoff still applies. Reads there can share the result and
inherit that restriction. Another visit to the parent, even in the next round of the same
component, gets a fresh index and must read again.
This matters when several bounds on a group domain reach the same variable after projecting
the group's witnesses.

Both walks use the kind facts fixed for that read to normalize the substitution they carry into a
variable. A respelling into a kind with no witnesses is the identity, and a proxy and its owner
share a respelling where both name the same positions with the same binders and arity. Equivalent
respellings share the same entry in the component and in the memo.

A back edge carries one round per edge, so a chain of `𝑛` variables equated in both directions would
take `𝑛` rounds. A member whose result is the merge of its bounds' results, each carried unchanged,
is **uniform**: a compaction result read by its variable alone. In a component of uniform members,
every member reaches everything the root's first round merged and adds nothing. The second round
starts each back edge from the root's result. Each member's result is its own merge, which preserves
the first pair of domains merged for a diagnostic (`CombinedDomains`). The walk compares these
results with the previous round before accepting them. The limit on rounds is one per member plus
the additional limit in `COMPONENT_ROUNDS`.

A walk that returns along its chain to the position it started from meets the variable as a
separate key, one read along a chain (`ComponentKey`): the position's opposite-side reading is not
part of the cycle. A variable reached again across a structural boundary is a recursive type rather
than a cycle. Compaction answers it with a placeholder and `key_go` truncates it, and neither
stores a result above it.

#### Binder-slot resolution

Binder types are not expression-node types. Resolving every `expr.ty` does not resolve a
lambda parameter, let binding, match payload, or loop target automatically.

`coalesce_node` handles those slots explicitly:

- `refresh_lambda_param_slot` derives a lambda's `param.ty` from its coalesced domain.
  A direct reference carrying the parameter's inference variable reads that same
  position. A narrowed reference has its own type. During stamping the graph is fixed,
  so the lambda can supply its domain before stamping the body. A join of singleton
  keys can lose their individual refinements while the domain still requires each
  key to be in range. Both the binder and its reads keep that requirement.
  The helper uses `Type::domain`, including sum-typed functions.
- `resolve_binder_slot` resolves a let or mutable binding, match payload, or loop target in
  place, then coalesces the predicates carried by the resulting type.
- The visitor also handles `LetRec` slots, but the ordinary pipeline creates recurrence
  carriers after inference. Their presence in the visitor is not a claim that normal inference
  receives planned `LetRec` or `Transact` nodes.

A slot is not filled by copying the RHS type. An unannotated ordinary let can agree with its RHS,
but a dereferenced copy binds a value while its RHS is a place, and a mutable declaration
binds a place while its initializer is a value. `resolve_binder_slot` preserves the emitted
binding rule.

Resolving structure alone is insufficient. Predicates carried by a binder type have their own
expression type slots, so `coalesce_type_predicates` must visit them too. A skipped slot retains
its pre-coalesce predicate allocation and unresolved interior types. A value binding exposes this
directly because no later specialization rebuilds its definition. Grouping values and matches
over conditionally constructed collections exercise that path.

Visiting a predicate's slots coalesces their types, including further predicates. The active
resolution path records the predicate and all its held type slots, stopping at inference
variables. Repeating this input repeats a resolution dependency and panics, in each walk that
resolves a predicate's types: the write pass's (`walk_type_predicates`), the stamp pass's, and a
message's (`resolve_predicate_types`, `assert_resolution_not_repeated`). A walk that only skipped
the repeat would meet it again as a new copy at every level, and never end. The panic is an
invariant check, not a diagnostic: a well-formed constraint graph never repeats one, so no source
program reaches it unless inference built a predicate that reads itself. Predicate equality
alone ignores type slots and cannot detect a cycle: a finite chain can contain equal predicates
with different nested types.

Monomorphic variable uses share their binder's inference variables; they do not need a lexical
lookup merely to read those bounds. Generalized uses do require the specialization scope, and
lambda-parameter domain refresh is a separate operation. Slot resolution uses the type stored on
the binder; specialization still needs its lexical scope.

#### An unobservable variable takes the type of its position

A variable is **unobservable** when a coalescing walk, the program's or a specialization clone's, is
about to read it and nothing has determined it. What counts as determining it differs by site, as
the table below gives. At an output site, an arm payload or a list literal's element, a value
reaching it does (`value_reaches`) and a demand alone does not. At a lambda parameter, a value or a
demand does. A nominal constructor's type argument is an output site that a demand alone can
resolve; the walk reads such an argument from the demand. It is then pinned to the type the demand
gives, which records the reading as a value: a specialization that adds a bound to the argument
after the walk read it would otherwise change what the walk read, and the stamp pass reads the graph
the whole write pass leaves ([Coalescing in two passes](#coalescing-in-two-passes)). `y =
Option::none` with `y.unwrap_or(2)` demanded `{Int where _ == 2}` is the case: `y`'s argument reads
`Int` from the demand through `unwrap_or`'s `𝑇₁ <: 𝑇₃`, and the call's specialization later bounds
`𝑇₁`. The walk pins each unobservable variable at a pin site to the type of its position, before any
node reads it. The pin is recorded in both directions against the variable, so every occurrence
reads the chosen type. Where the position determines nothing, each site applies its own fallback.

The pin gives a node the type its context already has. A join whose lower bounds are `𝐴` and an
otherwise unbounded `𝛼` reads `𝐴`, because simplification removes a variable occurring at only one
polarity ([Simplification](#simplification)). The node holding `𝛼` has no other contribution, so
its own type keeps the variable. In `box([1]) if c else box([])`, the conditional's element type
reads `{Int where _ == 1}` and the `[]` node's element is `𝛼`. Pinning `𝛼` to that type leaves the
conditional's reading unchanged.

##### Pin sites

| Site | Example | Pinned to | Pinned variable | Unobservable when | No answer from the position |
| --- | --- | --- | --- | --- | --- |
| Unreachable `match` arm | ``x = `a(1)``; ``case `a(v): `p(v)``; ``case `b(w): `p(w)`` | `w : Int@1`, the `` `p `` payload of the join | the payload binder's type | no value reaches it | [An unobservable arm payload is pinned to what its uses require](#an-unobservable-arm-payload-is-pinned-to-what-its-uses-require) |
| Empty list literal | `box([1]) if c else box([])` | element `Int@1`, the other branch's element | the element type, and each component of a tuple it is pinned to that no value reaches | no value reaches it | as an arm payload ([The empty literal names no element type](collections.md#the-empty-literal-names-no-element-type)) |
| Lambda parameter | `(\x -> 1) if c else (\y -> y + 2)` | `x : Int`, the join's domain | the parameter's type | neither a value nor a demand reaches it | the variable remains, and the post-inference check reports `UnresolvedInfer` |
| Call no value returns from | `def g(x): raise x`; `try: g(3) except Int as e: e + 1` | the call's result `Int`, the `try`'s join | the call's type | no value reaches it and the call may raise | as an arm payload |
| Nominal constructor | `Opt::some(1) if c else Opt::none` | `T : Int@1`, the other branch's argument, or the type a demand resolves `T` to | each type argument of the value it builds, `T` in `Opt::none : Opt(T)` | the payload does not reach it | the variable remains, an unresolved type at the use (`docs/chl-spec.md`, "Type parameters") |

##### The type of a position

`position_type` answers for a variable `𝛼` from two kinds of bound:

1. **An upper bound `𝛼 <: 𝑈`.** The answer is `𝑈` resolved, with the bound's recorded substitution
   applied. Where `𝑈` resolves to a variable, the answer is the type of that variable's position.
2. **A recorded membership `𝛼 ∈ SubtypesOf(𝑈)`.** Membership draws no bound until
   materialization decides it, but it is a demand as an upper bound is, and `𝑈` meets it. The
   answer is `𝑈` resolved. A membership recorded on a suspension `𝛼‹𝑠›` at `𝛼`'s level counts
   too: an edge reading `𝛼` through a substitution records it there, and the substitution leaves
   `𝛼`'s base as it is (`infer_var::suspended_kinds_over`).
3. **A sibling candidate.** `𝛼` is the base of a candidate a sum's witness lists, in a lower bound
   of `𝑉`. Another lower bound of `𝑉` lists other candidates for the same witness: collections
   joined with this one. The answer is such a candidate's base, resolved and without its
   refinements, which state that collection's own membership.
4. **An occurrence in a lower bound.** A variable `𝑉` has a lower bound in which `𝛼` occurs at
   position `𝑝`. The answer is `𝑉`'s polarity-correct reading (`compact_type_polarity_only`) at
   `𝑝`. Where that reading leaves `𝑝` unresolved, the answer is the type of `𝑉`'s position, read at
   `𝑝`.

A bound's substitution can suspend the variable it reaches, so the bound read through it holds the
suspension where the bound holds the variable. Both stand at that position: an upper bound is read
as the variable's position as well as the suspension's, and an occurrence is recorded for both.

A bare variable and an open variant demand are not answers. The first answer that resolves fully
wins; with none, the first answer with an unresolved position inside it does, which is what an upper
bound to a partly known shape gives. Where the variable's trait obligations watch it, an answer that
is not a base they accept, a product or a function among them, is not used
(`accepted_position_type`): the site's fallback applies, and the conflict between the variable's
reads and its context is reported where the two meet. An unobservable constructor argument
constrained only by an open variant demand first looks for a closed type at its position. With none,
the arms in the demand give a closed candidate, which the pin checks against its bounds. A variable
met again while its own answer is being computed contributes nothing, which ends the recursion at a
cycle. Each variable's answer is computed once per question, and a variable met again, through
another holder or at another position of the same one, reuses it, unless the answer was computed
while a cycle through a variable still being asked about was cut short: that answer is computed
again on each path that meets it. Each upper bound is resolved as its own position, for the reason
[The collapse happens at the position](#the-collapse-happens-at-the-position) gives.

The second kind covers every join. A conditional's branches, a list literal's elements and a
polymorphic call's arguments each record their types as lower bounds on one variable. The recursion
covers nesting. Take a list literal whose element variable `𝜀` has the lower bound `(𝛼, Int)`, and
whose type `0..1 ⤇ 𝜀` is a lower bound of a conditional's `𝑅` beside `0..1 ⤇ (Bool, Int)`:

- `𝛼` occurs in `𝜀`'s lower bound at tuple position `0`. `𝜀`'s own reading there is `𝛼` alone, so
  the answer is the type of `𝜀`'s position, read at `0`.
- `𝜀` occurs in `𝑅`'s lower bound at the element position, where `𝑅` reads `(Bool, Int)`.
- Read at `0`, that is `Bool`.

##### Finding the occurrences

The solver records a lower bound only on the variable that receives it, so `𝛼` holds no record of
occurring in `𝑉`'s bound. Lower bounds are pushed from several places in the solver and in
freshening, so the occurrence is indexed where it is read. `OccurrenceIndex` takes each walk's tree
as roots, its node types and binder slots, and the first question after that sweeps the bounds
reachable from them. Each variable occurring in a lower bound is indexed under the variable holding
that bound and the position, with the bound's substitution applied. A variable is swept once, so a
lower bound recorded on it afterwards is not indexed. The bounds this misses are the ones
`specialize_use` adds when it pins a clone to its use: the use's variables were swept with the
program's tree, and a clone variable occurring in a bound they receive then is not found through
that occurrence. Such a variable's answer comes from its other occurrences and its upper bounds, or,
with none, from the site's fallback, and the pin is still checked by `constrain_subtype`.

##### When the pins run

An arm payload is pinned when the walk reaches its `Case`, before the scrutinee and branches. A
lambda parameter is pinned when the walk reaches the lambda, before its body. Empty literals are
pinned by `pin_unreached_values` before the walk starts, because `Apply` walks its function before
its argument, so a comprehension's lambda reads the element of an inline `[]` before the walk
reaches the literal. Calls no value returns from are pinned in the same pre-pass, so the joins above
them read the pinned result.

Each walk pins its own tree: the program's walk, and the walk of each specialization clone, which
runs after `specialize_use` has pinned the clone to its use
([Specialization scope and lifecycle](#specialization-scope-and-lifecycle)).
`pin_unreached_values` skips the right-hand side of a generalized `let`, whose clones are walked,
and pinned, one per use. So `def f(x: Int): []` called at `List(Int)` and at `List(String)` gives
each use's element the type that use requires. Two uses that only their joins tell apart get one
clone each, since their pins read different types
([A use shares the clone its pins answer alike](#a-use-shares-the-clone-its-pins-answer-alike)).

The program's own literals are pinned before any specialization. A literal passed to a call, as in
`total([])`, takes its element from the call's instantiated parameter type, which carries the
requirements emission copied into it from the definition. A requirement that only the walk of the
definition's clone would state is not seen there, and the site's fallback applies.

A walk whose types are dropped pins nothing
([Checking a definition alone](#checking-a-definition-alone)). There, an unbounded variable stands
for what the uses supply. The arm-payload site keeps the exception that section states for a
scrutinee a value reaches.

Pins run in the write pass, before any type is stamped
([Coalescing in two passes](#coalescing-in-two-passes)): a pin adds to `𝛼` the type its position
already reads. The answer is fixed when the pin runs, and a bound recorded afterwards is not
consulted.

The first answer wins. A variable occurring in two positions that read differently is pinned to the
first answer. The second position then joins two incompatible shapes, and coalescing reports
`IncompatibleBounds` there.

### The post-inference check (shared rules)

The compiler runs inference before its transformation passes and checks recorded types again at
later boundaries, including inlining, lambda elimination, and planning. The checks do not run a
second inference pass.

The structural expression rules in `infer/emit.rs` are generic over the `Typing` trait.
Two contexts implement their operations:

| Context | Child types and obligations |
| --- | --- |
| `InferCtx` | Recursively emits children, creates inference variables, instantiates schemes, and records subtype constraints |
| `CheckCtx` | Reads already-recorded child types, checks the required relations, and reconciles a reconstructed result with the node's recorded type |

Sharing those rules keeps application decomposition, composition adjacency, and product
construction consistent between inference and checking. It does not mean every context hook has
the same implementation. In particular, inference can suspend dependent discharge over live
variables, whereas checking works with recorded types.

The post-inference checks retain refinements in both relation checks and reconciliation.
They do not justify a transformation by erasing its predicates first. A pass that introduces a
refined type must leave the node reconstructable under the checking rules; see
[Refinements on the lattice](#refinements-on-the-lattice).

Post-planning checks use structural predicate equality. Semantic entailment at that stage requires
an SMT encoding for point-free expressions.

#### The check after planning reads planning's rewrites back

The check after planning rebuilds every node's type, a dependent result included, and compares it
with the recorded type in full. Planning rewrites terms in the tree but not the copies of them that
types hold, so a rebuilt type can hold the planned spelling of a term the recorded type holds
unplanned. Each such rewrite has a reading in the normal form under which the two spellings are
equal ([Predicates are compared by normal form](#predicates-are-compared-by-normal-form)). A
rewrite with no reading leaves the two types unequal, and the check reports the mismatch
(`api::typecheck_planned`).

---

## 3. Specialization and Predicate Ownership

Generalization forms a polymorphic type and its premises. Instantiation records those premises
in the caller's graph. Coalescing specializes definitions using the live instance types, and
predicate-rebuild memos preserve sharing under a common rewrite context.

### A polymorphic join

Emission records all the alternatives of a merge as lower bounds of one result
variable. Generalization states the merge as the `std::Join` requirement where
its alternatives still depend on the scheme's parameters. The requirement
associates its result type where the scheme uses that type. A discarded result
can leave a requirement with no associated type named.

Instantiation emits the alternatives as lower bounds of a fresh variable at the
use. The coalescer checks their join after emission, when application and the
other constraints have supplied the operands' types. A written `Join`
requirement uses the same premises. `Join` supplies no trait function or effect.

The scheme can substitute a private operand's sole lower bound into a join as it can into
a trait requirement. When all alternatives are then closed, the ordinary positive merge
and coalescer can compute the result without a caller. A successful calculation supplies
both directions of the equality with `Output`. This preserves any separate demand on that
output. A join that still needs a witness, capability check or caller information keeps its
premise. A failed calculation also keeps the premise so the call reports the conflict.


### Solver state a value holds

A typing run's state is reached through handles: inference variables, barrier variables, function
kind variables, capability variables, ordering requirements and trait obligations. Types, capability
sets, requirements and expressions hold them, and `HoldsSolverState` (`infer/solver/held.rs`) walks
every handle a value holds, in one place per holder:

- a type holds its variables, a function's kind and capabilities, and the handles of the terms it
  holds (a refinement's predicates, a projection's sum, a family's arguments);
- a capability set holds its variables, its requirements and its raised types; an ordering
  requirement is a handle, and its positions, source and capabilities are held with it;
- an expression holds its type slots, both capability slots and its call's obligation
  (`CallObligation`), and what its children hold.

The walk reports a handle where the value holds it and does not follow what is recorded on the
handle: a variable's bounds and a capability variable's incoming edges are the run's, not the
value's. A visitor sees each type node before that node's handles (`type_node`), and decides
whether to enter each held term (`enter_term`, since a term can be held by many types) and each
ordering requirement (`enter_ordering`). A level walk enters no ordering requirement: it has no
level, so a bound's walk leaves it out and a copy's counts it as `Level::MAX`.

The same trait rewrites what a value holds in place (`rewrite_held`), entering the parts the walk
reports. At each type variable, funkind variable, capability value and ordering requirement it asks
the rewriter (`HeldRewriter`) for a replacement, and then enters what the answer holds. A rewriter that replaces
an ordering requirement rewrites the requirement's parts itself
(`Requirement::rewrite_ordering_parts`), so it decides how a requirement nested in its own
capabilities is met. A term a type holds is rewritten through `PredMemo::rebuild`, so every
occurrence of a shared term reads one rewritten copy.

`assert_settled` reads a tree, an error's types and a scheme through the walk, and panics on a
capability variable or an ordering requirement that is not closed, inside a closed requirement
included, once the run is settled ([Settling capabilities](#settling-capabilities)).

### Copying solver state

Specialization clones and operator templates can copy solver state above a cutoff
(`FreshenCache`). Ordinary polymorphic type instantiation does not copy definition-local solver
records. Where state is copied, each handle goes through one rule (`freshen_held`):

1. the copy this freshening already made of it, from one map keyed by the handle
   (`FreshenCache::copies`), so every occurrence of an original reads one copy;
2. the handle itself, where it stands at or below the cutoff: an enclosing scope's;
3. otherwise a new copy, which records itself in the map before the original's recorded state
   is copied into it, so a cycle through the handle reaches the copy.

A monomorphic lexical use reads the binding's type unchanged and makes no binder plan.
Before an instance or specialization copies a definition, `BinderInventory` establishes the
binder correspondence from its roots and recorded graph. A retained handle's records are not
entered. A below-cutoff type retains its internal binder labels; a retained kind neighbor can
contribute the names its edge reads. Parameter bounds, ordering operands, associated member
requirements and the lexical scopes of copied definitions are inventoried. This correspondence
is fixed before copying begins. A name introduced while opening a body already stands in the
copy and does not extend the correspondence.
The inventory visits each shared telescope entry once.
With the binder correspondence fixed, copies of a shared scope reuse its renamed telescope.
Renaming a copied bound edits each uniquely owned discharge template at its existing node IDs.
Copying a concrete sum uses its witness correspondence for the binders, their ranges and the
types under them. A copied function records its parameter domains at its copied names so a
later generalization can declare the indices at those domains.

A copy plan separates variable allocation from installation of recorded facts (`CopyPlan`). A
variable and each handle in its fixed part are allocated and registered before the plan installs
any of their recorded facts. The plan also registers the new names of a funkind variable's
witnesses before installing its edges.

An ordering requirement has immutable operands. While those operands are copied, the plan
allocates the variables and obligations they reach but defers installation of their recorded
facts. After the requirement's identity is registered, installation resumes. A capability or a
bound naming the same proof during installation reaches that identity, regardless of which kind of
record carries it. Nested ordering requirements share the deferred plan. `FreshenCache::record_copy`
asserts that each original has one registered copy.

A solver variable, an inference, barrier, funkind or capability variable, stands above the cutoff
where its level is above it. A handle with no level is copied wherever freshening reaches it: an
ordering requirement, and a trait obligation, which a watch of a copied variable reaches whichever
scope minted it. A funkind variable lowering minted is the program's, not a run's: it has no home,
so no run records on it (`Solver::funkind_state_mut` panics on one), and it stands at level 0, so a
copy keeps it. A copy of an ordering requirement its run has decided holds that decision. A solver
variable's copy is minted and registered by one function for every sort, and carries what its sort
records (`copy_var`, [One solver variable](#one-solver-variable)). An ordering requirement's copy
and an obligation's are their own (`copy_ordering`, `copy_obligation`). Each carries what is
recorded on the original, copied through the same rule. A capability set a type or a node states is copied through the same rule. Its variables, raised
types, requirement operands, exclusions, and a union's catch types are held parts of that value.

Level calculations read the held-state walk, with two different questions. The highest level
of a solver variable in the compared type is the minimum level at which a bound holding
that type can be recorded (`type_level`). The contents of known capability sets count.
A predicate, projection or other held term is a value read in its definition's frame; its
own type slots annotate that value and are not positions of the surrounding bound.
In particular, a projection does not move to another level just because the term it
projects has a deeper annotation: proxying that annotation would create relations between
distinct instances of the definition's frame. A rigid type parameter in the compared type
reports its introduction level. A channel name crosses levels unchanged.

The copying cutoff (`copy_level`) reads the same walk but enters held terms, including their
type slots and rigid parameters, and counts channel introduction levels. Copying a definition
must not leave a quantified annotation pointing at an instance of the original.
An ordering requirement and a call obligation have no level of their own; their proof state
belongs to the run. Crossing levels keeps that proof; copying counts it as above every cutoff.
A monomorphic binding walks the held variables to lower them, including the terms' annotations,
and enters the facts recorded on each variable it lowers. A transport query records child levels
bottom-up over its borrowed input (`LevelSummary`). Transforming a child reuses its recorded level;
opening a new body starts another query. Lowering a solver variable invalidates the summary.

Freshening and extrusion walk a type, a term and a substitution by one structural walk
(`transport` in `solver/transport.rs`). `Type::walk_positions`, `walk_positions_mut` and `map_structural_children` share the structural
constructor description. `TypePosition` identifies the relative variance of each child; the
transport resolves function domains and nominal arguments under the parent. The walk fixes which
positions each constructor has and the side each position stands on: a domain flips the side, a data domain, a history's function and
a sum's candidates stand on both sides, and a nominal argument stands where its variance puts it.
A mode (`Transport`) decides what stands for each variable, name and held term. Freshening
(`Copying`) copies each handle above the cutoff by the rule above, renames the binders its
definition binds, and reads no side. Extrusion (`Extruding`) relates each variable deeper than its
target to its proxy there on the position's side (`proxy_of`) and keeps every name, since a proxy
is its original read at a shallower level. Each mode uses its own level calculation to reach
the positions it maps. Copying reaches a term's annotations even when nothing else is quantified.
Extrusion keeps the existing expression and its annotations in their original scope.
Within a freshening, a written sum binder takes one name wherever its sum is copied.
Independent instantiations assign their own names. The range of a copied witness is the range
the copied sum states at that position.
A freshening shares the new allocation for a source term across its type slots and recorded
facts (`FreshenCache::held_copies`). Its solver, cutoff and level placement are fixed. A retained
neighbor's edge keeps its substitution names; the memo distinguishes this mode from an edge that
renames them. A change to witness or binder correspondence or to the level revision clears the
memo. A term whose transport changes this context is not memoized.
`CapabilitySet::item_refs` enumerates the stored requirements, effects, clause parameters and tops.
Inspection and transport use this enumeration; `map_items` replaces the items without normalizing
the set or discarding its named and variable positions.

The walk carries a capability set the same way in both modes
(`transport_capabilities`): a raised type at the set's side, since `Raise` is covariant, and a trait
requirement's types on both sides. A mode decides only what stands for a capability variable, for
an ordering requirement, which it copies or keeps whole, and for a raised exception at its new
type. A held term's capabilities stand on the positive side: they are what evaluating the term
does. A mode's parts that hold types, a polymorphic annotation, a family and a parameter's bound,
are walked by the same mode, so one copy treats every part it reaches alike.

Extrusion keeps a bound's substitutions as the original's bound holds them. A discharged term or
type in one can name a variable deeper than the proxy holding the bound. Freshening copies those
payloads (`transport_subst`).

### 3.1 Let-Polymorphism is Freshening (Instantiation)

`should_generalize` in `infer/context.rs` selects a syntactic lambda whose function kind is
not a data function and whose type contains a variable above the enclosing level, and a name of a
generalized binding ([A name of a generalized binding](#a-name-of-a-generalized-binding)). A non-function value
or a function with no quantifiable variable remains monomorphic. There is no use-count exception
or separate eligibility rule for collection-producing UDFs.

Every let RHS is emitted one level deeper, whether or not it is generalized. A `PolyScheme`
records the cutoff level. Instantiation freshens variables above that cutoff and preserves
captured variables at or below it. Each generalized `Var` use receives its own instantiation
during emission.

A use assigns lexical names to a quantified trait requirement's binders before
instantiating its types. A family application in the requirement can then allocate a
solver variable under those names. The proof checks the requirement in the same scope.
The same rule applies to a function's result and the later components of a dependent
tuple. References to their binders can occur in a term's type, for example the type
of the collection in `Keys(xs)`. Instantiation converts those references to names
before a family application records a substitution in the solver, then restores the
indices in the resulting type.

Later compiler passes consume monomorphic expressions. `coalesce_node` therefore specializes a
generalized binding when it reaches a use, rather than leaving a universal type for later passes.

#### Specialization scope and lifecycle

`CoalesceCtx::scope` contains a `SpecializeFrame` for each in-scope generalized let and shadow
markers for other binders. `lookup_generalized` searches inward to outward, stopping at a shadow
of the same name. A frame retains the original definition until its body's walk is complete.

Emission keeps a lowered body and its lexical environment for each definition it generalizes.
The pin and write walks use those bodies to identify the definitions to specialize. The stamp
walk uses the bindings recorded by the write walk, so a nested specialization can release its
lowered bodies after writing. Resolving variables at a use cannot change that decision.

`specialize_use` performs these operations:

1. Resolve the use's instantiation for its argument types and specialization scope.
2. Compute its `SpecKey` from the still-live type before this use's pin.
3. On a memo hit, rename the use to the existing specialization and copy its resolved type.
4. On a miss, [emit a copy of the lowered definition](#re-emitting-a-lowered-definition)
   at the use's argument types. Reuse the quantified result channel names recorded by the
   use's instantiation.
5. Constrain the clone below the live use type with a fresh `ConstrainCache`. Function subtyping
   carries the use's arguments into the clone and the clone's result out to the caller.
   This direction suffices for both written and inferred contracts. The reverse constraint
   would add the contract's result as another possible result of the body. For example,
   `\x -> x` checks against `{Int where _ > 0} => Int`. The reverse edge would push `Int`
   into the shared variable that is also the domain. Check refinements under the binders in
   scope at the use (`ResolvingScope`) and report pin errors there.
6. Coalesce the clone in the definition site's scope, then restore the use site's scope. If the
   pin succeeded, the errors the clone's walk raises are held on the frame
   ([Checking a definition alone](#checking-a-definition-alone)).
7. Rename the use to `Name::mono`, stamp the clone's resolved type, and register the clone under
   the pre-pin key.

The copy gets fresh bound names and fresh instances of the definition's declared parameters.
Emission creates the copy's interior variables. Captured monomorphic variables keep their
identity across the definition and its specializations.

The re-entrant clone walk suspends entries at and above the definition's frame. A binder introduced
between definition and use cannot capture the clone's references. The frame itself is suspended
because CCL lets are non-recursive; a same-named outer binding remains visible to the definition.
Nested generalized bindings push their own frames during the clone's walk.

`Name::mono` carries the source binding and a fresh uid. When the enclosing body finishes,
`coalesce_generalized_let` rebuilds it as a chain of specializations. Each layer
discharges its binder from the body's result type when that name is free in the result's
refinements. See [`let` binders and scope exit](#let-binders-and-scope-exit).

After specializing the uses, coalescing [checks the original definition
alone](#checking-a-definition-alone). This catches incompatible demands even when no call
reaches the definition.

A memo hit is not pinned again. A miss pins a variable-bearing clone, whereas a hit contains
already materialized types. Constraining that concrete result against another live use is a
stronger operation and can reject a use whose own clone would have coalesced compatibly.
A separate non-recording subsumption check is not implemented for this purpose.

#### Re-emitting a lowered definition

Before emitting a lambda, alias or trait function that can generalize, inference retains its
lowered expression and defining telescope.
The run retains lexical binding records at retained definitions and at uses of generalized
bindings, and records the bindings of group members when they are bound. A record holds the
binding's scheme, scope exit, parameter group, place information and loop source. A retained place
holds its binding, the read type of an open borrowed parameter, and the sites feeding the place.
A specialization opens the definition's telescope over those records and enters the intervening
binders of its placement ([A specialization stands where its types are in scope](#a-specialization-stands-where-its-types-are-in-scope)).
It shares the run's source and operator schemes and instance table and emits a copy with
fresh binder names. The copy starts at the deeper of the original right-hand side's level
and the level of the use's type. A result variable in the copy can then record the caller's
demand. Otherwise a use inside a nested function can force a join over the parameters
before their values reach the result. A captured monomorphic variable or place retains
its solver identity.
The lexical record also retains the enclosing transaction scopes. Lowering marks and retained
feed sites within the copied definition follow the copied nodes.

An alias that shares a generator's scheme forwards its instance's result channels to the read
of the aliased generator. The read instantiates the same quantified channels.

An exact polymorphic annotation declares its own scheme. A reference to a generalized name
instantiates the source scheme under the declaration's assumptions. The subtype check
relates this instance to the declaration
([Polymorphic annotations](type-parameters.md#checking-a-binding-against-a-polymorphic-type)).

When emission binds a value parameter, the call's live domain contributes to the parameter's
normalized type. Its positive reading determines eligibility and the origin of the contribution.
Constraining a materialized dependent collection domain a second time can give it a different
set of refinements. A refinement or a type `let` held by the argument belongs to the call's
instance, not the generic definition's graph. A borrowed parameter receives the positive reading
of its storage contract. The live place can already hold contributions made under the original
instance's formal parameter scopes; those scopes do not bind the new parameters. A written annotation keeps
its normal meaning. The ordinary specialization pin relates the result and the remaining
argument bounds to the original call. The emission checkpoint limits post-pin validation
to the new emission's records.
Errors from this emission or validation follow the specialization's error attribution rules and
are retained under the same pre-pin key for other uses.

Each emission retains the definitions it generalizes. A specialization inside a re-emitted
body reads the lexical binding records of that emission and its ancestors.
The retained environment includes the enclosing type, family and capability parameter bindings
and assumptions. Their solver identities are shared with the enclosing specialization.

The definition's environment carries the facts and narrowed reads of its enclosing branches
and the type `let`s in scope in a written predicate. For example, a function defined in
the `some` arm of a match may unwrap the matched option. Calling an outer function in that
arm gives its definition no such proof.

A binding's annotation may declare type and family parameters with subtype bounds, or
capability parameters with exclusions. Specialization allocates fresh replacements in
their respective lattices. Re-emission enters the retained parameter declarations in
order and emits their written bounds through the
same rules as the generic check ([type-parameters.md, "Specialization"](type-parameters.md#specialization)).
The fresh bounds constrain the replacement at its own binders. A written family application
applies the replacement while its argument binders are open. A trait requirement is checked at
the use's instance, including one quantified over a family's arguments. Re-emission emits
the body's own obligations; the specialization pin relates its associated types and effects to
the selected instances. In the nested generic check, an assumption reads an enclosing ordinary
parameter at its settled type when one is available
([type-parameters.md, "Obligations under assumptions"](type-parameters.md#obligations-under-assumptions)).
The requirement stored in the nested scheme retains its enclosing parameter's instance.
A capability parameter's variable receives the declaration's exclusions before emission, and written clauses relate their positions to that variable as they do in a generic
check. The definition may declare local places, borrow places, write captured places, and
enter transaction blocks. A handler's reachability is checked at its generic definition. At an
instance the handler still checks the types it catches and any partial catch, but need not catch
an exception.

Value parameters receive the live argument types, including unresolved variables. A dependent
parameter list opens each argument type under the fresh parameters that precede it
(`ParameterTypes::open`). The comparison with the copy's parameter carries the rename
from the original parameters to the copy's. A capability arriving after that comparison
therefore uses the same names as a refinement already present in the argument type.
The positive reading supplies each argument's contribution origin
and checks that its free names are in the specialization's telescope and its witnesses are
bound. Borrowed parameters require a settled positive storage type. An induction history's
domain may remain unresolved because the enclosing loop determines it.

A placed use needs a retained record for each intervening binder. A specialization reached
in a held term or during a definition's standalone check uses
the same emission and pin as a use in the main tree. The re-emission context adds the use site's
trait assumptions to the definition's lexical assumptions. Both routes share the pre-pin key
and the coalescing walk.

The channel domains in a specialization's result must name the same channels as the use's
instance. An instantiation records each quantified channel's name in the scheme and the name
it receives at the use. Emission records the declaration or instantiation site that introduced
each scheme channel. Re-emission assigns the copy of that site the instance's recorded result
channel name. Channels supplied by the caller or captured by the definition remain shared;
they have no quantified channel entry in the instance. A channel's domain name need not equal
its fresh lexical binder's name.

An exception's identity is its original raise and the path of uses that instantiated it.
An instantiation site records the source node separately from its enclosing copies. Re-emission
of a raise records the source raise under those copies. A written exception clause retains its
own source and takes the enclosing copies of its annotation. Re-emission of a call uses its
source node and inserts the use before any enclosing copies shared with the exception.
A deferred method obligation retains that site until it instantiates its selected method.
Copies share the method's candidate rows but each carries its own site.
Diagnostics continue to identify the node where the operation was emitted.

#### A specialization stands where its types are in scope

A use instantiates the binding's scheme at the use site's telescope, with the binders the
definition's own variables stood under inside the definition entered after it
(`FreshenScope::Instance`). An argument whose type reads a binder entered between the
definition and the use flows into the instance: a definition applied to a group, whose domain
reads the group's key.

A specialization typed at such an instance reads that binder, so it cannot stand where the
definition does. `specialize_use` places it under the innermost binder between the definition and
the use that the resolved instance or an argument reaching it reads (`argument_reads`). The pin
gives the clone each argument's type, so an argument whose candidates meet its parameter's kind at
none, which leaves the resolved instance reading less, still places the clone where its membership
is decided. Its variables stand where the definition's did, with every binder from the definition to
that one entered (`FreshenScope::Specialization`), and the walk of the clone sees those binders as
in scope, so a use inside the clone that reads one of them is placed there too. A variable the clone
mints for one of the definition's own type parameters has no original to inherit a scope from. It
stands in the lexical scope of the lowered definition (`ReplayBody`), with
the same binders entered (`FreshenScope::parameter_telescope`). The clone is recorded on
`CoalesceCtx::placed` with its binder. On leaving a scoped expression, `coalesce_under` wraps
it in the specializations placed there, outermost first in creation order. A specialization
therefore encloses any later one that calls it. Uses in that expression share a specialization
by the same rules as at the definition. When a binder scopes several expressions, each needs
its own bindings. A match guard and body are separate expressions, as are the definitions
and body of a `letrec`. A use whose instance reads no intervening binder specializes at the
definition.

#### Coalescing in two passes

Coalescing walks the tree twice (`coalesce_pass`, `Pass` in `infer/solve.rs`).

The **write pass** records everything coalescing adds to the graph. It pins each variable a pin site
pins ([Pin sites](#pin-sites)), and it specializes each use of a generalized binding: the clone is
freshened, pinned to the use's instantiation, and walked by the write pass in turn, so a generalized
definition calling another specializes the inner use under the outer clone's pin. It also walks the
terms the types on each node hold (refinement predicates, a witness projection's term, a family's
arguments) as trees of their own, so a use inside a filter or a group-by key is specialized like any
other. Resolving an application's result can also copy a predicate out of a bound under the
argument substitution. The write pass materializes application results and plans uses in their
held terms. When the result holds terms, the suspensions made by materialization are recorded on
their variables so that the stamp pass reaches the instantiations the write pass pinned.

It rewrites what must change before anything reads it: a trait function's call into a use of
the instance's function, an operator into a call, `c ▷ Iterable::elements` into `c`. After the walk
it records each membership whose bound is still open ([Membership is decided at
materialization](#membership-is-decided-at-materialization)). It stamps nothing. What it decides for
each use (`Plan`) is the specialization that serves it, or that its instantiation did not resolve,
and the errors it raises are reported when the stamp pass reaches their nodes.

The **stamp pass** is the walk over the graph the write pass leaves. It resolves children before the
enclosing expression and stamps each node's type, fills binder slots, rebuilds a generalized `let`
around its specializations, and checks each definition alone after its last use. A use is served by
the write pass's specialization (`stamp_use`). The first use the pass reaches stamps the clone, in
the definition's scope, and the clone's errors are held for the uses it serves. Every read
sees the graph the end of inference sees, so a parent reads the types its children were stamped
with, and no read depends on which pins ran before it. The pass is one read of that graph, and its
compactions share one walk state ([Compaction traversal cost](#compaction-traversal-cost)).

Resolving a type copies the terms it holds, and a substitution acting on one makes a new term.
The stamp pass rewrites these copies as the write pass rewrites the tree (`rewrites_here`). A use
in such a copy is served by the specialization of the use it copies: the one with its
instantiation, or one its key shares. One that neither serves panics: it would need a
specialization the write pass never made.

#### Generalization reduces native constraints

The checked type is a root of the solver's constraint graph. Generalization can
eliminate an internal variable by an equivalence on the relations it reaches. A direct variable endpoint remains an incidence when its bound carries a
substitution. The substitution's payloads are ordinary uses of the types they hold.
The type of a binder comes from its own occurrence. Emission mints a written type's binders
after lexical resolution and before typing its predicates or holes. Two annotations can use
one alias without sharing live index domains. Free references in the alias still name what
its declaration resolved them to.
An internal variable can take a lower relation as its witness if the other lowers are below
that witness by retained relations. The dual rule uses an upper relation below every other upper.
The proof composes stored bounds at equal typed views of each intermediate endpoint.
A uniform bound can enter that proof at a recorded typed instance of its holder.
Its other endpoint reads only names in the holder's scope. The search continues at a matching
incidence of the instantiated type.
A structural bound can serve as the endpoint of this proof. For a structural lower bound, the
search starts from the variable witness and follows its lower bounds at their typed instances.
The eliminated endpoint's frame must be invertible. The witness's frame may apply a family to
terms. Every name the witness can read in that frame must be in the eliminated variable's
telescope. The kind constraints and witness scopes must agree. A scope with no witness binders
adds no names to that comparison.
An unconstrained kind owned only by the eliminated variable can take the witness's kind.
An unindexed type parameter can witness a family declared under collection witnesses.
Two families can also use the same kind at the same formal indices. In both cases
the variance check requires the bound at every index. The chosen kind must be the
only remaining neighbor of the private component. Every alias that takes that kind
must have its names in scope and leave it unchanged through each comparison.
The other private kinds may take it too if they meet the same conditions.

For example, two families at `k` can both contribute to a private upper bound
outside the scope of `k`. The upper bound can admit all ranges when it has no
pin or range evidence of its own, every crossing constraint contributes into it,
and it shares no witness names with the families. It need not name `k`. A lower
bound could supply a range to the families, so this argument would fail.
Generalization reads lexical index types alongside the retained constraints when checking kind and
suspension uses, including the dependencies of the index types themselves. A family declaration
and a comparison both form a telescope closed over those typed dependencies.
A mutable place and an opaque snapshot of its value bind different names. A
constraint that reads the snapshot can need its value as an index even when
the identity of the storage never indexes a family. Generalization considers
the two separately. It starts by omitting places and the names of local
definitions, then restores every name a surviving constraint or domain reads.
An opaque definition supplies a name and its type. Its expression remains
unavailable for substitution. A join over an omitted index leaves the
comparison when the projected endpoint no longer uses that name.
A cached suspension outside both walks leaves the source eligible for elimination.
A trait, ordering or pointwise subtype premise can omit an unread binder when its domain has
a known inhabitant.
A nonempty index range supplies an inhabitant independently of the arguments. A possibly empty
domain requires a value from the enclosing scope, such as a lookup at a key already in scope.
An internal variable can also take a witness respelled into its scope when every incident bound
relates the same two views. The two scopes must be in the same witness-name class and the
respelling must target the internal variable's scope. The surviving kind retains the original
kind constraints through its recorded edge. Generalization reads that edge in the same frame
as subtyping, through `Bound::render_comparison`.
The eliminated endpoint's substitutions
must preserve subtyping for every type in its scope; joins and witness operations may require
additional premises. Each incidence composes the witness's substitution into the original
scope with its own endpoint substitution.
A non-invertible application does not identify the whole variable with its instance. A scoped
self-relation prevents this elimination: a lower or upper witness need not satisfy it.
Mutual subtyping in the same typed scope identifies variables, including variables the body reads.
Both variables must be generalized at the same boundary. Their levels within that boundary can
differ. The two directions can relate a family to its copy under a binder rename. The rename must
match their index telescopes, including the index types. Two aligned index types agree if
unconditional bounds establish subtyping in both directions in the variable's own scope.
A cycle of such relations proves equality of all of its families at corresponding indices.
For renamed families, each function kind has its own representative. A path may pass through
families of another kind while their range constraints remain attached to those families. The
eliminated variable's subtype premises then constrain the representative at the renamed indices.
The representative's index types must remain expressible after the replacement. A refinement's
suspension retains its defining equality when a proxy joins the same variable class. The equality
selects the suspension's source, and the class keeps its other subtype bounds.
A view still needed by a premise follows its defining equalities to the lexical source before
projecting the view. The source family is applied at the view's indices, where the refinement
binds its element. Each retained premise is read in its own scope. A reflexive comparison
disappears before it needs a premise scope.
When a function result has a single source and no independent demand, its type can take that
source directly. A compute codomain read only as the result can take the input variable as its
lower witness when the comparison needs no substitution on the input. A type inside the source can be
substituted when matching lower and upper bounds determine it. This also applies to an invariant
type argument. Each source's term
substitution is applied in its recorded scope. The result must fit the function's scope and
preserve the constraints on kinds, capabilities and proofs.
A closed bound can determine a covariant collection element type under a sum's witness binders.
Generalization verifies that the comparison covers every declared index and that the element type's
kind has no separate uses. The collection still carries its witnesses.
An ordinary subtype comparison with a non-function type establishes that its other endpoint
cannot be a function. A pointwise comparison establishes this over a type family's whole
domain when it ranges over each declared index at the declared type. The fact follows through
parameter comparisons and can discharge unobserved function-kind bindings. Projection can
forward between two parameters with this evidence while retaining their structural bounds.
The remaining variables become parameters of a `PolyType`. A variable with value indices becomes
a family over their types. Generalization keeps a function parameter or a local value
as an index when a retained constraint or another index type reads it. The inventory restores
those reads and follows their dependencies to a fixed point. It tracks a mutable place and
the value read from it separately. A local definition types the reads of its name in both a
type let and a substitution on a comparison. A separate use of the definition outside that
scope still constrains its type.
A captured variable can acquire bounds later, so the check counts its original scope as
read. A substitution reads the values in its images. Its source names belong to the endpoint.
In `WriteCell(stock[k])`, the value `k` can index a family. The name `stock` identifies a place.
An instance carries place names and channel domain identities separately from value indices.

A positional reference keeps the
function's parameter indices available to the constraints that use it. A pointwise subtype premise
holds both endpoints under one telescope of index binders. Replaying the premise records those
binders' instantiated domains for later generalization. Transport of a type family renames the
index domains to the copy's binders before recording the domains and transporting its body. The
scheme inventory follows the index domains, including proofs in their refinements, before it assigns
premise indices. If both endpoints rename the same
local binders to refinement element indices, the premise can quantify those binders in their
lexical scope when the rename is invertible and capture-free. An unconditional subtype premise
connects two types under their endpoint substitutions. A closed atomic endpoint can be moved
back across a witness rename when the rename is injective and its targets do not capture another
witness in the variable's scope. This makes both directions of a closed equality available in
the same scope. A witness respelling uses a kind proxy's
binder owner when the two share their witness positions and arity. A kind with zero binders needs no respelling. The basis composes
premises at equal endpoints in the same typed telescope. A function's parameter names
can differ between two such endpoints. The argument references are indices, so the
comparison keeps their positions, the parameter count, kinds and capability operands.
The scheme retains the spelling of the first endpoint. A premise with no index binders uses the
ambient telescope, including when it carries endpoint substitutions. The basis keeps a cycle
through each strongly connected component and the transitive reduction of the component graph.
A lower bound can establish equality on its own. In `Int <: T`, the bound covers
every integer and `Int` has no proper supertype. The same holds for other whole
atoms. A bounded range or a refinement can still widen. Equality applies even
when a trait reads `T`. If a component equates two distinct whole atoms, resolution needs
both contributions to report the conflict. Neither can stand for the component.
When an operand of a `Join` is a whole atom, a demand for that atom as the output follows
from the operand alone. The other operands must still join with it.
A closed comparison can discharge under a substitution
when neither endpoint reads any of its mappings.
A pointwise equality can define a family using an equivalent family with fewer indices.
The same graph proves equalities under local definitions. For example, suppose
`F(xs, k) <: 0..4` holds for every collection and key, and `0..4 <: F(xs, k)` holds
where `xs` is the collection a comprehension iterates. The result at that collection
can use `0..4`. At another collection the upper bound alone would also admit a
smaller range. The reduction checks each application against the local definitions
that justify an equality there. It can drop the family only when one assignment
satisfies every remaining use and kind constraint.

Declaration order follows these dependencies as well as the types of the indices and the
existing definitions, so an independent witness need not have been encountered first.
Generalization records witness scopes that can bind a witness. When equality supplies a
family's replacement, the same reduction checks which function-kind constraints the replacement
must preserve. Several aliases can discharge a private kind component together when its
retained boundary supplies its pin and range constraints.
A variable that occurs only as an input can take its sole upper bound. The dual
holds for an output with one lower bound. When the bound is a capture, the
replacement keeps the captured variable itself. A kind comparison across levels
can have one incidence on the local kind and another through its proxy at the
capture's level. Both can leave with the alias only when the proxy serves that
comparison alone and no other premise needs the local kind or its witnesses.
An unframed bound can establish that a capture is a tuple, for example,
without choosing between the refinements of its elements. No function kind
can arrive through that comparison. A group of unpinned proxies without
witnesses can relay such a capture through several levels. The whole group
must have no inputs beyond its owners and the known non-function captures.
A separate bound or witness keeps the group. This proof survives elimination
of an intermediate proxy. Reads in a kind comparison's substitution count as
observations of the kinds they name.
A premise also holds under a telescope that includes its binders in order with equal domains.
A defining equality can replace an occurrence under a typed renaming of its indices
in a larger telescope. For example, a definition of a collection's plain view
at `xs` still applies inside a loop that also binds a key of `xs`. The definition
carries the projection of the collection's witnesses into that comparison.
A pointwise comparison under transparent definitions can be used at an application whose
arguments supply those definitions. Extremal bounds and equalities use the same scoped
comparison of the actual arguments. Both the argument and the instantiated definition are
compared in normal form under the application's definitions, as collection projections and
refinements are.
An inferred input type on a computation used in a stored expression can narrow
when its argument has a closed type or is typed by a captured variable.
The replacement must give that same type at the call, including the identity
of a captured variable. For example, the projection in `p.0` can take the tuple type of
`p` when the comparison with the open tuple still holds. A data function's
key type remains invariant.
At closed operands an unconditional instance can determine an associated type even when
a held term needs the proof to call the method. For example, the integer addition instance
turns `r::Output <: T(k)` into `Int <: T(k)` under the same binders. The call still names
`r`. A fixed proof without further bounds or effects needs no local value quantifiers.
An inferred proof can leave the scheme once no held term or capability premise reads it.
Another binder of the same type can supply a value for an unused binder, even when
the type may be empty in some instantiations. For a trait or pointwise subtype premise,
the call can supply that value directly or an unconditional collection bound can supply
it at a key already in scope. The collection and key used as evidence remain in scope.
For example, an argument of type `X` allows `forall (x: X) F <: X => Int` to become
`F <: X => Int`. The declaration of `X` then precedes `F`, as do the declarations of
any inferred clause families in the bound. Written parameters retain their relative order.
When a value only supplies the same argument to local families, they can all restrict
that argument to a value supplied by the call. Generalization drops the corresponding
indices together after checking the remaining type and term reads.
A comparison against the plain data view of a bound collection determines its key type,
since the data domain is invariant. Generalization can replace a private family in that
domain with the key projection of the collection value wherever the family occurs,
including the result. A loop and a lookup can each introduce a family for the keys
of the same collection `c`. If an argument has one family as its type and its slot
expects the other, replacing both with `Keys(c)` preserves the application.
Generalization checks these substitutions together in declaration order. A one-way
bound between the families alone cannot establish their equality. Pointwise
comparisons remain in the scheme with the substituted types until proved.
An independent definition or a demand through a substitution can keep a family
explicit.

A proven lookup of an abstract argument has two consequences. The key belongs to
`Keys(g)`, and the result has type `Element(g, k)`. The latter is the same family that
ranges over a collection's values in `Codomain`. An ordinary subtype comparison can
constrain its result at the actual key. A demand for `Int` at `0` therefore leaves
`Element(g, 0) <: Int` and allows other keys and other element types at those keys.

The key comparison survives independently when the result is unused. When the result or
a premise retains the lookup, forming that type already requires the same comparison.
Generalization removes the duplicate after projecting the result. A premise over the
function's inputs closes under the function binder only when its binder identities and
their types agree with the inputs. At a call the argument supplies those values. Checking
a function against an annotation uses fresh formal values of the stated input types.

This applies to trait operands too. In `g[k]! + g[j]!`, `Addable` reads both elements.
When its associated type alone supplies the result, the scheme returns that member.
A written requirement over those operands also establishes the two key comparisons in
the body. When checking an alias, an input type may still be an inference variable.
A pending comparison keeps the key types proved for that same collection until its
lower endpoint is known.

A lookup checks the declared key type at the call. When two parameters share a
type, the first argument's singleton type alone cannot establish the bound for
both. The key term still selects the result. For a plain collection each lookup
uses the same invariant domain, even if the key types are narrower.

The keys of a comprehension over an abstract iterable
come from the collection its instance supplies. An annotation can state the inferred
`Keys(r::elements(xs))` since a nominal `xs` may have no keys of its own. The term in the
projection uses the named requirement `r`. Inference checks the call under the same value
binders as a family argument.
When a use has the collection's type under a term substitution, the solver follows the
matching lower and upper bounds back to that type. It applies the substitution to the
domain and projects the witnesses through the collection at this use.
When a retained trait premise supplies the collection's data shape, the projected comparison
can supply the exact lookup as a pointwise bound on its result family. Its index must be a key
of that same collection value. The usual bound projection checks whether the family's other
uses can take that bound. The lookup retains the witnesses of the value at the key.

The least type a trait's associated position can supply is the instance's actual type.
A retained trait requirement repeats a closed lower bound the solver deposited directly
on the member's own position. Generalization omits that copy. It keeps independent
producers, bounds merged from another variable and contributions carrying a substitution
or a result refinement. When the other reads of a private associated demand occur only
in the result at the same arguments, covariant quantified domains and the typed terms
reading those binders, they can all use the actual member.
A method reference and its signature both record types supplied by the same proof.
Generalization checks those types against the proof at the reference's binders, including
references held by type `let` definitions. The same scoped read check verifies each family
application at its substituted domains.
This includes the family of key types in an ordering requirement. Restricting its
collection domain still checks the keys of every value the associated type supplies.
An exact member family uses the values that determine the trait operands. Its proof can
retain further quantifiers when their ranges may be empty. A uniform bound on the lookup
results of a collection member becomes a bound on that member's data codomain.
Instantiating a quantified premise carries each binder's domain through the same
correspondence as the preceding binders. A function ascription supplies its declared input to
the use before proving the use's trait premises, so a qualified member can use the proof that
answers at that input when comparing the two contracts. The input can supply names from
the caller's scope and type parameters at the same level as the callee's. The copy uses
the source definition's parameter inventory, including its nested definitions, to
distinguish these parameters from the ones to instantiate.
When a quantified assumption answers a trait call at its indices, the exported premise uses the
assumption's operands. The graph keeps the comparisons that established the operand types.
The basis can use a pointwise family premise at recorded arguments whose types match the
instantiated domains. Both endpoints of the resulting comparison must already be present
in that telescope.
The basis removes a comparison when retained premises give a path in its own telescope.
The ordinary subtype rules can also prove a compound comparison from its component
judgments. In a generalized graph the comparison reads the retained pointwise subtype
premises at their typed arguments and the native capability premises in place of recording
new bounds. Each proof excludes the comparison itself and any previously removed premises.
Guarded premises retain their guards and are deduplicated.
A retained `Join` emits each alternative below its named output in its own typed scope.
An independent contribution to the output must fit the join of the alternatives.
Checking this comparison reads the contributions on each side. Recording the current
join as a permanent upper bound would also constrain later contributions from the
alternatives themselves.
Generalization uses the matching comparisons when choosing the subtype basis and then omits
them from the scheme. Independent function-kind frames remain available for replay.
In `F(x) <: B`, an instance of `F` shares its function kind with the family. The solver
adds the upper bound to the instance and follows its lower bound back to `F` at `x`.
This supplies both the upper kind bound and the lower kind bound at that argument.
The same holds for `F(x) <: B(y)` when `y` is the declared index of `B`. Applying
`B` at that index uses the identity substitution and gives its own variable.
Generalization checks the argument against the current declaration of `F`, just as
instantiation does. When the argument is a variable and the domains have become
equal, the instance renames the formal. This supplies the earlier substitution of
that variable as a value in the forward direction. A bound at a different argument
remains independent.

When the lower endpoint leaves a scope by joining over its indices, the solver
also carries that join on the lower kind bound. At the families' own indices this
reproduces the kind comparison if the upper endpoint needs no substitution.
In `B <: F(x)` the solver can put the upper bound on `B` without following the instance's
bounds, so the scheme retains the comparison at `x`.

A join with a named result supplies the function-kind comparison from each alternative
to the result. This holds for ordinary parameters and for families that read their full
declared indices in the same scope. Comparisons carrying substitutions stay explicit.
When only the existence of a join matters, a common upper bound suffices if all its
subtypes can join. Closed atoms have this property, as do closed tuples whose components
have it. A record bound such as `{x: Int}` leaves room for a common extra field `y`
whose types conflict. The join check then stays on the original alternatives.
After projection, a compute result parameter used only in the result and its sole unconditional
lower bound can take that bound at its declared indices. The parameter's kind binding must have
no other uses or witnesses. If the parameter has a kind constraint, the lower type must supply
that kind. Generalization follows the same rule through a chain of parameters, applies each
bound at the codomain's arguments, and preserves the type lets that scope those arguments.
A bound can bring its own witness binders along. A witness reference outside the bound's scope
prevents the move.
For a collection in a covariant position, a single unframed lower sum supplies the witness
range when the collection and that premise are the kind's only uses. The range takes the
collection's witness names in order.
A caller can widen the resulting codomain by subtyping.
A family read only in inferred expression types can use a single closed lower bound as its
witness. Each member of its equality class must have only subtype bounds, no independent kind
or witness constraints, and no declared type reads. The lower bound holds over the family's whole
scope, and the family has no upper bounds. Generalization substitutes the witness in those type
slots.
A bound throughout a variable's scope entails its instance at a typed argument. Generalization
uses the bound's substitution to check that the instance relates the same typed endpoints.
A strongly connected component of comparisons establishes equality of its types at the
component's typed indices. Generalization uses the same graph for finding definitions and reducing
subtype premises. A parameter can take another type in its component as its definition when the
equality holds at all of its declared indices. A parameter with no indices needs an equality in
the ambient telescope. In an identity frame a closed definition brings no witness scopes.
An existential parameter read only at covariant positions apart from one lower bound can take
that bound as its definition. The contravariant case takes the upper bound. The witness can be
a closed type, an earlier ordinary parameter at its typed arguments, or a type built from
earlier declarations. It must fit the bound's scope and supply the eliminated parameter's
kind without identifying distinct kind declarations. An upper bound that admits different
tuple widths or sets of variant tags stays a constraint. The specializer needs the width and
tags of the argument at the call.
For an exact substitution a family's bound must cover all its declared index domains.
The lower endpoint of an unconditional subtype premise is covariant and the upper
endpoint is contravariant.

**Strengthening an inferred contract.** Once the exact rules reach a fixed point,
the reducer can restrict a generated family. Each restriction gives a witness for
the original family. It can reject a call or lose a refinement at a particular input.
The reducer leaves written families alone and resumes exact reduction after each
strengthening.

* `strengthen_private_family_bounds` can require the same upper bound at every
  index of a generated family whose remaining occurrences are contravariant.
  The bound can be a closed type or an independent ordinary type parameter.
  For example, requiring a callback to return `Int` throughout its domain
  excludes callbacks that return `Int` only at the indices the body uses.
  A bound on the result of joining contributions can likewise be required at
  each index of a private family. This can exclude a value at a key that
  never contributes. The bound must be closed and its subtypes must always
  admit a join, as integers do. A shared record bound can hide incompatible
  extra fields.
  In the other direction, a private family with a single lower bound at
  all its indices can take that capture when the capture cannot be a function.
  The family must have no independent bounds or kind and must be absent
  from the structure of the signature. The substitution reaches the types
  of stored terms and every premise. This can require a trait on the captured
  type where a wider type would also have served.
* `strengthen_local_indices` can remove an index supplied by a local definition
  in a type or a comparison, or by an input that a lower bound joins over on
  leaving its scope.
  For example, the value `v` in a `match` arm can select a callback result
  `F(v)`. A constant family gives one result type for every `v`. Before removing
  the quantifier from a comparison, the reducer checks for other reads of `v`,
  including reads in later domains and trait operands. A type-only trait can
  quantify its own key `k` to read `Element(c, k)` even when a loop accumulates
  every result of addition in one type. An operator such as `r ^* r` copies
  the value `r` into the result predicate, so that result still needs the
  binder. Comparisons that quantify `v` independently keep their own scope.
  Removing a quantifier can impose an extra constraint if the domain is empty.
  A type let that binds the family's own index stays in scope until the
  solution no longer needs it.
* `strengthen_unused_trait_scopes` can require a type-only trait once at the call
  when neither its operands nor its associated types read any quantified value.
  In a loop that adds a constant to an accumulator, the addition then needs an
  instance even for an empty collection. The loop's ordering condition still
  depends on the keys. Written requirements keep their scopes.

For example, `f(f(v))` can have result `let y = f(v) in W(y)`. Choosing a constant
family `W(y) = C` removes the need to name `y`. The first call must then return
a value in the second call's domain `B`. Requiring that bound throughout the
first call's domain `A` gives two demands on `f`, `A => B` and `B => C`.
The calls still have their own requirements and effects. An input of singleton
type can determine both results. For an arbitrary integer `v`, the two arrows
can lose the proof that applying increment twice gives `v + 2`. A direct call
`f(v)` can keep its result family at the public argument `v`.

In `(f: ((k: A) => B(k)), x: X) => B(x)` with `X <: A`, the term `x` in `B(x)` carries
type `X`. Substituting `A` for `X` widens both the function parameter and that typed read.
The substitution must leave every application well typed at the family's declared domains,
including domains that depend on earlier arguments. The same check applies when a lower
bound narrows a quantified domain. The occurrence count includes a shared term's type once
and checks that all uses of that term belong to the region being rewritten.

An inferred family does not need an index whose domain admits only one value. Its remaining
index domains are read at that value, and a pointwise definition replaces every application
by the family with fewer indices.

A later argument can supply a family at an earlier argument's value. In
`(x: Int, f: ((k: Int) => F(x, k))) => F(x, x)` every use of the first index is at
`x`. The caller supplies `f` at that one value, so it can supply `G(k) = F(x, k)`.
Conversely any `G` gives a family constant in its first index. The result is
`(x: Int, f: ((k: Int) => G(k))) => G(x)`. The check puts the parameter list and the
result in the same scope. It considers all families at the same argument together.
For example, removing `f` from both `A(f)` and `G(f, x: A(f))` leaves `G(x: A)`
with a well-scoped domain. A use at another value, a remaining domain that reads
the value, or an access keyed by it keeps the index. A correspondence between key
names alone makes no access.

An index used uniformly in a quantified bound and the result can leave both together.
For example, `forall (r: R) R <: {outer: {name: F(r)}}` supplies the result `F(r)` of a
function taking `r: R`. Restrict the bound to the supplied argument. Conversely a single
field type satisfies the original bound by choosing a constant family. The reducer compares
the result at the parameter's name with the occurrences in the premises. A read of the
quantified value outside the eliminated indices keeps the quantifier.
A requirement evaluated at the function arguments can still read the argument directly.
In `f(f(v)) if c else 0`, the join needs the result of the second call.
Checking the callback bounds first lets both branches contribute before the
solver checks the output of the join. With the two arrows above the join
has operands `C` and `{Int where _ == 0}`.

The type of a raised exception has the variance of its function's capability set, and the
type in a premise contributing an exception to a capability variable is covariant. Projection
uses those positions with the same occurrence check as the ordinary type positions.
A pointwise alias can keep a shared function kind through the family it names.
A key projection can keep that kind through the collection domain's declaration
when their witness scopes agree. It still reads the witnesses from the collection value.
An open definition must share the family's witness scopes. An equality under transparent let definitions also applies where its actual
arguments satisfy those definitions. Generalization substitutes the equal type at those uses and
keeps the parameter and its premises while other parts of the scheme read them.
A view with no enclosing witness scope projects its witnesses through the collection value.
A projection of an enclosing kind's witnesses preserves the family's function kind and witness
placement, as a suspension does. Its defining equation carries the projection and any renaming
of the value binders. A subsequent alias can read that kind and scope through the definition.
The kind component must admit the projection described below, or the defining type must have
no function kind at its root.
In the latter case independent kind relations remain in the scheme without a binding to the
defined family. The basis contracts defining equalities onto their defining types.
A definition with a term substitution can replace each application of its family. Generalization
applies the definition's frame, then substitutes the arguments for the indices the defining type
can read. It substitutes the type throughout the scheme, including parameter bounds, held terms,
comparisons, and the types carried by kind and capability premises. It then removes the family
declaration and its defining equality. If substitution shortens a comparison's telescope,
the same equality proof can identify a family that is now covered at every index.
Families equal to the same witness projection throughout the same
telescope share one definition. That definition retains its defining premise while a type,
premise, or another retained definition reads the family.
A component of private kind variables with at most one neighbor outside the component
cannot contribute independent witness ranges to that neighbor. A range walk through the
component would have to return to the same kind. When the component has a neighbor, its pin
must cover the component's pins before generalization removes it. A concrete bound or
construction supplies evidence of its own and retains the kinds it names. Binder-owner connections
also count toward the boundary, since another kind can read the owner's witness names through a
proxy.
Retained frames and binder owners can also make a kind observable.
An upper edge can deliver lower witness bounds to its target when the target moves shallower.
A path of lower edges in the same direction preserves agreement and level lowering, but
carries upper witness bounds. A reduction must preserve both the path used to lower levels
and the delivery of range bounds under the resulting levels.

Kinding premises hold a type and a kind under typed binders. Trait premises name the original
operand and associated types. Equal trait premises share one index; each associated effect
parameter names that premise. A call in a type's held term names its premise by index.
Instantiation allocates every obligation before emitting any premises and binds each reference
to that instance's obligation.
An answered structural `Iterable` watch adds no premise when whole-scope upper bounds lead
from its operand to a known collection. The associated result already has the subtype edge
the rule emitted. Subtype reduction checks the retained watches when it selects a replacement
for a variable. A call in a held term still names the premise that supplies its proof.

A use instantiates the parameters once, shared by the body and the premises. Ordinary constraint
emission records the premises in the caller's solver. Capture identities stay shared.
Diagnostic materialization renders the scheme and does not construct its constraints.

A subtype premise keeps the definitions its refinement comparisons can unfold, along with
their dependencies. A projection or family application reads its operand in the type's own
`let`s and substitution frame. A premise's scope can use a comparison from another scope
when it holds that comparison's binder types and lexical definitions.

Instantiation gives the lexical definitions the same copied names as their uses before any
of the subtype premises are drawn. The premise compares its types and guard through the scope's
`let` exits, so any bounds it records carry the definitions outside the comparison. Closing a
bound can bring another binder into scope, where refinements can read its definition.

A function-kind parameter declares a pin (possibly unpinned) and any names of
its witness binders. Its declaration has no solver home. An indexed type parameter keeps its
formal names alongside their domains. Its kind binding states the kind of its value and the
kind-dependent or written witness scopes it may read. Generalization can remove a private kind
whose telescope includes the definition and the parameter's indices when no independent fact
observes its other scope or witness ranges. A pin supplied by an ordinary, pointwise function
type comparison needs no separate kind declaration either.
Instantiation supplies the default kind in the caller's scope under the copied indices.
Each family application supplies the arguments for those indices.
An index domain is scoped under just the preceding indices of its declaration.
A result barrier has a separate premise that scopes the private reads in its bounds. The
result parameter has no private indices. Generalization retains a private binder only where
the scheme can still read it. When no private reads remain, the bounds become ordinary
subtype premises and participate in the next round of reduction. Otherwise an instance
allocates a fresh barrier and re-emits the bounds in that scope.
Subtyping two function types or recording a type-variable bound relates the kinds at their
endpoints. Each variable kind records the other kind under the bound's substitution for that
endpoint. At the holder of a type-variable bound, the kind reads the same scoped bound that
subtype checking records. The kind premises retain the direction of these edges. A kind pinned
to a plain collection or a compute function has no witness ranges to transport across its edges.
Generalization visits the substitutions that its kind premises retain. Edges for other kinds
retain the correspondence between their contexts. Construction premises state the sources of a
collection, in generator order.
An instance allocates every declared kind and its binders, then records the relations with
the caller's solver. A kind's frames can read local value binders that occur nowhere in the
ordinary subtype premises. The kind scheme declares each of their types once. Instantiation
gives them the same copied names as the frames before recording the relations. A kind edge
delivers range bounds to its shallower endpoint in that endpoint's scope. Lowering updates
the levels of all reachable kinds before delivering
range bounds on newly crossing edges. An identity edge within the same scope delivers
directly when the receiver has no edge to the source's proxy on that side. Each edge resumes
after its previously delivered bounds. A declaration with no initial bounds can therefore
receive witness ranges after instantiation. Kind projection must preserve the delivery path
in addition to the component's agreement.
The variable edges of a locally quantified class pinned to plain or
compute carry kind agreement. A chain through the kinds used by the scheme preserves this
agreement. Kind declarations that supply evidence and relations to captured kinds stay in
the class. A private kind vertex with only reciprocal identity-framed variable
edges, no pin, binders or construction, can be removed when replacing its edges preserves
both directed contribution reachability and undirected kind connectivity. Reciprocal
identity-framed kind relations then use the same reachability basis as subtype premises.
The scheme stores a reciprocal identity relation between its declared kinds once. Replay
records both incidences in their original positions.
An unguarded subtype premise supplies a kind incidence when its owner has an identity
frame and the other endpoint supplies the recorded kind frame. The scheme stores the
incidence's replay position with a reference to that premise. Instantiation reads the
declared kinds and frame at that position, before checking the subtype premises. A rewrite
that changes a premise first restores the kind incidences it supplies.

Capability parameters declare capability sets at a scope. A capability premise states a
contribution, an upper limit, a filtered flow, an open input, an input proxy, or the effect
associated with a trait premise. The solver retains the incidence of each generating flow at
both endpoints. Composed paths and pushed items implement propagation; generalization does not
retain them. Trait instance selection contributes evidence to its effect variable. A uniquely
determined source for that effect, including the effect parameter of an in-scope assumption,
supplies it through an ordinary generating flow. Otherwise the generalized effect relation
names the trait premise and the associated effect of that premise.

A parameter declared for a trait proof's named member stands for the exact type selected by
that proof. The selected answer contributes both bounds on that parameter. An ordinary
associated-type comparison requires the selected answer to be below its stated bound.

A conditional ordering premise declares a proof identity and its typed operands. Multiple
operand views can name the same proof. The enclosing function's clause can declare the proof
when its single view matches the canonical operands and needs no separate iteration source or
assumptions. Instantiation allocates the proof identities before transporting their operands and
registers the instantiated premises with the ordinary ordering check. The defining run's
decision does not carry into a use.

An identity-framed capability flow component uses the same graph projection and reachability
basis as identity-framed kind and subtype relations. A capability edge imposes only directed
reachability. A kind edge also imposes undirected pin connectivity. Generalization retains the
capability variables read by the whole scheme, including terms in subtype substitutions and
associated types in trait premises. Upper limits, input proxies, and filters that change
admission also retain the variables they read. A flow that preserves the capability can bypass
a private variable when its telescope contains the entire telescope of the source or the
target. Every place a capability could name at both ends is in scope along the resulting path.
The bypass carries the last call site along the path. A cycle that would collapse to a
self-flow retains its relay when the cycle changes the site. Generalization reduces unlocated
transitive flows within each scope.
An edge into a deeper variable pushes through an input proxy at the source's level.
The scheme records the original edge. Replaying that edge supplies any proxies its new levels
require. An extruded type can also expose the proxy as an input in its own right. In that case,
the scheme records the flow from the proxy to the original and the relation between their
open-input markers. This holds in either order of extrusion and propagation. If the markers
agree, their relation adds no condition when translating the graph into ordinary clauses.

An arrow with a settled compute or plain collection kind and no witness names carries
that kind directly. A concrete bound giving it that pin adds no premise. Relations between
the remaining kind variables specify which kinds agree when instantiated. In particular,
an undecided kind can still transport witness ranges through an intermediate scope.

Calls through the same inferred function share a capability family when the parameter
counts and domains agree. Each call applies the family to its own arguments. In
`f(f(x))`, the intermediate result can have a different type from `x`, so the two
calls can require families with different index domains.

When a component is expressible in ordinary clauses, generalization records the same
capability clauses that annotation lowering produces, including the clauses of functions
in unscoped trait operands and associated bounds. An exact callback clause checks what
a caller supplies and provides the declared set, even when the definition never calls the
callback. A filtered parameter occurrence retains the exclusions on its incoming paths.
The effect from two paths naming one unquantified trait premise and member is one clause
parameter. A separate upper limit remains a premise unless it follows from the retained
contributions.
The capabilities of evaluating a held expression can use the same clauses when both
positions receive the same facts and parameter applications. For example, in `f(f(x))`
the inner call reads the first callback clause at `x`. Instantiation links this read
to the parameter supplying that clause. The read introduces no input. A function type
inside the expression can itself accept evidence, so replacing its two positions with
a single set still requires that set to be fixed.

**Planned:** Upper limits that admit instantiated clause parameters require a native admission
relation. Generalization must also cover the witness context when an internal written sum is
absent from the retained type or premises, non-term subtype scope morphisms, quantified trait
proof applications, nested quantified scopes, and the lexical facts under which bounds hold.
Projection of nonidentity morphisms and concrete witness ranges is not yet minimized.
Generalization must preserve these premises before discarding the historical records. A
definition-local solver handle in a generalized type is an invalid scheme.

#### A name of a generalized binding

`should_generalize` also admits a `let` whose right-hand side is a `Var` naming a generalized
binding, `g = f` ([chl-spec.md, "6.10 Polymorphic types"](../../../docs/chl-spec.md#610-polymorphic-types)).
Emission instantiates `f`'s scheme inside `g`'s right-hand side, one level up, so `g`'s type holds
variables above the binding level and `f`'s obligations ride them, and `scoped_let` generalizes it
as it does a function definition. A use of `g` specializes a clone of `Var f`, and the clone's walk
specializes `f`: the path a generalized function used only inside another generalized definition
takes. `g`'s `let` rebuilds as `let g₁ = f₁ in …`, an ordinary monomorphic binding.

Whether the `Var` names a generalized binding is asked of the scope, which records it, rather than
inferred from the levels of the type the use instantiates. Emission reads `Binding::generalized`;
the coalesce walk asks whether the name resolves to a specialization frame (`lookup_generalized`).

#### A monomorphic binding's variables sit at its level

A `let` that `scoped_let` does not generalize is bound at its type as seen from the binding's level
(`lower_levels` in `infer/solver/constrain.rs`): every variable the type reaches moves down to that
level, transitively through bounds, kinds and capability edges, and a declared feed's channel name
is at that level too. A capability variable moves with each deeper variable an edge stored on it
reaches and with the types its capabilities name (`lower_var_levels`), so an edge stored on
a variable still names nothing deeper than it. The right-hand side is emitted one level up, where a
generalized sibling's is, so without the move the sibling's scheme would quantify the binding's
variables and each of the sibling's uses would get a disconnected copy: beside `out: Feed(_)`, every
call of `def put(x): out << x` would feed a channel of its own. Bound at its own level, the binding
is one type every use shares, the sibling's included, and a type parameter reaching it escapes
([type-parameters.md, "Levels"](type-parameters.md#levels)).

#### Checking a definition alone

Every generalized definition is checked alone before its binding is dropped.
`typecheck_discarded_definition` coalesces it in its definition-site scope, with its quantified
variables flexible. The tree keeps only the definition's specializations, and the stamp pass keeps
the coalesced definition for the place checks (`CoalesceCtx::checked_alone`). A used definition is
checked after its last use is specialized, since coalescing it in place overwrites the
bound-bearing variables its clones freshen from; an unused one has no clones.

Emission already visits the body. It can reject a conflict with a concrete type immediately.
Other errors require reading several bounds together: `λ a → (a.0, a.foo)` demands both a tuple
and a named record from one parameter. Resolving the definition detects that conflict even without
a call site.

Emission stops at its first error, which can be a call of such a definition: `f(True, 2)` against
`def f(c, a)` reading `a.0` and `a.foo` fails where `Int` meets `a`'s demands, before any definition
is checked alone. So a failing call of a generalized definition first resolves the definition's
type (`Typing::definition_alone_error`); when that fails, the definition's error is reported, at
the `let` that binds it, in place of the call's.

The definition can retain unresolved positions because no use supplies their types. That residue
is tolerated during inference. The place checks read the definition (below), and an unresolved
position is neither a place nor a function, so no place rule reads it; it is not evidence that a
surviving unresolved function can pass strict compilation checks.

The place rules hold of every definition, whether or not a use clones it. `check_places` reads the
tree a run hands back, which holds the clones, and each definition checked alone, settled as the
tree is (`coalesce_pass`). A definition reads places declared outside it. Every binder is bound at
one site ([Every binder is bound in one place](#every-binder-is-bound-in-one-place)), so one map
from each name to its place's kind serves the tree and every definition. An unresolved position is
neither a place nor a function, so no place rule reads it in the definition; each use's clone
reads the type that use gives it. A defect the definition and its clones both raise has one source
position, and reporting merges errors of one defect at one position (`Blame::infer` in
`src/ccl/context.rs`), so it is reported once.

An error is the definition's or a use's
([chl-spec.md, "A use that checks compiles"](../../../docs/chl-spec.md#a-use-that-checks-compiles)),
and a specialization's errors can be either. An error a specialization raises after its pin
succeeds is held on the frame (`SpecializeFrame::held`) until the definition is checked alone. If
the check raises it too, at the node the specialization's node copies or as the same defect, it is
the definition's and is reported once, there. Otherwise it is the use's and is reported once, at
the use, labelled where the body failed: `def f(c, a): x = a if c else "s"` is sound alone, and a
use at `Int` fails at the join, which the signature does not show, so the pin succeeds. A use that
shares a specialization through the memo holds that specialization's errors too, since its types
are the same.

A use inside another specialization's clone is a copy of a use in the enclosing definition's body,
and has no source position. Each held error records the specializations whose clones it was raised
in (`CoalesceCtx::specializing`), and a use's error is reported by `blamed_use`. If the enclosing
definition, checked alone, holds the same defect at the use its copy copies, that held error reports
it, in the enclosing definition's body. Otherwise the error moves to the use the clone serves, and
on outward while that use is itself inside a clone. With `def h(b): f(True, b)`, `h(2)` reports the
join's error at `h`.

A use whose instantiation fails to resolve gets no specialization, and every node of the user whose
type carries that instantiation raises the defect again. The frame records the failure with the
variables the instantiation reaches (`SpecializeFrame::failed_uses`), and each node whose type
fails to resolve records the variables its type reaches (`CoalesceCtx::failed_type_vars`). A report
of the same defect at a node whose variables meet the instantiation's is a cascade; where the
definition alone raises the defect, the cascade is dropped: `g = \q -> f(q)` with
`f = \a -> (a.0, a.foo)` reports the conflict at `f`'s three sites and none at `g`'s. The same
defect at a node of `g` unrelated to the call is `g`'s own and is reported.

In a walk whose types are dropped, a `match` on a scrutinee no value reaches does not pin its arm
payloads
([An unobservable arm payload is pinned to what its uses require](#an-unobservable-arm-payload-is-pinned-to-what-its-uses-require)):
the scrutinee stands for what the uses supply, so its payloads are parameters of the definition.

A call inside a definition checked alone has already instantiated the callee's scheme.
The stamp pass resolves that instantiation and checks its predicates. A resolution failure
is reported at the use. Neither pass creates a specialization for this call. A chain of
unused definitions therefore creates no clones, even if each definition calls its
predecessor twice. Calling the last definition at one concrete type can give the chain
one specialization per definition, shared across repeated calls at that type.

A nested definition is checked in the original enclosing definition and again in each
specialization that re-emits it. Each of those checks sees the bindings of its enclosing
scope. The walk deduplicates diagnostics that refer to the same source node.

Stamping replaces a rejected use with `TypedExprNode::Error` at the same `NodeId`.
The placeholder has no reference to the generalized binding removed when the let is rebuilt.

Trait requirements need an additional check. Eager obligation narrowing depends on concrete
types arriving, so resolving an unused definition alone does not establish satisfiability of all
its operand requirements. The pre-coalesce
[requirement sweep](#requirements-are-read-together-once) reads them together.

A conditional over a collection parameter illustrates the distinction between a requirement and a
concrete conflict. In a body shaped like `if p: [x for x in xs if q] else: xs`, both domain
spellings can refer to the same variable and record the filter as a requirement on the parameter.
A concrete call can expose incompatible domain alternatives and be rejected. Over a literal or
source collection, the domains are already concrete in the definition, so the same conflict need
not wait for a call. See [The domain join needs `box`](#the-domain-join-needs-box).

Regression coverage is in `tests/it/type_check.rs` and `infer/solve.rs`, including
`a_dead_definitions_calls_splice_no_specialization`,
`a_definition_whose_use_failed_is_checked_alone_once`, and
`one_defect_does_not_multiply_by_the_enclosing_specialization_count`.

#### Keying a specialization

`SpecKey` in `infer/solver/spec_key.rs` determines whether two uses share a specialization.
It is computed from the live instantiation type before that use's pin. A memo entry stores the
key of the use that created it, not a key recomputed from the finished clone.

Both sides of a comparison are computed by one procedure at one point in the pin's lifecycle.
A clone's coalesced type is the pin's output, and a candidate's key is the pin's input. For a
definition whose clone type gains a refinement across the pin, a key read from the clone never
equals a candidate's key, so a memo keyed that way is write-only and identical call sites each
mint a clone (`identical_instantiations_share_one_specialization` in `infer/solve.rs`).

A materialized `Type` is not the key. Compaction selects and merges contributions to produce one
type; specialization must distinguish the bound directions that affect the clone. A domain is a
negative position, so its materialized type reads upper bounds, the definition body's demands. It
drops positions the body never reads, and it omits an argument's refinement, which arrives as a
lower bound through the `arg <: domain` edge. A clone's interior reads its parameter at a positive
position and sees those refinements. In particular, the key's directed reads are not ordinary
negative-position compaction with its opposite-side merge.

`spec_key` takes two reads of the root and keeps them separate:

| Root read | Function domain | Function codomain |
| --- | --- | --- |
| Positive | Upper-bound requirements | Lower-bound contributions |
| Negative | Lower-bound contributions from arguments | Upper-bound requirements from consumers |

Each read follows the bound list selected by its current polarity. It does not follow both lists at
every variable. The two reads flip in lockstep, so at the root's immediate positions every bound
list is consulted by one of them. Deeper paths diverge: a variable reached only through a lower
bound is visited only by the read that arrived there, at that read's polarity, and its other bound
list is read by neither. The clone's own resolution reads that position from the same side, so a
bound the key does not see is one the clone does not see either. The guarantee is agreement with
the pin, not coverage of the whole bound graph.

Combining the two views into one would lose the direction in which information arrived.
Traversing both bound lists at every variable can instead reach shared graph components belonging
to unrelated uses.

Within a directed read, `KeyView::union` accumulates contributions without polarity-dependent
narrowing. A key that narrows can only under-split, and under-splitting is a miscompile, while
over-splitting costs one redundant clone. Keying on a materialized type narrows this way:
`λ a, b → a + b` at `(1, 2)` and `(1, 5)` both keyed on `((1, Int) ⇒ Int)`, and the shared
clone typed `.1` as `2`. Undetermined positions use a canonical empty view, not a fresh
placeholder identity. Conflicting contributions can coexist in a key; ordinary resolution, not the
key, reports type conflicts. Refinement comparisons are type-blind and compare sets rather than
insertion order. A tuple contribution keys its width beside its positions, closed or open, as
compaction keeps it ([Tuple width](#tuple-width)), so a closed tuple and an open one listing the
same positions do not share a clone.

A barrier variable keys as its resolution in both reads: its lower bounds, each read at positive
polarity. `KeyView::hide_opaque` in `solver/spec_key.rs` removes covariant refinements that read
the barrier's opaque binders. The barrier stands
in every instantiation of an opaque-binding function's type, so two uses of one generic definition
applied to functions whose barrier variables resolve to `Int` and `Bool` key apart
(`uses_differing_only_in_a_barrier_variable_resolution_specialize_apart` in
`tests/it/compilation_pipeline/type_annotations.rs`).

The key also preserves distinctions needed by code generation, including function kind, history
kind, and witness/kind shape. It does not use fresh inference-variable identities as a substitute
for those distinctions.

A sum keys the kinds its binders range over. A funkind variable states none, so each of its
positions keys what reaches it through `kind_range::fold` (`key_var_binder` in
`solver/spec_key.rs`). Without them, two uses whose sums range over different domains share a
clone typed over one of them (`a_data_function_type_admits_both_collections` in
`tests/it/compilation_pipeline/type_annotations.rs`).

##### A use shares the clone its pins answer alike

A clone's pins give each variable its instantiation leaves undetermined the type of that variable's
position, which the join around the use supplies
([An unobservable variable takes the type of its position](#an-unobservable-variable-takes-the-type-of-its-position)).
The `SpecKey` does not read it: `box([1]) if c else box(f(1))` and `box([1]) if c else box(f(2))`
key `f` alike and need clones pinned from different joins. So a use whose instantiation leaves a
variable for the pins keys on what the pins read too (`clone_key`). The test for such a variable is
the pins' own: nothing reaches it, or it stands at an output and no value reaches it
(`has_output_variable`). A demand alone does not count at an output: `sum` demanding `Int` of the
element of `box(f(2))` says nothing of what the element is.

The second part of the key is the instantiation as resolved and as the values reaching it read it.
Each variable left standing is replaced by the type the pins would give it
(`accepted_position_type`), where one is determined, and every other one is numbered in order of
occurrence. Two uses with equal keys get clones pinned alike, and the later one shares the first
one's clone. A use that leaves no variable for the pins keys on its `SpecKey` alone.

The shared clone was pinned to the first use's variables, not the later one's. So the later use
pins each variable a position determines to that position's type itself (`pin_answered`), as its
own clone's pins would, and nothing relates it to the first use. A variable no position determines
is left to the use's later context by its own clone. A use with such a variable cannot share
a clone by key.

A copy of a use takes the clone of the use it copies, whether or not the key determines that
clone. A refinement predicate holds the term it refines by, so a call in a group-by key or a
filter occurs once in the tree and once more in each type the predicate rides. Every occurrence
carries the same instantiation variables, so one join surrounds them all, and the pins of the
clone minted for the first occurrence already answer it. `specialize_use` records each clone's
instantiation (`Specialization::instantiation`) and gives a use whose instantiation equals a
recorded one that clone. Specializing each occurrence separately would pin every clone into the
same variables, and each later key and compaction would walk all the earlier clones.

The write pass records a rejected use by its definition and instantiation as well as its node.
A copy with the same instantiation preserves the rejection, so stamping can continue to the
original error.

Equal instantiations identify copies only because inference instantiates each use with fresh
variables. Two uses in the tree itself are distinct uses, so `specialize_use` asserts in debug
builds that a use sharing a clone by its instantiation, where the key would not share it, has at
least one of the two occurrences inside a refinement predicate.

A trait function's call is the exception. Its use is typed at the operands the call states
([Trait functions](#trait-functions)), not at fresh variables, so two calls of `a::area` under
`requires a: Area(𝑇)` carry the same `𝑇`. Whatever reaches either call reaches that one variable,
so the clone pinned for the first answers the second, as it answers a copy. Their keys can still
differ, because the first call's pin bounds `𝑇` before the second call's key is read. The
assertion admits a pair of such calls (`Specialization::instance_call`).

This rests on one invariant: a clone reaches the program only through its use's instantiation,
since `specialize_use` relates the two by pinning the clone's type against the use's type. A
variable inside the definition that the instantiation does not mention, such as the element of a
`[]` the body sums, is pinned from inside the clone, the same way for every use. A change that
relates a clone to its context another way breaks the rule.

`key_go` has a cycle guard and a completed-result memo. The memo includes variable identity,
polarity, and enclosing binders, and keeps each result with the accumulated substitution it was
reached under, restricted to the names that substitution could act on below the variable
(`ConsultedNames`, compaction's `consulted_below`). A later reach reuses a result whose restricted
substitution is the same, as the identity's is wherever the substitution acts on none of those
names. The memo compares the whole substitution when the summary is unknown or the substitution
has a witness half the variable may read. A cycle along one bound chain is finished as compaction
finishes one ([Cycles of variables](#cycles-of-variables)). The memo belongs to one `spec_key`
calculation. The specialization list stored on a frame and compaction each have their own memo.

##### Key timing and precision limits

A candidate and an existing entry need not have been keyed against the same graph state.
Each is measured before its own pin, but earlier specializations can already have added bounds.

For nested calls such as `f(f(3))`, function-before-argument coalescing specializes the outer
function use first. Its pin can place a consumer demand on the inner result, and the inner use's
negative read follows that demand. Whether the key changes depends on the structure contributed by
the demand. The key is therefore not a fingerprint of a graph frozen at the end of emission.

Differently recorded demands can cause redundant specializations. Equality testing distinguishes
a key without that demand from one containing it; the cost described here is over-splitting,
not a rule permitting a demanded use to reuse a less-constrained entry.

The frame scans its specialization list linearly. Building `S` distinct specializations can require
quadratically many structural key comparisons. Inlining runs after this work and does not bound
its cost. Per-instantiation rigid channel-domain names can also distinguish definitions containing
a defer, even when their argument base types agree.

The key can also distinguish inputs a function never reads. For example, uses of
`λ a, b → a` at `(1, 2)` and `(1, 5)` can produce identical code under different keys.
Deduplicating completed clones is not implemented. It would require comparison modulo freshly
minted names and placeholders, handling the effects of a discarded clone's pin, and retaining only
referenced specialization bindings.

Refinement distinctions cannot be discarded solely to reduce the clone count. Planning compiles
iteration-domain refinements into filters in `application_order`, so different predicates can
produce different code. Literal singleton types can therefore cause per-value specialization when
the corresponding contributions reach the key. Exact annotations and the resulting bound graph
affect that behavior; “one clone per argument tuple” is not an unconditional count.

This is separate from runtime sharing. After inference, `inline` expands non-`Data` function
bindings, including collection-producing UDFs, while preserving `Data` bindings. See
[Collection sharing](optimization.md#collection-sharing) and
[Exact annotations bound monomorphization](#exact-annotations-bound-monomorphization).

[Coalescing in two passes](#coalescing-in-two-passes) explains why specialization precedes
every materialization in this implementation.

#### Refinement representation during specialization

A `Refinement` contains an immutable `Rc<TypedExpr>` predicate. Its equality is type-blind
equality of normal forms ([Predicates are compared by normal form](#predicates-are-compared-by-normal-form));
the predicate's embedded type slots are inference metadata, not part of that comparison.

The predicate is bare: the reserved `REFINEMENT_BINDER` name, `__elem`, denotes the value of
the refined base type. A refinement binds that name, and a nested refinement shadows it.
Free-variable, substitution, and lambda-elimination traversals must respect that binding.

A predicate function `p : D ⤇ Bool` is a term used by iteration and restriction. A refinement
stores the bare predicate `__elem ▷ p`, not that function as its type-level predicate.
`bare_predicate_of_fn` constructs the bare form; planning's `fn_of_bare_predicate` recovers the
function when building a term such as `Restrict`.

A generalized function can be used only inside a predicate, for example in a comprehension filter.
`coalesce_type_predicates` visits those expression trees with the specialization scope active,
so their uses follow the same `specialize_use` path. Inlining also traverses predicates.

Freshening copies predicate type slots and substitution payloads with the rest of the clone.
Coalescing rebuilds a predicate rather than mutating a term shared with the original definition.
Equal predicate terms can still carry different inference metadata because equality ignores those
slots. That does not remove the obligation to visit and resolve each relevant occurrence.

When allocation identity is needed, `PredicateId` uses the predicate's address. Structural
equality and allocation identity serve different purposes: equal terms are not necessarily one
allocation, and a rewritten term is not identified merely by its predecessor's structural type.

#### Predicates are compared by normal form

Two refinements are equal when their predicates' normal forms are equal as terms
(`eq_term_modulo_ty_slots`, which pairs interior binders), and a refinement hashes by its normal
form. `ccl_utils::normal_form` computes it. A held term lives in an allocation the type slots
holding it share (`HeldTerm`), and the allocation keeps the normal form, computed once for every
slot. A held term is immutable, so the normal form never goes stale.

A type holds terms, and passes respell the terms it holds. A-normalization names operands,
inlining moves a definition into place, lambda elimination rewrites a definition point-free while a
type's copy keeps its lambdas, and planning stages a term for execution. The normal form is the
spelling every such copy reaches. Each rule below is an equivalence: the two spellings it relates
give the same value at every argument the term is applied at.

- a transparent `let` is discharged, and an applied lambda is β-reduced. `simplify`'s
  `let __output = 𝑒 in __output`, rewritten to `𝑒` during planning, reads back by this rule. A
  `let` whose binder a feed's target still names after the discharge declares a handle rather
  than defining a value, and stays;
- an applied `cast` reads its value, since a cast re-views a collection's domain and leaves what
  it holds at a key unchanged;
- an applied eliminated combinator reads back to the term it stands for: `id`, `const`, a `zip`
  pairing, `apply`, a binary or unary operator, a chain, `curry` and `uncurry`;
- a curried collection keeps its domain filter as a cast around the recovered lambda. A fiber
  read from `converse` is the identity collection filtered by its key, and `map` preserves that
  collection's filter while mapping its values. These collection-valued forms matter inside an
  aggregate: their keys are part of the value being compared;
- an applied value `Case` that lambda elimination fanned out over its input,
  `𝑥 ▷ (⊔ᵢ (π̂ᵢ ▷ filter_values ≫ 𝑒ᵢ))`, reads back as `{ 𝑔ᵢ → 𝑥 ▷ 𝑒ᵢ }`. Leg `𝑖` filters by
  the first-match predicate `π̂ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁`, and peeling the earlier guards off it
  leaves `𝑔ᵢ`. A second leg guarded by the literal `true` has `true ∧ ¬𝑔₀`, which constant
  folding reduces to `¬𝑔₀`; that reads back as the guard `true`. A type holding a conditional
  chosen per row then compares equal to the point-free definition lambda elimination wrote for it;
- an applied form planning stages reads as the term it stages, since an application reaches only
  keys in its function's domain:
  - `𝑥 ▷ (𝑝 ▷ iterate)`, `𝑥 ▷ (𝑐 ▷ map_domain)`, an iteration source narrowed by a filter
    `𝑥 ▷ (𝑢 ▷ (𝑝 ▷ restrict))`, and a group `𝑥 ▷ (𝑘 ▷ (𝑓 ▷ converse))` each read as `𝑥`. Each
    maps every key of its domain to itself, and its type states that domain;
  - `𝑥 ▷ (𝑚 ▷ filter_values)` reads as `𝑥`;
  - a chain `iterate ≫ 𝑓` reads as `𝑓`, unapplied as well;
  - `(𝐹, 𝑔) ▷ curry_over` reads as `𝑔 ▷ curry`, `𝑎 ▷ (𝑓 ▷ strength_over)` as
    `λ 𝑘 → (𝑎, 𝑘 ▷ (𝑎 ▷ 𝑓))`, and `𝑥 ▷ (𝑐 ▷ map(𝑔))` as `(𝑥 ▷ 𝑐) ▷ 𝑔`;
- a `Realized` node reads as the conditional it realizes, which realization keeps on the node
  (`TypedExprNode::Realized`'s `staged`). Its gated legs are not read back: realization changes
  the representation, from a sum to gated legs, and constant folding rewrites the gates
  ([A realized conditional is typed as its sum](#a-realized-conditional-is-typed-as-its-sum));
- a projection out of a tuple or record former reads the component.

The `filter_values` reading is the one rule that is an equivalence only under a condition its term
does not state. `𝑥 ▷ (𝑚 ▷ filter_values)` equals `𝑥` where `𝑥` satisfies `𝑚`, but lambda
elimination and correlated filters stamp `𝑚 ▷ filter_values` at the unrefined `𝐷 ⤇ 𝐷`. The
enclosing refinement keeps the argument where `𝑚` holds, and the comparison does not check that it
does.

A free read of a binder a type `let` defines is that definition where a rule above takes the read
apart: the reduction reads the definition's normal form there (`ccl_utils::normal_form_through`).
Every other read stays a read, and a comparison reads it as its definition
([A type `let`](#a-type-let)). A normal form records the binders a rule took
apart reads of (`ccl_utils::normal_form_taking_apart`), so a term none of whose such binders is
held keeps the normal form it has alone. The allocation keeps each read through definitions with
the binders the read looked up and the definition allocation that answered each, or that none did
(`HeldTerm::read_through`). A scope that gives the same answers reads the term alike and reuses the
read.

Normalizing is term-level: it leaves type slots as they are and mints no node identity, so an
equality can run it. A consumer that reads a predicate as a term rather than comparing it, the SMT
encoder, takes the normal form as well (`ccl_utils::normal_refinement_in`).

#### Cast targets and inferred views

A `Cast` has two distinct type-bearing roles. Its target contains the refinements supplied by
the cast itself; the expression's inferred type also includes refinements inherited from the value.

`canonical_cast_ty` and `canonicalize_cast_types` preserve that distinction when types are
rebuilt. The target retains the cast's own refinements on the rebuilt bases, while `expr.ty`
contains the value and target refinements together.

Copying the entire inferred type into the target would make an operand depend on the route by which
the value's type was derived. It can satisfy a union-based result check while changing the cast's
own predicate identity. Coalescing therefore resolves the cast's value and establishes the shared
bases before coalescing its target predicates.

#### Sharing is an invariant, not an optimization detail

Predicate-rebuilding passes preserve sharing among occurrences of the same original allocation
when they run under the same rewrite conditions. Lowering establishes shared filter predicates
with `Refinement::sharing`. A pass-scoped memo maps an original allocation and its context to one
rebuilt allocation; a vacuous rewrite retains the original. A substitution applied by building a
new term (`Subst::apply_type`, `apply_expr`) is such a pass for the length of one application, its
context the active substitution. A walk that only reads predicates visits each allocation once.

Different contexts can require different predicate allocations. Coalescing can share matching
reads of the same origin after it resolves those contexts.

Sharing affects later compilation cost. Planning memoizes predicate compilation by allocation and
base type. Splitting one predicate into several equivalent allocations can make it compile each
copy.

The [memo context rules](#predicate-memo-contexts) specify when a rebuild may be reused.
`tests/it/predicate_sharing.rs` checks for equal predicates at distinct allocations after inference.
Its programs use distinct authored filters, so an equal group identifies a split rather than two
independently authored equal predicates. `distinct_predicate_rcs` supports allocation-count checks;
neither check proves global interning or measures downstream compilation cost.

#### Copies of one held term share after coalesce

A substitution crossing a binder copies a predicate whose type slots hold variables under that
binder, even where the predicate reads nothing the substitution maps: the variables may resolve to
types that read it (`Subst::force_refinement`). One predicate read under such a binder reaches
coalesce as several copies, one per substitution, and each copy coalesces apart. A type `let`'s
definition and a projection's sum are copied the same way.

Every held term carries its origin (`HeldOrigin`): the held term it is a copy or rewrite of, through
every copy. A held term built from a term no type held is its own origin (`HeldTerm::new`). A copy
or rewrite of a held term takes that term's origin (`HeldTerm::derived`): a substitution's, a binder
conversion's, an instantiation's, and a `PredMemo` rebuild's.

When successful inference clears annotations, it points a held term at an equal term of the
same origin with the same free names and witnesses (`clear_annotations_in` in `infer/api.rs`,
through `ccl_utils::SharedTerms`). Copies can have identical resolved types and still carry
different input annotations until this step. A run's compactions share type `let` definitions
they make by the same rule (`TypeLetNames::shared` in `infer/solver/compact.rs`), and so does
planning's compilation of those definitions (`TypeLetScope::share_definition`). Term equality
compares a refinement nested in a type slot type-blind, and two copies made under different
substitutions can differ there in a name they read, so the reads are compared as well: the shared
term is in scope at every slot that holds it.

Held terms of different origins stay apart even when equal, so two equal filters or definitions
written in two places keep their own terms, and each term's nodes descend from its own source.
`equal_type_let_definitions_written_apart_resolve_to_their_own_source` in `src/ccl/panes.rs` checks
this for two type `let`s.

#### Type-slot coverage

A predicate walk must visit every carried type slot, not just `expr.ty`. The set includes
expression annotations, cast targets, binder types, and binder annotations.
`Expr::walk_type_slots` and `walk_type_slots_mut` define the shared traversal surface.

Free-variable queries must see these slots too. A pass that skips a subtree after `is_free`
returns false cannot rewrite a predicate hidden from that query. `Cast.target` is one such
location; a comprehension's filter can live there rather than in an ordinary child expression.

Annotations have a shorter lifetime than inferred types. Lowering writes them and inference
consumes them, but pre-inference and in-inference traversals still need to visit them.
`clear_annotations` removes them only after successful inference, including annotations inside
predicate trees. See [The binder slot, and why annotations do not outlive inference](#the-binder-slot-and-why-annotations-do-not-outlive-inference).

`walk_type_slots_covers_every_carried_type_slot` tests traversal coverage with a distinct marker
in each directly carried type. An erasure pass and its postcondition must not both omit the same
slot; using one incomplete traversal for both would hide the omission.

#### Predicate memo contexts

`PredMemo<C>` reuses a result only when both the original predicate address and context `C`
match. The context must include every condition under which the same predicate can rebuild
differently. A context that distinguishes unnecessary cases can lose sharing; one that omits a
relevant distinction can reuse the wrong result.

| Pass | Context | Required property |
| --- | --- | --- |
| `simplify` | `()` | The rewrite depends on the term |
| `uniquify` | `()` | Shared occurrences preserve the same binding interpretation; copied subtrees are uniquified before copying |
| `scope` | Renames of the term's free names | Two occurrences read the same binders under the same names |
| `coalesce` | `()` | Shared occurrences are resolved under the walk's common graph and scope assumptions |
| `inline` | `()` | The substitution is fixed for the sweep; shadowed subtrees are skipped |
| `subst` | `Subst` | Different substitutions must not share a result merely because the allocation matches |
| Planning | `Type` | Predicate compilation depends on the refinement's base type |

Address-keyed memos retain their original allocations for their entire lifetime. Without that
keepalive, replacing the last reference could free an address and allow an unrelated predicate
allocated later in the same pass to collide with the old entry. `PredMemo` owns that keepalive
alongside each rebuilt result.

A unit context is a caller obligation, not a property guaranteed by the memo. For example,
inlining's binder handling must skip shadowed subtrees rather than descend under a different
effective substitution while retaining the same key.

Constraint emission uses `TermMemo` instead. A cast can introduce a distinct domain variable for
the reserved predicate binder at each occurrence, so the emitter must run for every occurrence.
`rebuild_always` performs each emission and then shares the resulting term allocation with the
other occurrences. It shares allocations without skipping the constraints each occurrence adds.

#### Predicate rebuild completion

`PredMemo::rebuild` and `TermMemo::rebuild_always` take their transforms as closures.
On ordinary return from the callback, the memo completes installation and recording. The caller
does not hold a token that it must later finish; an early return inside the closure still returns
to the memo's completion step.

The memo is a clonable `Rc<RefCell<_>>` handle. It releases the store borrow before invoking the
transform, so a transform can re-enter the context that owns the memo. Coalescing type predicates
and emitting cast predicates require this reentrancy.

A callback's reported `changed` flag is not the only change signal. A nested memo operation can
redirect a predicate during the callback. `rebuild` therefore also compares the store's revision
counter before deciding whether to retain the rebuilt copy or reuse the original allocation.
`walk_refined_predicates_mut` reports change to callers that run a fixpoint.

The Boolean is not a general slot-allocation change report. A cache hit can redirect the slot
to an earlier result and still returns `false`. On a miss, the result combines the callback's
flag with revision changes during that callback.

### 3.2 The solver: who owns inference variables

Each inference run owns a `Solver` (`infer/solver/state.rs`), which holds what the run records on
its variables. `run_once` creates the run's solver. A typing run of its own creates another:
`join_resolved_types`, and each check in `infer/check.rs`.

An inference, funkind or capability variable is a handle: `InferVar`, `FunKindVar`,
`CapabilityVar`, each a solver variable of its sort ([One solver variable](#one-solver-variable)).
A barrier variable is an inference variable (`InferVar::opaque`). The handle holds what is fixed
when the variable is minted: its identity, its level, its telescope, what its sort carries besides,
and its home, which is the solver that minted it and the variable's slot in that solver's tables.
What the run learns is the state at that slot: the level a binding lowered the variable to, an
inference variable's bounds, trait watches and suspensions, with a barrier variable's check record,
a funkind variable's facts, and a capability variable's capabilities, the edges into it and its
upper bounds. A function that records takes `&mut Solver`, and so does one that resolves a type or
a capability variable, which can record as it reads: a suspension, a funkind variable's binder ids.
A read that records nothing takes `&Solver`.

Every write to state a cached answer reads goes through an accessor that moves that state's count
of facts: a solver variable's `Solver::var_state_mut`, through its sort's `Recorded::note_write`,
`Solver::capability_run_mut` for the run's own record of capabilities (`state::Revisions`). No
write is counted by a line of its own beside it. A cached answer records the revision of each kind
of state it reads. The solver reuses the answer while those revisions hold. A funkind variable's
resolution reads its pin class directly. Capability
resolution reads capability state and funkind state because an edge's filter can depend on a kind
being data. It reads inference state because bounds and catches compare exception and position
types. It reads each ordering requirement's proof state because a bound admits a satisfied
requirement. It also reads the run's capability record, including whether the exception types a
`try` reads are settled (`Solver::capability_revision`). Each cache entry (`state::Stamped`) carries
the revisions taken before computing its answer. Storing an entry through `&Solver` leaves the
revisions unchanged.

Bounds and watches form cycles. A bound names another variable, and a variable watches an obligation
whose output type names a variable. Each cycle runs through the solver's tables rather than through
reference counts, so dropping the solver releases every variable's state, on success and error
returns alike. An obligation copy holds a strong reference to its parent; these links form an
acyclic chain, so the watches the solver drops release the copies and the parents they hold
(`copied_requirements_release_their_ancestors_with_the_solver`).

A handle the solver did not mint is foreign: one minted outside every run
(`FunKindVar::unowned_data`). A foreign handle reads as unrecorded until this run records on it,
and what this run records stays in this solver.

A type operation that inference shares with the passes around it reads variables through the `Vars`
trait, which a run's `Solver` and `Closed` implement. `Closed` stands for the variables of types
outside every run. Such types hold no inference variable, and their only funkind variables are ones
no solver minted, which read as unrecorded through it. Reaching any other variable through `Closed`
panics. The type operations most used outside a run have a form that takes no `Vars`: `Type::pi`
reads through a `Closed`, and `Type::pi_in` through the caller's `Vars`. A check outside every run
that solves, such as a subtype check or an instance search, runs in a `Solver` of its own.

A rendering takes a `RenderCtx` (`ty.rs`), which reads through a solver for each rendering question
and never hands the solver out. Inside a run it reads through the run's, so a type renders what the
run has recorded on its variables (`symbolic_in`, `Type::rendered_in`,
`chl_print::Writer::ty_with`). A rendering without its run, a type's `Display`, takes
`RenderCtx::detached()`. Its solver is detached: each variable reads through it as minted, with
nothing recorded on it. The rendering may mint variables of its own, as resolving a type does, and
record on those; recording on any other variable through it panics. `RenderCtx::detached` is the
only code that makes a detached solver, so no pass other than a rendering reads through one.

#### A run closes what it hands back

No variable of a run outlives it. As a run ends, on success and on failure, it closes what it hands
back (`solve::Closer`): its tree, its errors with their labels, its type, its schemes and its top
level's capabilities. Each inference variable left in them becomes the `Type::Undetermined` it
stands for, and each funkind variable the run minted an unowned one minted alike, which every
solver reads as nothing recorded. Closing reads nothing a run recorded: coalesce has decided every
type a node holds, and an error's types are reported as found. So a pass after inference, and a
respelling of a failed run's errors, reads its types through `Closed`. Closing is a rewrite of held
state ([Solver state a value holds](#solver-state-a-value-holds)), so it reaches every handle a walk
of what a value holds reports.

A run leaves a type undetermined where nothing in the program fixes it: an induction accumulator's
domain, which the unified phase erases unread; a definition nothing applies; a feed nothing feeds; a
failed statement's poisoned binding. One reachable from the program's root output type is an
ambiguous-type error, `UnresolvedInfer`. A later run that reads an undetermined type takes it as
imposing nothing: a check of the typed tree or planning relates it to anything
(`constrain_go`), and a run that imports one through a module's interface reads it as "infer this",
one variable for each id (`normalize_annotation`). A small run after inference, the join of a
`Case` built after it (`join_resolved_types`) or a check of the typed tree (`infer::check`), closes
what it hands back as every run does.

A comparison of two predicates during a run reduces each as its run would close it
(`ccl_utils::normal_form_detached`), so their normal forms read no variable's state, and the same
predicate compares alike in every run.

The solver indexes the inference variables it minted by identity, so a caller holding only a
recorded id, compaction materializing a position say, finds the variable without a scan
(`Solver::lookup`).

In debug builds, dropping a run's solver checks that no substitution entry `Subst::acting_on`
dropped acts on its variable (`subst::check_dropped_entries`).

The solver holds what the run records beyond its variables too: the capability variables given an
upper bound, the edges out of `try` bodies and the ordering requirements (`CapabilityRun` in
`capabilities.rs`), the memberships each materialization collects
(`coalesce::collecting_memberships`), the ranks that tell apart closed atoms whose hashes collide
(`compact::ClosedAtom`), the predicates the transport application in progress has rewritten
(`subst::with_transport_memo`), and, in debug builds, the trait-narrowing audit trail and the
requirement sweep's window. Nothing a run records is kept on its thread, so atoms two solvers ranked
are never compared. No capability variable leaves its run ([Capabilities on every
expression](#capabilities-on-every-expression)), so a solver panics on reading one it did not mint
rather than reading it as unrecorded.

An ordering requirement (`OrderableIfRequiredBy`) is an unknown of the run too: whether it is
satisfied. It has one answer at a time (`OrderableIfRequiredBy::decision`): until the run decides
it, what its capabilities say so far, and once decided, the decision, a refusal included. The run
decides it once emission ends (`InferCtx::check_loop_orders`), or as a loop that is ordered is
emitted. The requirement is a handle with a home like a variable's, and the solver holds its proof
state (`OrderingState`): the decision, and the assumptions of the uses that copied it. A renamed or
relocated view of the requirement keeps its identity, so it shares that state. A requirement leaves
its run closed (`Requirement::closed`), carrying the run's answer and the assumptions the run
recorded, which a later run reads from the requirement alone. One a clause writes has no home until
inference makes the run's own of it, and a solver panics on reading an open requirement another run
made.

#### One solver variable

An inference variable, a funkind variable and a capability variable are one structure,
`SolverVar<𝑉>` (`infer/solver/var.rs`), whose parameter is the value the variable stands for:
`Type`, `FunKind` or `Capabilities`. `InferVar`, `FunKindVar` and `CapabilityVar` name its three
instances. What every variable has is written once:

- an identity, printed by its sort's sigil (`?3`, `κ3`, `ε3`), and equality and hashing by
  identity alone;
- its home, which is `None` for a variable minted outside every run (`SolverVar::unowned`, as
  lowering mints a funkind variable);
- its level: the level it was minted at, and the level a binding lowered it to, which the run
  records (`SolverVar::level`, `SolverVar::lower_level`). A variable minted outside every run
  stands at level 0;
- its telescope, the binders in scope where it stands.

A sort supplies the rest (`Solved`): its identities, and what its handle carries besides, which is
an inference variable's funkind variable and opaque binders (`TypeVarFixed`), and a funkind
variable's hole mark, construction stamp and, for an extrusion proxy, its binders owner, the
funkind variable whose binders it binds (`FunKindVarFixed`). A capability variable carries nothing
besides. A sort a run records on supplies its table in the solver, what a read and a write
of it check, the count a write moves, and what lowering the variable lowers with it (`Recorded`).
An inference variable's funkind variable stands where the variable does, so lowering one lowers
the other. `Solver::var_state` and `Solver::var_state_mut` reach any sort's state, and the per-sort
accessors read the sort's own part of it.

A copy of a variable is one function for every sort (`copy_var` in `infer/solver/scheme.rs`). It
mints the copy at the target's level for the original's, in the copy of the original's telescope,
registers it, and then carries what the run recorded on the original (`Copied`). Registration comes
before any of the original's state is freshened, so a cycle back to the original finds the copy;
no sort orders the two itself.

A copy carries what its original stores, freshened, and records nothing on a variable that stays: an
inference variable's bounds, a funkind variable's edges, and a capability variable's edges, the
variables pushing into it and what they pushed. An edge to a variable that stays is carried on the
copy alone, so that variable does not receive what the copy holds when it is made, only what reaches
the copy afterwards. What reached that variable from the original was extruded at its level: each
deeper variable stands there as its proxy, and every copy carries its edge to that proxy, so what
reaches a copy's variable reaches the proxy. A type flowing into a shallower variable is extruded,
and so is a capability ([Capabilities cross levels by push](#capabilities-cross-levels-by-push)).

A freshening records the inference variables it allocates, including suspensions minted by
substitutions during the copy (`FreshenCache::allocations`). When it copies a function, it enters
the function's witness scope on those variables alone. Captured variables preserve their scopes,
even if another operation allocated them after this freshening began.

An inference variable's funkind variable is part of its handle, so the copy of the variable is
minted over a copy of the funkind variable (`CopyPlan::mint`). The plan installs the kind's facts
before the inference variable's bounds. The bounds name the kind's binders, which allocation
already registered under their new names.

That order holds for every variable a handle holds, its holder's fixed-field dependency: an
inference variable's funkind variable, and a proxy's binders owner. The dependency is minted with
its holder's fixed part, before the holder, and records nothing until the holder is registered
(`mint_dependency`, `FreshenCache::pending_installation`). Minting reads no recorded state, so a
dependency that reaches a variable still being minted is a cycle of fixed fields, which
`mint_copy` refuses; a cycle through records reaches a registered copy. A copy installs what the
run recorded on its original exactly once (`install_copy`). A funkind or capability variable's
copy installs as soon as it is registered, since copies made after it read its records: a kind
binds the witness names a type names. A type variable's records, which nothing else reads, wait on
a worklist that the outermost copy drains (`FreshenCache::deferred_installation`), so the stack
grows with a type's structure, not with the length of the bound graph.

---

## 4. Information Flow and Type Mapping

The solver operates on `ccl::Type`. Annotation normalization prepares its input; compaction and
coalescing materialize the resulting bound graph. This section specifies tagged variants,
refinements, place types, and annotation forms.

#### The unified tagged sum

`Type::Variant(Vec<(FieldKey, Type)>, Openness)` represents tagged variants during inference and
in the typed AST. Named tags use `FieldKey::Name`; positional tags use `FieldKey::Index`.
A positional annotation `𝐴 | 𝐵` has tags 0 and 1. A lowered `++` constructs positional
variants. A channel fed from several sites constructs one tagged by its sites
([sites.md](sites.md#channel-tags)). This representation is distinct from
[dependent sums](#47-dependent-sums), which quantify witnesses rather than select variant tags.

`constrain_go` checks every producer tag against the consumer:

- A shared tag requires the producer payload to subtype the consumer payload.
- A tag absent from a closed consumer produces `ExtraTag`.
- A tag absent from an open consumer is skipped, without skipping later shared tags.

The open form expresses the partial demand of a `match` with a default arm. It propagates payload
types into named arms without rejecting tags handled by the default. Producers are closed;
the relation debug-asserts that no open variant reaches its left side.

`CompactVariant` retains openness during compaction and materialization, including diagnostic
types. The rendered `| …` distinguishes an open demand from an exact arm set. Runtime extents
have no openness marker.

A join of producers unions the tags. A meet of closed variants intersects their tags. A meet of
open demands stays open and carries a payload demand for every tag either side names. In a
mixed meet the closed side supplies the tag set. In each case shared payloads merge at the
position's polarity.

A union of lower bounds is a solver operation, not a positional variant. Incompatible primitive
bounds do not invent tags: `Int` and `String` at one position produce `IncompatibleBounds`.
An explicitly tagged variant containing both is a single compatible shape.

#### Tagged-variant expressions

`VariantCtor { tag, payload }` constructs a closed singleton variant. Width subtyping permits its
use where a consumer admits additional tags. CHL's backtick constructor lowers to this node.

`Case` represents both logical branching and structural pattern matching. A structural case carries
a scrutinee and branch patterns; `emit_case` constrains tag coverage and binds payloads at their
per-tag types. `match` does not require a separate IR node. See
[`Case` inference](#case-inference) for unobservable payload handling.

#### A literal is refined by its own value

`lit_singleton` gives a non-unit literal its base type refined by `__elem == literal`.
For example, `5` has type `Int@5`, the display form of `{Int | __elem == 5}`. Unit needs no
additional predicate because its base already has one inhabitant.

`singleton_predicate` constructs a fully typed term: the comparison has type `Bool`, and its
inner literal has the unrefined base type. Refining that inner literal again would recurse
indefinitely. These generated predicates do not depend on annotation-predicate inference.

The singleton supplies facts needed by obligations such as an array index-range check. It is an
ordinary refinement and is not erased wholesale after inference. Exact annotations can discard it;
see [Annotation kinds: exact and bounded](#annotation-kinds-exact-and-bounded).

#### An operator is refined by the operation it computes

An operator computing a new value must not inherit an operand's refinement by sharing its type
variable. Arithmetic and comparison trait requirements use separate operand and result positions.
`an_operator_result_carries_no_operand_refinement` checks this distinction. Monomorphic boolean
and collection operators use their declared rules; aggregates must retain the collection-domain
information their rules consume.

Computing a result refinement is different from inheriting one. A refinable operator (`+`, `-`,
`*`, `==`, `<`, `<=`, `>`, `>=`, `and`, `or`, `not`) refines its result by the operation it
computes. Integer subtraction types as `{Int | __elem == 𝑎 - 𝑏}`. When the candidate instances
agree on the output base and differ on the operation,
the obligation records the base as an upper bound. Once the candidates agree on the primitive,
the obligation contributes the base refined by the operation at its operands. A declared function
contributes its declared output. A mutable variable's write and a `let` chain's discharge both
read the refinement from the lower bound. A scheme-typed operator
(`and`, `or`, `not`) refines its scheme's result base where `emit_binop` or `emit_unary` types the
node. `RefinementTemplate::predicate` states the operation only of an `Int`, `UInt` or `Bool`
result. These refinements do not establish that arbitrary arithmetic predicates are inferred. Any
proposed richer rule must remain valid as operand bounds accumulate: a refinement inferred from
only one lower-bound contribution can become too strong after another arrives. Recurrences also
require soundness when an operand is resolved through the operation's own output. Supported
semantic comparisons are bounded by [the SMT encoding](#semantic-entailment-as-a-fallback).

Temporary scaffolding: today the refinement is stated by an experimental `^` sibling of each
refinable operator (`^+`, `^-`, …, `^not`; `BinOpKind::is_refined`, `refinement_of_binop`), and the
plain operator computes the same value with no refinement. The split holds the tests that refining
the plain operators breaks; it goes away once they pass. The `refine-ops` Cargo feature
(`REFINE_OPS` in `src/ccl/ops.rs`) makes each plain operator with a `^` sibling refine its result as
the sibling does, so a build with it runs those tests against the refining plain operators. The
feature is off by default, no `ci.sh` gate enables it, and it is removed with the split. The design
docs write the plain operator where the refining one is meant.

The predicate a `^` operator states names its plain sibling: `𝑎 ^- 𝑏` types as
`{Int | __elem == 𝑎 - 𝑏}` (`RefinementTemplate::predicate`). A `^` operator still reaches a
predicate inside a term substituted into it, as a `let` binder's discharge does
(`{Int | __elem == n ^+ 1 + 1}`), and the SMT encoding reads it as its sibling
(`BinOpKind::unrefined`).

At a merge position, a refinement survives only when every incoming value establishes it.
Different singleton arms such as `1` and `2` lose their singleton on joining; two `5` arms can
retain `Int@5`. This rule applies to list elements, case arms, mutable seeds and writes, and channel
contributions. A fresh join variable delegates the merge to the solver. A pass constructing a
merged type directly must perform the corresponding refinement merge itself.

`emit_mut_decl` contributes its initializer verbatim to the mutable value variable, alongside
the writes. A mutable variable with no writes can retain its seed's refinement; mutability alone
does not require erasure. A single write or seed must not be selected as the type of all values.
Recurrence and channel construction must preserve the same distinction between one contribution
and the completed value type.

Stripping all refinements is not the join: it loses facts shared by all inputs. For functions,
the variance and kind of each position also matter. A collection's data domain is invariant, so
erasing its refinement can create an invalid domain comparison even between equivalent inputs.
Differing data domains require the explicit representation described under
[The domain join needs `box`](#the-domain-join-needs-box), not a generic variance argument.

A `Case` reading mutable variables joins their values, not writable aliases. The restriction on
passing a selection to a mutating function also inspects the argument node; see
[No aliasing](mutability.md#no-aliasing-mut-values-are-second-class-downward-only).
The reserved `__elem` name is bound within a refinement, not free in its enclosing type.
Inlining discharges a refined parameter only when the argument type satisfies its precondition;
see [Inlining pass](optimization.md#inlining-pass-cclinliners).

#### Refinements on the lattice

`Type::Refinement` carries a set of predicates required of its base value. Structural subtyping
compares base types and requires the producer to supply the consumer's predicates. Thus
`{𝑇 | 𝑝, 𝑞} <: {𝑇 | 𝑝}` and `{𝑇 | 𝑝} <: 𝑇`.

Predicate equality is type-blind structural term equality, with pointer equality as a fast path.
The representation and binder rules are specified under
[Refinement representation during specialization](#refinement-representation-during-specialization).
Equal terms can be rebuilt at different sites and still satisfy the same structural demand;
equality does not itself prove implication between different terms.

`constrain_go` transports both sides' predicates into the ambient binder frame before comparison.
It computes the consumer predicates missing from the producer, then takes one of these paths:

1. With no deficit, constrain the peeled base types. A `UInt` producer base against a `0..𝑛`
   consumer base skips this path: the range's bound is a demand no refinement layer records.
2. If the producer base is an inference variable, constrain it against the consumer base, and
   record the edge as written, a guarded bound checked against each of the variable's lower
   bounds; see [A variable base takes a guarded bound](#a-variable-base-takes-a-guarded-bound).
3. For a concrete producer with a deficit, use the caller's SMT policy. A structural-only caller
   rejects; an SMT-enabled caller can establish entailment as described below.

An unrefined concrete type does not acquire an arbitrary predicate through subtyping. A successful
semantic proof can establish a required predicate already implied by its type. `Cast` is instead
an explicit domain-refining operation: `emit_cast` constructs the result from the value's function
type and the target's predicates. It does not justify refinement acquisition by an upcast edge.
The target and inferred result remain distinct;
see [Cast targets and inferred views](#cast-targets-and-inferred-views).

At a compact position, positive merging intersects refinement sets and negative merging unions
them. Simplification preserves these positional contributions while rewriting variable identities;
see [Simplification](#simplification).

##### Semantic entailment as a fallback

For a concrete base with a structural deficit, `smt_sub` in `infer/solver/smt.rs` asks whether
the producer's predicates entail the consumer's. For example,
`{Int | __elem == 1 + 3 + 2} <: {Int | __elem == 1 + 5}` can succeed without structural equality.

The query asks whether `Γ ∧ ⋀S₁ ∧ ¬⋀S₂` is unsatisfiable. `Γ` contains supported assumptions
from the caller's scope. The predicates have already been transported by
`Subst::force_refinement`; both sides refer to the same subject and ambient free names.
Each query answers an `Entailment`, and `smt.rs` alone reads the solver's outcome. An
unsatisfiable result is `Proven`; a satisfying model is `Refuted` under the encoded assumptions. A
query outside the encoded fragment is `Unreadable`, and an `unknown` is `NotProven`, with the
solver's reason: its resource limit, or another reason Z3 names. A script the solver rejects is a
misencoding in this compiler, and the query panics.

Z3, built from source by the `z3-sys` crate and linked into the compiler, decides each query in
process as one self-contained SMT-LIB script. Each typing run's solver holds one Z3 context, created
at the run's first query, and runs each script between a `push` and a `pop`, so no query sees
another's declarations. A query has a fixed Z3 resource limit (`:rlimit`) and answers `unknown` past
it. Running the compiler needs no external solver.

The expression encoder accepts integer and boolean literals, scalar variables and projected
fields, unary negation and boolean negation, addition and subtraction, multiplication with a
literal factor, comparisons, boolean connectives, and `(𝑎, 𝑏) ▷ int_eq_uint`, which encodes as
`𝑎 = 𝑏`. Supported sorts include `Int`, `UInt`, `UIntRange`, and `Bool`; every one of the three
integer types encodes as SMT `Int`. The unsigned sorts assert `0 ≤ x ≤ 2⁶⁴ − 1` for `UInt` and
`0 ≤ x < n` for `UIntRange(n)`. A named string sort does not provide string-literal or
concatenation encoding. Other function applications, nonlinear
multiplication, floor division, and exponentiation are outside this fragment.

A refined `UInt`, or a refined range `0..𝑚` with `𝑚 > 𝑛`, against a `0..𝑛` base asks
`smt_sub_at` instead, which declares the subject at the producer's base and adds its membership in
the consumer's base, `0 ≤ __elem < 𝑛`, to the goal. `{UInt | (1, __elem) ▷ int_eq_uint} <: 0..3`
holds and the same type at `3` does not. When the entailment holds the edge holds: the two bases
are leaves, and `0..𝑚 <: 0..𝑛` for `𝑚 ≤ 𝑛` and `0..𝑛 <: UInt` are structural rules of
`constrain_go`.

An unsupported predicate makes the query `Unreadable`. The subtype deficit rule treats that
outcome as a mismatch: failure to encode is not evidence of entailment. A guarded bound's guard is
the exception (`smt_sub_guarded`): an unsupported guard predicate is left out of the antecedent, as
an unsupported scope assumption is, since leaving it out only weakens the antecedent. Under the
guard `__elem in kvs`, `{Int | __elem == 1} <: {Int | __elem > 0}` holds by its own predicate, and
the membership has no encoding. A `NotProven` query is `ConstrainError::NotProven`, which
`map_constrain_err` reports as `InferError::NotProven`: the edge is neither proven nor refuted, so
the program is refused, and the message names the solver's reason. Z3 is deterministic and
`:rlimit` counts its own work rather than time, so the refusal is the same on every machine.

Two other callers ask entailment queries after inference: the capability check's
`refinements_exclude` and the inliner's `refinement_discharged_by`. Both read `Unreadable` and
`NotProven` as not entailed. In the inliner, a demand left undischarged that way trips its assert
as a plain mismatch, without the solver's reason.

##### A product is reached through its fields

SMT scalar constants are keyed by `Path`: a root name and a sequence of projections.
A product has no scalar sort, so declaring a tuple or record root creates no constant.
Reading `x.b` declares the scalar leaf at that path; another read of `x.b` reuses it.

The root's scope type determines the path's type when available, rather than the expression's
possibly unresolved mid-emission slot. The query subject follows the same rule: a scalar base
declares one constant, and a product base supplies the types of the projected leaves.
An unsupported subject base prevents encoding predicates about it.

Assumptions are collected at every prefix of a path. A product refinement
`{{b: Int} | __elem.b == 3}` and a field type `{b: Int@3}` can both establish `x.b == 3`.
Within the root's own predicate, `__elem.b` is rerooted onto `x.b`; it does not become an unrelated
query-subject field. For `x = (a=10, b=2 + 1)`, a function body `t + x.b` can therefore satisfy
the result refinement `__elem == t + 3`.

##### A nominal value is reached through its tag and payloads

A value `𝑜` of a nominal type `N` with `𝑛` constructors has no sort either. A predicate reaches it
through two kinds of path key (`Key` in `src/ccl/infer/solver/smt.rs`):

- `𝑜.#tag` is a constant at `0..𝑛`, the position of the constructor that built `𝑜`.
  `𝑜 ▷ ctor_is(N::c)` encodes as `𝑜.#tag == 𝑖` for `c` at position `𝑖`. The range states that each
  value has exactly one constructor.
- `𝑜.c` is the payload that `c` took, at the declaration's payload type:
  `𝑜 ▷ ctor_payload(N::c)`. A record payload, a nested nominal value or a `UInt` payload is then a
  path like any other.

What a payload's type states holds only of a value its constructor built. Each assumption along a
path through `𝑜.c`, and the sort constraint of a constant on such a path, is assumed under
`𝑜.#tag == 𝑖`. An unguarded assumption would make `Option::none` contradictory at
`Option({Int where False})`.

A value of a closed structural variant is reached the same way. `𝑜.#tag` is an integer constant
holding a tag's identity. Each tag has one identity across the query, whatever its position in any
variant type, so a tag two variant types share reads as one value in both
(`Encode::variant_tag_id`). The constant belongs to the identities its type admits
(`Sort::TagSet`). `𝑜.𝑡` is the payload under the tag `𝑡`, and what its type states is assumed under
`𝑜.#tag == 𝑖` for `𝑡`'s identity `𝑖`, as a constructor's payload is. No term reads a variant
payload yet, so only an equality builds such a path. An open variant has no encoding.

`𝑙 == 𝑟` for two paths to a product, a nominal value or a closed variant encodes structurally: a
product's components pairwise, a nominal value's tags and, under each tag, that constructor's
payloads, and two variants' tags and, under each tag both admit, the payloads at it. Two `Unit`
components are equal and take no constant. Lowering refuses a declaration that reaches itself
through its constructors, so the expansion ends.

A path reads through a tuple or record literal: `(𝑎, 𝑏).0` is the path `𝑎`. Inlining writes an
argument tuple where a function read its parameter, so a path in a type stays a path after the
call is inlined. A constructor term reads the same way: `N::c(𝑎) ▷ ctor_payload(N::c)` is the path
`𝑎`, and `N::c(𝑎) ▷ ctor_is(N::d)` is `true` exactly when `c` is `d`.

A comparison whose operands encode at two SMT sorts, a `String` and an `Int`, has no encoding.

##### An unsolved variable is an uninterpreted sort

A path whose type is an unsolved inference variable `?𝑛` encodes at an uninterpreted sort, one
per variable (`Sort::Uninterpreted`), which the query declares with `declare-sort`. A value of
that sort has equality and no other operation. A term that orders it, computes with it or uses it as
a proposition has no encoding, and so does a comparison of it with a value of another sort.
`x == x` holds at `?𝑛`. `_.value() == 3` about an `Option(?𝑛)` has no encoding, since `3` is an
`Int`.

A settled type wins over a variable. A path whose own type is a variable takes the reading
node's sort when that sort is not uninterpreted (`Encode::leaf_at`). Two paths compared leaf by
leaf (`Encode::paths_equal`) have no encoding when a pair of their leaves encodes at two sorts.

##### The scope a query runs in

`ScopeEnv` looks up a free name's bound type. A supported path uses that type's sort and contributes
its encodable refinements to `Γ`. Without a usable scope type, the encoder can use the reading
node's type to choose a sort but assumes no additional facts about the name.

A transparent `let` binder is looked up at its type refined by `__elem == definition`
(`smt::defined_as`). Its definition is what a type leaving its scope substitutes for it
([`let` binders and scope exit](#let-binders-and-scope-exit)), so a type read inside the scope that
names the binder carries the same fact. For `__anf = t.a`, a type naming `__anf` gets the
assumption `__anf == t.a`, though a projection's result type carries no refinement of its own.
The definition is stated in its predicate normal form
([Predicates are compared by normal form](#predicates-are-compared-by-normal-form)), so a check
after lambda elimination reads `(x, 1) ▷ add` as `x + 1`. Only a definition built from the
encoder's term forms is stated.

Lookups are demand-driven. For `x = 2`, the predicate `t + x == t + 2` needs the assumption
`x == 2`. For `y = x + 1`, translating `y`'s refinement can trigger the lookup of `x`.
Paths are marked before their assumptions are traversed, preventing recursive re-entry.
The encoder visits the binders and product fields its query reads. An unrelated contradictory
binder therefore contributes no proof. `BinderScope` prepares a transparent binder's definition
once, at its first lookup, so checking an unused definition does not expand its local bindings.

| Caller/environment | Available assumptions and policy |
| --- | --- |
| Emission through `constrain_subtype_in` | `InferCtx` supplies lexical and recorded opaque binder types. `value_type` resolves their positive contributions with opposite-side compaction disabled, so a use's demand cannot prove itself. |
| Post-inference checks | `CheckCtx` records checked lexical and opaque binder types and branch facts in `BinderScope`. A missing scope entry supplies no assumption. |
| Inlining's discharge check | `BinderScope` supplies the `let` and lambda binders enclosing the call, the opaque binders met so far, and the facts of the `match` arms enclosing the call ([Arm facts](#arm-facts)). A loop target or pattern binder contributes no type. An argument that is a path is assumed equal to the parameter's value (`smt::equal_to`), which links the arm facts about the path to the query. |
| Coalescing | `ResolvingScope` supplies the binders the walk has entered, resolved, and the facts of the `match` arms enclosing the position. A specialization decides both of its pin edges under it. |
| `NoScope` | Supplies no binder types. Used by probes without a program scope. The query can prove less than one with lexical assumptions. |
| `SkipSmtScope` | Suppresses the query. `constrain_subtype` uses this structural-only policy. |

`ScopeEnv::facts` supplies the scope's facts: `Bool` terms over names the scope binds, each of
which holds wherever the query runs. A `match` arm's facts are the case
([Arm facts](#arm-facts)). Every query assumes them.

Emission does not instantiate a generalized binder merely to create an SMT assumption. An
unsupported type provides no usable sort. An unresolved one provides an uninterpreted sort
([An unsolved variable is an uninterpreted sort](#an-unsolved-variable-is-an-uninterpreted-sort)),
which carries none of the facts its bounds hold.

An antecedent outside the fragment weakens the query rather than defeating it. Each atom of an lhs
refinement, of a scope assumption or of a fact that has no encoding becomes a fresh `Bool` constant
(`Encode::claim`). The constant is universally quantified like every other constant, so an
entailment proven for every truth value of the atom holds for its actual one. The connectives
around the atom are still encoded. An unencodable rhs predicate makes the comparison undecidable by
the encoder, and the comparison falls back to structural rejection.

##### The set is the representation, not just the reading

`RefinementSet` is deduplicated and has order-insensitive equality and hashing.
`Type::refined` returns the bare base for an empty set and unions into an already refined base
instead of nesting wrappers. Callers must use this constructor to maintain those invariants;
the `Type` enum itself does not make a manually constructed nested wrapper unrepresentable.

All predicates at one position restrict the same underlying value, so flattening preserves their
meaning. Layer order must not affect subtype equality, cache keys, or specialization keys.
Physical iteration order is a separate matter, specified below; sorting a stored set alone would
not represent dependencies between predicates.

##### Materializing a refinement set is a pipeline, and a pipeline is ordered

Planning applies each domain refinement as a restriction. A stage's element type is the base
refined by the predicates applied before that stage. `application_order` in `ty.rs` returns each
predicate paired with that element type.

`dependency_order` inspects predicate type slots to find references to sibling refinements.
For nested filters, the outer predicate can read a collection already narrowed by the inner
predicate; the inner restriction must then precede it. The function sorts candidates by the
structural order of their predicates (`cmp_term_modulo_ty_slots`, the order whose `Equal` is
refinement equality) and repeatedly selects the first whose dependencies have been placed.
Independent predicates therefore use a content-based tie-breaker, not physical insertion order.
If no candidate is ready, the implementation takes the first remaining member; that fallback is
not a cycle diagnostic or a proof that arbitrary dependency cycles are supported.

Compilation, restriction typing, and checking agree on the order because the first compilation
stamps it into the predicates. `compile_refinements` in `planning/predicates.rs` types each
predicate at its stage type, so a compiled predicate's type slots carry `{𝐷 | earlier}` for every
refinement applied before it. `dependency_order` reads those slots back as dependencies. Every
later site that orders the set (map-filter insertion, a correlated site's `filter_values` chain in
`planning/correlated.rs`, re-compilation, and the post-planning check) therefore recovers the order
of the first compilation, whatever the compiled terms are. The structural tie-break decides
only among predicates that had no dependency before their first compilation. The argument rests on one equality: the copy of an earlier refinement inside a
later predicate's types compares equal to its sibling in the set, which the shared
`PredMemo<Type>` provides. The order is not part of `RefinementSet` equality.

`application_elem_types` maps the chosen element types back to physical slice positions.
An in-place rewrite uses that mapping rather than zipping application-order types onto a
physical-order walk. The mapping uses the identity of borrowed slice members; type-blind equality
would not distinguish all occurrences reliably.

`CAMBRA_REFINEMENT_ORDER`, read in debug and test builds, sets physical set order: `forward`,
`reverse`, or `random:<seed>`, which draws one order per compiled program from the seed. CI runs
both test gates under `random`, so each run builds about half the programs' sets in each order.
It checks order-sensitive consumers and deduplication of equal predicate terms carrying different
embedded types; it does not establish a global theorem that every future consumer ignores physical
order.

#### Refinement-aware shape and post-inference checks

A refinement restricts values without changing the base's shape. Shape accessors use
`Type::peel_refinements`; `mut_value_type`, `as_feed`, and `is_place` preserve that distinction
when recognizing place types. Trait narrowing likewise examines operand structure without treating
the predicate as another type constructor to narrow.

Post-inference checks retain refinements in both adjacency constraints and reconstructed-result
reconciliation. A transformation must leave the recorded type supported by the reconstructed
type, not erase both sides to make them agree. The shared rules and their limits are specified
under [The post-inference check](#the-post-inference-check-shared-rules).

The check builds Γ from lexical and opaque binder types, as described under
[The scope a query runs in](#the-scope-a-query-runs-in). For
`x: Mut({Int where _ >= 0}) := 0` followed by `x := x + 1`, structural matching alone does not
establish the annotation: SMT proves the seed nonnegative and uses the read binder's declared
refinement to prove the write nonnegative.

The following construction sites preserve this requirement:

- `make_iterate` produces a refined domain from itself. `set_extent` and `refine_extent` propagate
  a join's satisfied predicates through the producer's function spine, including both sides of
  data functions. Refining only the codomain would leave the data domain inconsistent.
- `make_restrict` retains the restriction requested by the site, including a vacuous predicate.
  It cannot use `refine_with`'s true-predicate elimination when the consumer still requires that
  declared refinement.
- The cast-wrapped `groupby` lambda retains a Pi binder for the key referenced by its predicate.
  `recognize_groupby_sites` and `convert_groupby_pointful` recognize the dependent source and build
  `converse(c ≫ key) ≫ map(c)` at that source's type, including the group refinement. A bare member
  domain would claim every element belongs to every group.
- Join planning stamps `PermuteDomain` with the actual input morphism's type, including domain
  refinements. Stamping the builtin with an unrefined type while its application retains the
  refined input would leave the two nodes unreconcilable.

#### Feed places as invariant histories

A feed place's type is `Type::History` with `history_kind: HistoryKind::Append`, domain `𝐷`, and
value type `𝑉`. Its read view is the data function `𝐷 ⤇ 𝑉`; display writes `feed(𝐷 ⤇ 𝑉)`.
The same type constructor with `HistoryKind::Overwrite` represents `Mut(𝑉, 𝐷)`.
These are distinct types, not interchangeable spellings.

`emit_defer` creates fresh domain and value variables. For a bare `Defer` let RHS, `emit_let`
replaces the domain with rigid `ChanDom(d)`. `emit_feed` contributes a channel from its fed value;
`emit_define` constrains against the definition's entire type. Both statements return `Unit`. The
fresh domain in a feed contribution is constrained against the rigid channel name, not left
unconstrained. `channelize` later substitutes the assembled domain and removes defer constructs and
append-history place types. Downstream passes consume the resulting channel/value, not the place.

A structurally opaque target such as a lambda parameter receives a feed-place demand. Invariance
carries contributions back to the caller's channel. A bare defer binding is monomorphic; one
inside a generalized definition freshens with that definition. Captured variables still obey the
scheme cutoff, so freshening does not copy every history indiscriminately.

`constrain_go` implements these cases:

| Relation | Behavior |
| --- | --- |
| Histories of the same kind | Constrain both value types and both domains in both directions. |
| History against a non-history consumer | Reject; value-position typing emits reads explicitly. |
| Non-append shape against an append-history demand | Return `NotAFeed`; a scalar, a collection or an overwrite place cannot acquire feed capability. |

The invariant child constraints run under identity substitutions, not the Pi discharges accumulated
outside the place type. Transporting non-invertible discharges in both directions can make
incompatible substitutions meet on one child variable. Consequently, a binder-dependent refinement
inside a fed value is not discharged across the place type by this rule. Feed-through-UDF support
remains bounded by that limitation.

Neither history kind has a transparent subtype dereference. Expression typing emits value reads
through the shared `Type::read_value_type` operation before adding constraints. A Feed yields its
collection, and a Mut yields its value with refinements. Explicit borrow arguments preserve
places; ordinary arguments read values. Borrowing is inferred from the parameter's uses, and a
place annotation asserts it.

Invariant histories require these solver treatments:

- `extrude_invariant` links a level-crossing proxy to its original in both directions and records
  it under both polarity keys. It can upgrade an existing one-way proxy instead of reusing it
  without the missing link.
- Compaction stores kind, value, and domain in `CompactType::history_slot`. Materialization and
  simplification visit the children at the same polarity; the constraints have already propagated
  information in both directions.
These are history-specific rules. Data-function domains also have an
[invariance contract](#data-domains-are-invariant); histories are not the only invariant position.

### The binder slot, and why annotations do not outlive inference

A binder's `ty` is the type its references have, not necessarily its initializer's type.
An immutable deref-copy binds a value while its initializer can be a place. A mutable
introduction binds a history while its initializer is a value. Emission records the binding rule;
[Binder-slot resolution](#binder-slot-resolution) specifies how coalescing resolves it in place.

`user_annotation` is an inference input, not a post-inference source of type information.
Successful `infer` clears it from nodes and binders, including those inside refinement predicates.
The post-inference debug checks assert that annotations are absent. Failed inference retains
annotations for diagnostics; the success postcondition does not apply to that tree.

Clearing and checking traverse type slots as well as expression children. A group-by predicate
inside `Cast.target` can itself contain an annotated node, which a child-only walk misses.
Both traversals combine the type-slot and predicate walkers; see
[Type-slot coverage](#type-slot-coverage) for the shared traversal surface and regression test.

Later passes classify mutable binders from the resolved representation and binding construct,
not the erased annotation. `MutDecl` and borrowed lambda parameters bind mutable
places; ordinary lets read through mutable initializers.

### Annotation kinds: exact and bounded

An exact annotation `𝑥 : 𝑇` binds at `𝑇`, subject to `rhs <: 𝑇` or `arg <: 𝑇`.
A bounded annotation `𝑥 <: 𝑇` infers the binding's type with `𝑇` as an upper bound.

| Position | Exact `:` | Bounded `<:` |
| --- | --- | --- |
| Let | Complete holes from the RHS, normalize the annotation, and bind at it. | Bind through a fresh variable constrained below the annotation. |
| Parameter | Normalize the annotation and bind at it; callers must satisfy it. | Bind at a fresh variable with the annotated upper bound; body demands can further constrain it. |

The forms agree when the inferred type contributes no information beyond the exact annotation.
They differ for width and refinements, not just for complex annotations:

- `x : {a: Int} = (a=1, b=2)` hides `b`; the bounded form retains both fields.
- `x : Int = 5` discards the singleton; `x <: Int = 5` retains `Int@5`, which can satisfy an
  index-range obligation that a bare `Int` cannot.
- `def f(v <: {a: Int}): v.b` adds a body demand for `b` to the annotated requirement for `a`.
  Its callers must supply both fields. An exact parameter cannot silently acquire the extra field.

The forms can also deliver information to trait resolution at different times. An exact `Int`
parameter supplies that base immediately. A bounded parameter has `Int` above its variable, not
as a delivered value. Both `def f(x: Int): x + "s"` and the bounded spelling are rejected without
a call site; eager narrowing detects the former, while the
[requirement sweep](#requirements-are-read-together-once) checks the latter against its bound.
The semantic promise is the annotation; the diagnostic mechanism is not part of that promise.

An exact deref-copy uses the declared value type. With `y: _ = x`, completion instead supplies
the value read from mutable `x`, matching an unannotated copy. Neither form creates a writable
alias.

#### BoundedHole is a marker in a type slot, not a type

Lowering represents a bounded annotation as `Type::BoundedHole(𝑇)`. Normalization replaces it
with a fresh inference variable and records `𝑇` as an upper bound. It is an annotation marker,
not another runtime type or a new subtype constructor.

Each parameter carries its own annotation, so `def f(x: 𝐴, y <: 𝐵, z)` binds `y` at
`BoundedHole(𝐵)`, `x` at `𝐴` and `z` at its slot.

Structural traversals such as substitution can preserve the marker before inference. Constraint
and compaction rules must not consume an unnormalized `BoundedHole`; their unreachable branches
detect that violation rather than assigning it typing semantics.

#### BoundedHole cannot outlive inference

Normalization removes bounded markers from solver types, and successful inference removes the
original annotation slots. Both are necessary: erasing markers only from inferred `ty` fields
would leave the raw declaration available to later passes.

`collect_type_errors` reports `UnresolvedBoundedHole` if a marker survives in a checked type slot.
This is a compiler-invariant backstop, not a supported unresolved result. A marker passed directly
to constraint solving can fail earlier. The lifetime and failure-path qualification are the same
as [other annotations](#the-binder-slot-and-why-annotations-do-not-outlive-inference).

#### A Hole inside an exact annotation is still inferred

`complete_annotation` fills a let annotation's `Hole` positions from the inferred RHS before
normalization. A bare `_` therefore preserves the RHS type. A parameter has no initializer;
its holes normalize to fresh variables constrained by body uses and calls.

Completion retains the annotation's declared structure. It pairs equal-length tuples by position,
records by field name, function domains and codomains structurally, and history children by role.
Unmentioned record fields are not copied. A refinement keeps its declared predicates while filling
its base from the peeled RHS. Function codomains complete at the annotation's binder when an
invertible correspondence transports the initializer's variables there. A reindexing between a
whole input and its component parameters maps names to terms, so completion uses the initializer's
scope instead. The declared codomain closes at its own binder and opens in the chosen scope.
This preserves annotation binders where transport permits it and keeps unresolved variables out
of scopes that would require inverting a discharge. Shapes not handled by completion retain
the annotation and are checked by the later subtype constraint.

Completion is a structural operation, not a reverse subtype edge. Relying solely on one-way
`rhs <: annotation` constraints can leave holes minted at the enclosing level unresolved.
Incompatible annotations are reported as `AnnotationMismatch`; filling does not relax that check.

#### A `Mut(…)` annotation is exact

An annotation on `:=` must be an exact history annotation. `check_mut_decl_annotation` rejects a
plain value annotation `𝑥 : 𝑉 := 𝑒` and a bounded history annotation `𝑥 <: Mut(𝑉) := 𝑒`.
`mut_parameter_type` also rejects a bounded borrowed parameter.

The binder denotes the read/write place, whose value and domain are invariant. A bound on that
place is not a bound only on future stored values. Distributing the marker into
`Mut(BoundedHole(𝑉), 𝐷)` would change the meaning of the written annotation.
The surface syntax provides no nested value-ceiling form; see
[Exact and bounded annotations](../../../docs/chl-spec.md#two-annotation-forms-exact-and-bounded).

`normalize_annotation` rejects a `BoundedHole` wrapping a place type. This keeps the mutable
binder's type structurally recognizable by `mut_value_type`, write typing, and later
mutable-variable passes.

#### Exact annotations bound monomorphization

A concrete exact parameter annotation can prevent argument refinements from splitting the domain
part of a specialization key. A bounded parameter retains a variable there, so each instantiation
can receive the argument's singleton. `exact_param_collapses_specializations` checks a function
called at `1` and `2`: the bounded `Int` parameter produces two clones and the exact `Int`
parameter produces one for that program.

This is not an unconditional one-clone guarantee. Exact annotations may contain holes, generalized
eligibility depends on the whole type, and consumer demands can distinguish the codomain key.
The [key timing and precision limits](#key-timing-and-precision-limits) also apply.
Freshening copies a bounded parameter's obligations, so every instantiated argument is checked
against its bound rather than relying on a check performed once at the definition.

#### An annotation mismatch shows the type before the edge

An ascription is the edge `inferred <: annotation`. An `AnnotationMismatch` shows the inferred type
the annotation was compared with, so its message reads the bounds as they stood before that edge.
A failing edge can record bounds before it fails: `x: Feed(String)` over a feed of another element
type pushes `String` onto the element's variable first, and read after the edge the message says
the feed was inferred as `Feed(String)`.

The first write to a variable's bounds or suspension list sets aside its bounds and the length
of that list (`Solver::set_aside_bounds`). `BoundsBefore::read` renders the message with those
bounds and only the suspensions present before the edge. It restores the edge's bounds and
suspensions afterwards. Rendering runs only for a failed edge or a recorded barrier bound.
Function kinds and obligation candidates retain their post-edge state. If the edge pins a function
to data before it fails, the inferred type in the message can therefore show a data arrow.

### Flowing In: normalizing annotations

`normalize_annotation` consumes `ccl::Type`; it does not translate into a separate solver language.

| Input position | Normalized representation |
| --- | --- |
| `Hole` | Fresh inference variable at the current level and telescope. |
| `BoundedHole(𝑇)` | Fresh variable with a recursively normalized upper bound, excluding history wrappers. |
| `SharedHole(id)` | One variable reused for every occurrence of that id in the inference context. |
| Refinement | Normalized base with its predicate set retained. |
| Structural type | Recursively normalized children; shape, tags, and kind information retained. |
| Existing inference variable or leaf | Retained. |

A named function extends the telescope for its codomain. Its domain and carried witness kinds
normalize at the enclosing scope. This ensures variables minted inside dependent annotations have
the binder context needed by [stored bounds](#scoped-inference-variables-a-stored-bound-closes-against-a-telescope).
Annotation predicates are visited by the expression-typing rules as well; retaining a predicate
set during structural normalization does not itself infer those expression trees.

#### A shared hole naming a domain states an equation

A comprehension and a statement loop encoded as a collection visit the keys of their
opened source. Lowering gives the generated key parameter, the source reads, and the result
collection's annotation one domain hole. Inference allocates the shared variable when it
binds the parameter, in the scope enclosing the body. A filter refines that same base
domain with its predicate. Keeping the keys that pass preserves their positions, so
filtering `box([0, 9])` by `x > 1` keeps the key `1`.

Each run of a module has its own copy of the loop. Linking gives the copy a fresh
hole for each shared hole in the module, preserving the equation within that run.
Two runs may then walk sources with different key domains.

A predicate or index term can itself contain a comprehension. When inference stores the
typed term, each shared hole in its annotations holds the variable it names. Copying the
term gives its binders fresh names. The copy reads the variable under that same renaming,
so a domain that depends on a loop position still reads the position of this copy.

The variable a shared hole normalizes to when it is written as a function annotation's domain
names one domain (`InferVar::names_domain`, marked by `normalize_annotation`). An edge between
two functions whose domain is that variable takes the invariant-domain path even while neither
kind is known, so the domains are drawn in both directions
([Data domains are invariant](#data-domains-are-invariant)). Normalizing the annotation
marks the shared variable. Instantiation copies the mark onto the new variable.
The collection a comprehension walks is an `Iterable::elements` call, whose type is a variable
until the [collection rule](#a-collection-is-answered-off-the-table) relates it to the source, and
the source's domain reaches the annotation through that variable.

When a closed type bounds a position on both sides, the position equals that type. The bounds
can reach it through other variables, provided each edge relates the whole variables without
a substitution. Compaction keeps that witness and omits other closed bounds when subtyping
proves them redundant in their original direction. For example, a key proved to be in `0..3`
is a lower bound on the shared key type. A use accepting any `UInt` supplies an upper
bound. Once the domain is known, either check can follow a term substitution that leaves
the closed types unchanged. A join or witness elimination still needs its own comparison.
Two distinct domains stated as equations still conflict.

Negative compaction has a different responsibility: it reads constraints already admitted.
A witness demand is checked against its candidates by `constrain_go`. A witness reference and
a concrete atom surviving at one materialized position remain distinct shapes and produce
`IncompatibleBounds`; compaction does not invent an equality to reconcile them.

### Flowing Out: coalescing

`coalesce_compact` constructs a materialized `Type` from the compact graph; `coalesce_node`
writes the result into the AST. The standard shape cases are specified under
[Materialization outcomes](#materialization-outcomes), rather than repeated here.

An empty product contribution is a separate error case. Positive merging can intersect two field
sets down to no common field. `materialize_record` rejects that empty map as `IncompatibleBounds`;
it does not infer `Unit`. Constructing an empty product explicitly uses the language's unit rule,
which is different from finding no shared field in a join. See
[The empty product is unit](../../../docs/chl-spec.md#66-the-empty-product-is-unit).

Variants materialize in `BTreeMap` tag order and retain their openness marker. Payloads use the
enclosing position's polarity. Tag identity, not vector order, is the contract for later consumers;
positional variants display as `𝐴 | 𝐵 | 𝐶`.

Refinement sets are reattached through `Type::refined`. An empty set yields the bare materialized
type. No physical predicate order becomes part of that type's equality.

The solver has no occurs check, but materialization rejects retained recursive-variable definitions
with `RecursiveType`. A self-applicator `\x -> x(x)` is one: its parameter's type `𝑇` flows into
its own domain, `𝑇 <: 𝑇 ⇒ 𝑅`, so it is refused whether or not anything calls it
(`test_self_application_is_refused`). `self_application_rejected_without_panic` checks that
applying one to a non-function fails cleanly.

---

## 4.5 Dependent refinements via Pi types

[dependent-types.md](dependent-types.md) maps every dependent form, what binds it and how each is
eliminated. This section specifies Pi types, how a stored type references a binder, and what happens
to a type that leaves a binder's scope.

A dependent function's result type can reference its argument. `Type::Fun` records an optional
term binder in `name`; `(𝑘: 𝐾) ⇒ 𝑉` binds `𝑘` in `𝑉`, not in `𝐾`.
For a grouping, the collection at key `𝑘` has a domain refined by
`__elem ▷ xs ▷ key_fn == 𝑘`. Applying the grouping at `𝑘₀` substitutes that term into the
result refinement.

`emit_lambda` names the parameter in the live function type. Coalescing retains the name only
when `codomain_depends_on` finds a dependency, including an indexed reference. Ordinary
non-dependent output therefore need not retain a Pi name. The name is an opening address and
display spelling; closed bound-reference identity is specified below.

A function built after inference around a codomain read off its body is typed by the same rule:
`Type::fun_over` builds a closed Pi when `codomain_depends_on` finds a dependency and an
unnamed function otherwise. `Expr::lambda` types every lambda it builds this way.

Three mechanisms have distinct responsibilities:

- `Subst` transports term references and typed replacement expressions through types and terms.
- Inference-variable telescopes constrain which free names a stored bound may reference.
- Pi closing and opening convert references between stored indices and the names or arguments
  used by a reader.

Instantiation allocates variables for the quantified parameters; it is not term substitution. Predicate allocation
sharing is a separate contract described under
[Predicate memo contexts](#predicate-memo-contexts).

### Substitution and bound transport

For term binders, `Subst` stores `Mapping::Rename` and `Mapping::Discharge`. A rename replaces a
name; a discharge replaces it with a typed expression. The same infrastructure also has witness
mappings, but term substitution does not freshen `InferVar` identities.

`apply_expr` and `apply_type` return transported structures. `rewrite_expr` rewrites an owned term
in place. Both reach type slots and type-borne predicates, respect binders, and use predicate memos.
An unchanged predicate can retain its allocation. A returned expression copy is not necessarily an
allocation or `NodeId` no-op: expression-copy identity follows the provenance rules.

Both modes enumerate carried types through `TypedExpr::walk_type_slots_mut`, including feed
rows, cast targets, binder declarations, annotations and transaction parameters. Transport
rebuilds child terms under their binder crossings before applying the substitution to the
rebuilt node's slots. A `For` target's types are transported under its position binder; other
slots use the node's ambient scope. A slot is transported once; simultaneous renames are not composed by
visiting it again.

`Mapping::as_expr` gives a renamed variable the replaced occurrence's type and copies a discharge's
typed argument. The in-place variant preserves the replacement root's occurrence identity.
Substitution must not discard type information merely because it changes the referenced name.
Predicate interiors can subsequently be coalesced; they are not excluded from the type-slot walk.

Capture avoidance depends on the binder discipline and the substitution's scope handling.
Assertions check violations instead of silently alpha-renaming arbitrary input trees. This is an
implementation contract, not a proof that malformed substitutions cannot be represented.

A replacement stands in the substitution's outer scope. Crossing a function codomain, a
dependent tuple component, or a family body increases the distance of the replacement's
references to enclosing type binders. References bound within the replacement keep their
distances. A function codomain crosses a binder position even when the function is unnamed.

#### Every binder is bound in one place

A substitution is keyed by name and composes by name, so a name bound at two sites would be one key
for two binders. Every binding site inference sees binds a name that no other site binds.

- A term placed at more than one position is copied with fresh names for the binders it introduces
  (`scope::freshen_bound_names`). Lowering's `MintedTerm::copy`, a comprehension's filter nest,
  inlining's copy of a function at each use, and a substitution's discharge at each occurrence it
  replaces copy this way.
- A run copies its module's statement chain. The copy renames the binders each definition
  introduces (`scope::freshen_definitions`), and the run's uniquify scope renames the chain's own
  binders.
- Each run or import of a module binds its own copy of each function of the module's instances.
  Linking renames the function's binder in the copy and records the copy against the instance's
  declared binding (`InstanceTable::note_copy`). A call the instance answers takes the innermost
  copy in scope.
- Each instantiation of a let-generalized binding binds its own copy of each binder the definition
  binds. The scheme records the definition's enclosing telescope at the binding. A lexical
  name in a recorded bound must be in the holder's telescope, so a unique or synthetic
  binder in the copied state is either captured from that definition scope or introduced
  inside the definition. Ownership does not depend on the use site's telescope
  (`is_definition_binder`). The instantiation names each owned binder in its source inventory
  afresh (`FreshenCache::binder_name`). That name replaces the binder in copied variable
  telescopes, type labels, capabilities and substitutions, including binders a discharged term
  introduces (`Subst::mentioned_names`). Bounds, kinding constraints, guarded bounds, kind
  edges and trait obligations enter the copy under the fixed correspondence.
  A variable at or below the cutoff is not copied. Its bounds keep the definition's names, so
  the instance reads it as `𝑉‹ρ›`, suspended under the renames `ρ` of the binders it stands under.
  An operator template has no definition inventory and assigns its names as freshening reaches them.
- Specialization re-emits the retained lowered definition in its lexical scope. It gives the
  definition fresh binders and checks it at the type of the use. A nested definition records
  the binders and the parameter values of that specialization.
- A copy shares its origin's inference variables, and a variable's telescope names the origin's
  binders. A discharge copy placed during inference is therefore well scoped only while no
  variable it holds has a bound that names a binder the copy renamed. In debug builds,
  `assert_well_scoped` checks this at every `settle`.
- A predicate shared by allocation across several type slots is one term, bound once. Emission
  types it once per occurrence (`emit_bare_predicate`), and each typing is its own problem, so each
  freshens the binders of the copy it types.
- Closing or opening a function's binder (`PiWalk`) converts a predicate that reads the binder
  into a new term. A converted term that holds no inference variable renames the binders it
  introduces. A converted term that holds one keeps their names, because the variables it shares
  with the original have bounds that name the original's binders.
- In debug builds, `scope::assert_binders_unique` checks at inference entry that each name is bound
  at one site.
- Refinement equality compares a predicate's interior binders by position
  (`eq_term_modulo_ty_slots`), so a renamed copy of a predicate equals its origin.

A refinement's discharge postcondition uses the substitution inside its predicate, with element
indices shifted by one. A discharged name can remain when a replacement term introduces it from
the destination scope. Simultaneous substitutions insert their replacement terms as written.

#### A composition maps each binder one way

`Subst::then(𝑎, 𝑏)` applies `𝑎`, then `𝑏`, so `𝑏` acts on the frame `𝑎` maps into. A binder that `𝑎`
discharges, or renames to another binder, is not in that frame, so `𝑏` has no entry that sends it
elsewhere. An identity rename on either side leaves the binder in the frame. In debug builds,
`then` panics on a binder for which `𝑎`'s mapping, carried through `𝑏`, and `𝑏`'s own entry
disagree.

When a composition returns a reference to its source binder, the reference still reads that
binder whether the final step renames it or passes it as a value. If the second substitution
holds the binder with a `let` exit, the composite holds that definition.

A contribution's join can leave its binder in the frame. A place received through a parameter
crosses the signature's earlier parameters, which the history's type stands under ([A contribution
crosses the binders after its target](#a-contribution-crosses-the-binders-after-its-target)). The
join reads no value of the binder, so `𝑏`'s entry for it acts only on what `𝑎`'s other entries map
to it. `then` carries each of those through `𝑏` under its own key: a discharged term, a discharged
witness's type, and an elimination's term alike. `then` does not check the binder. Every other join
is checked.

A composition meets this where each half is read in the frame it acts on. A walk over the bound
graph keeps the entries for the frame it reads in: `Subst::binders_in` at each variable, and
`Bound::reading_subst` at a bound on an instance. Compaction uses it for both
directions, including the opposite bounds read at an invariant domain.
`Subst::then_in` composes both halves in
the source variable's scope. The corresponding concrete type operation, `then_on_types`,
uses the type positions the substitution can act on. Each half of a closure bridge keeps the entries
for its own edge's frame ([Native bound edges and closure](#native-bound-edges-and-closure)).

A type `let` shadows an outer substitution's entry for its binder. The remaining substitution
acts on the definition and the body. `Subst::under_type_let` carries this scope into the solver's
type walks. Applying a substitution to a stored type rewrites the definition, then composes its
local scope exit with the shadowed substitution before descending into the body. This makes the
definition available to suspended variables and visits the body once. The result holds the
definition where its binder is read.

A witness projection through a type `let` reads the definition's free names. The local
name stays inside the substitution. When two successive projections eliminate the same
witnesses, the first consumes them. If the second has no witnesses left to project, its
term contributes no reads. Composition therefore combines the witness operations before
keeping the local definitions that their terms need. Two copies of a collection read
can then use the same local name under different function parameters.

#### Native bound edges and closure

A stored `Bound` has a type and a substitution on each side of its relation:

| Entry held on variable `𝑉` | Meaning |
| --- | --- |
| Upper | `𝑉‹self_subst› <: ty‹ty_subst›` |
| Lower | `ty‹ty_subst› <: 𝑉‹self_subst›` |

Ordinary edges use identity substitutions. `constrain_go` carries both substitutions while
decomposing types. A function-domain comparison swaps sides; it does not invert a discharge.
The codomain comparison aligns binder names with `Subst::aligned` when required. Variable arms
record the resulting relation in its native direction. Pre-inverting a discharge would lose the
argument replacement, including when a concrete function reaches an earlier opaque application.

When an edge discharges a witness, comparison and compaction apply the full substitution to the
witness reference before reading the replacement type. If the discharge projects the witness of a
local collection, the replacement holds the collection's definition under a [type `let`](#a-type-let).

A variable's side of an edge keeps only the entries that can act on the variable
(`Subst::acting_on`). A variable's content names only its telescope's binders and the witnesses its
witness scopes may bind ([The invariant](#the-invariant)), so these entries leave it unchanged and
are dropped:

- an entry, rename or discharge, for a binder outside the variable's telescope;
- a witness entry, rename or discharge, for a witness no witness scope of the variable may bind;
- an explicit witness map (`Elim::Map`) that relates to none of the variable's witness scopes,
  when no entry applied before it acts on the variable.

A kind respelling (`Elim::Onto`) stays on the edge. A later kind bound can relate the kinds and
make the same respelling act on that edge's witnesses.

`constrain_go` restricts each side that is a variable, on entry, so one constraint reached along
several paths, each composing the binders of the dependent applications and lambdas it passed
through, is one edge, recorded once.

The restriction reads the variable's scopes when the edge arrives, and nothing restores a dropped
entry. It is exact under two premises: an opaque binder is entered where its function body's walk
starts, before any variable of the body is minted, and a witness entry or respelling reaches a
variable only after the kind edge that puts its witness or kind in the variable's scope. Debug
builds record every dropped entry and assert, when the run's solver drops, that none acts on its
variable then.

A side that is not a variable keeps the entries for the names its type reads and those that act on
a variable it holds (`Subst::acting_on_type`), where a variable arm records the edge and closes it.
Each half of a bridge (below) acts in its own edge's frame, the holder read through that edge's
holder side (`Subst::instance_context`), and keeps only the entries for that frame's binders.

A walk over the bound graph carries a substitution from the position it started at: compaction,
a specialization key, a barrier variable's lower bounds, and a walk over funkind edges. At each
variable it keeps only the entries for that variable's telescope (`Subst::binders_in`). An entry
for any other binder is from a scope the walk has left, and composing it with the variable's own
bounds would map one name two ways. At a bound whose holder side discharges a binder, the walk also
drops its entry for that binder before composing (`Bound::reading_subst`). The bound states a fact
about an instance, whose context holds the binder's image and not the binder
([An edge through a discharge is a fact about an instance](#an-edge-through-a-discharge-is-a-fact-about-an-instance)).
A binder the holder side renames, itself included, is still in that context, and the walk's entry
for it acts there.

When lower and upper entries meet at one holder, `bridge_holder_gap` reconciles their holder views
at a common instance: it returns `τ_L` and `τ_U` such that `lo; τ_L` and `hi; τ_U` act alike on
the holder, and applies each to both sides of its edge. Each rule reads a common instance off the
two views:

1. Identical views need no bridge.
2. Views that differ only in entries the holder cannot name act alike on it, so
   `L <: 𝑉‹lo›` and `𝑉‹hi› <: 𝑈` meet at one type and need no bridge. The entries compared are
   the ones `Subst::acting_on` keeps.
3. If either view is invertible, compose its inverse forward with the other view. A discharge is
   not invertible, including one whose term is a bare variable
   ([An edge through a discharge is a fact about an instance](#an-edge-through-a-discharge-is-a-fact-about-an-instance)).
4. Two views meet where their discharges do (`Subst::common_instance`). Each view is its
   discharges, read back into the holder's frame, followed by its renames. Two discharge parts
   that map disjoint binders meet where each takes the other's entries, with its own applied to
   their terms, and each view's half of the bridge undoes that view's renames first. A call's
   `[lo ↦ 0, y ↦ 0]` and a body's `[𝑎 ↦ y]` meet at `[lo ↦ 0, y ↦ 0, 𝑎 ↦ 0]`. A body reaching
   a copy of its definition, `[lo ↦ lo′, y ↦ y′, 𝑎 ↦ y′]`, meets the call at the same instance.
   This holds while at most one of the two discharge parts reads a binder the other maps.
   A discharge view also meets a view that it becomes by taking the latter's entries for the
   remaining binders. For `[record ↦ x]` and `[record → arg, x → arg]`, applying `[x → arg]`
   to the first view gives the second view's image for both binders.
5. Otherwise, split rename and discharge parts. Equal discharge parts, compared modulo term type
   slots, permit a bridge through an invertible rename part.
6. Whole views equal modulo type slots also need no bridge.
7. Views with no common instance read off them are two instances of `𝑉` that nothing relates:
   `L <: 𝑉[𝑥 ↦ 𝑎]` and `𝑉[𝑥 ↦ 𝑏] <: 𝑈` say nothing about `L` and `U`, and the closure draws no
   edge (`bridge_holder_gap` answers `None`).

When closure renames a binder of the active comparison, the renamed binder carries that
comparison's scope and domain into the common instance. The same scope-exit rule applies if a
derived edge carries that binder out of its scope.

`ConstrainCache` records the side-substitution pairs seen for each `(lhs, rhs)` type pair.
Two applications such as `g(0)` and `g(1)` must not collapse solely because the underlying variable
pair is equal. This cache breaks repeated edge processing; its existence alone is not a general
termination proof for arbitrary substitution-bearing graphs.

`Bound::render_subst` combines the content substitution with the inverse of the holder
substitution in the content type's scope. Closure and watch transport compose substitutions
in the scope of each type the substitutions act on. If the holder substitution is not invertible,
it preserves the invertible rename part and leaves the discharge part unapplied: the content is
already in the post-discharge context. A non-injective rename part can also fall back to identity.
Debug checks require every untransported binder to be absent from the content as the content
substitution leaves it. Both sides of a dependent application discharge the parameter, so content
naming it is in the post-discharge context once its own substitution has acted.
Dropping the whole mixed substitution would also drop useful renames.

A bound under a discharge is a fact about an instance of its holder, which compaction reads as
[An edge through a discharge is a fact about an instance](#an-edge-through-a-discharge-is-a-fact-about-an-instance)
states.

Bound eligibility depends on the holder's own content and the bound's holder substitution.
The graph is fixed during a compaction walk, so `CompactState::own_bounds` caches this decision
by holder and bound side. Different incoming substitutions reuse the flags, then render each
eligible bound under their own accumulated substitution. A later walk checks eligibility again.

`compact_go` accumulates these rendering substitutions while following bounds and forces the
composite at refinement leaves. `RefinementScope` reads each predicate under the functions
enclosing that position. Identity transport preserves an unchanged predicate.

#### An edge through a discharge is a fact about an instance

An edge `𝐿‹ℓ› <: 𝑉‹σ›` states `𝐿[ℓ] <: 𝑉[σ]`, a fact about the instance `𝑉[σ]`, where an entry of
`σ` other than a rename acts on `𝑉` (`Subst::states_an_instance_of`): a discharge or join of a
binder in `𝑉`'s telescope, a discharge of a witness `𝑉` may name, or an elimination of the sum `𝑉`
may resolve to. The same holds for an upper edge. A rename only respells `𝑉`. The instance's
context (`Subst::instance_context`) is `𝑉`'s telescope with `σ`'s binders removed and the names
their images read added, as a suspension's telescope is
([A substitution reaching a variable suspends on it](#a-substitution-reaching-a-variable-suspends-on-it)).
The witnesses it may name are those `𝑉` may name that `σ` does not map, and those `σ`'s witness
half puts in. Each reader of a variable's bounds treats such an edge as follows:

- **Closure** uses it like any other edge. Substitution preserves subtyping, so `𝐿 <: 𝑉` and
  `𝑉[σ] <: 𝑈` give `𝐿[σ] <: 𝑈`, and two instances meet at a common instance where one exists
  ([Native bound edges and closure](#native-bound-edges-and-closure)). The edge is recorded on `𝑉`,
  so a bound that reaches `𝑉` later closes against it.
- **The record-time scope check** reads the bound's names in the edge's frame
  (`Bound::content_names`) against the instance's context (`Bound::scope_gaps`). The readers that
  measure a bound's gaps before it is recorded read them the same way: `codomain_binder_gap`,
  `param_reads_binder`, and `crossed_codomain_binders` (`Bound::reachable_gaps`). The witness half
  of the check runs only under `debug_assertions`.
- **Compaction and the specialization key** read it as `𝑉`'s own content only where `𝑉[σ]` is `𝑉`
  on it (`bound_is_own`). Its content, read back into `𝑉`'s frame, names nothing outside `𝑉`'s
  telescope: its own names (`Bound::rendered_names`) and what each variable it holds reads
  (`ContentWalk::reads_of`), less the names a function type in the content binds around that
  variable. And `𝑉`'s own content does not name what `σ` replaces: `content_mentions` walks `𝑉`'s
  own bounds and maps the queried names back through each bound's rendering substitution. It
  applies nothing, so it mints no suspension. An elimination
  ([An elimination reads a sum through a term](#an-elimination-reads-a-sum-through-a-term)) acts
  on `𝑉` unless `𝑉`'s funkind settled plain. A fact about `𝑉[σ]` that these walks do not read
  stays out of `𝑉`'s answer and reaches the variable that stands for the instance.
  When `σ` substitutes a value argument, a rename into a held type `let` can read that
  definition specialized at the argument. A bound that depends on this read stays on the
  instance.
- **The domain join** over `𝑉`'s lower bounds (`distinct_data_domains`) compares two collections
  where they bound one type: both on `𝑉`, both on one instance, or one on `𝑉` and one on an
  instance, with the instance's substitution applied to the first's domain. Collections on two
  different instances bound two types and do not conflict.

No reader treats a discharge as a rename. Inverting `[𝑥 ↦ 𝑦]` restates a fact at the value `𝑦`
takes as a fact at every value of `𝑥`. It also gives the renamed occurrence the type it had as
`𝑦` (`Mapping::as_expr`), where a call's argument carries a witness binder the parameter's type
does not.

One program breaks this today: a join of a family parameter's values at two keys,
`sum(g(a) if c else g(b))`, records a fact about the instance at `a` on the instance at `b`, and
the record-time check panics on it (`a_join_of_a_family_parameter_s_values_at_two_keys`, in
`tests/it/compilation_pipeline/family_parameters.rs`).

#### Discharge is application

A discharge-bearing bound represents applying a dependent type to a term argument. Its substitution
domain accounts for names permitted in the stored type before that application is forced.
`Subst::invert` does not invert a discharge; it accepts only injective rename mappings.

A compute application can use the callee's result variable directly when its telescope excludes
the callee's arguments and it has no witness scope. Argument and capability checks still run
against the callee's type. A dependent result retains its substitution.
A call's demand can use the callee's scope when its domain is already known. Every additional
caller binder that the domain can read must enter that scope before the demand's formal,
including the binders needed by its index types.

Pi indices do not eliminate every name-based transport operation. Live bounds still name
telescope entries, and the closure bridge still uses `Subst::aligned`. The cases and failure mode
are specified under [Native bound edges and closure](#native-bound-edges-and-closure).

#### A substitution reaching a variable suspends on it

A substitution `σ` applied to an inference variable `𝛼` denotes `𝛼[σ]`: whatever `𝛼` resolves to,
with `σ` applied. `Subst::apply_type` cannot compute that while `𝛼` is unresolved, so it returns a
variable standing for it. The variable `𝛽` carries `𝛼` under `σ` as both its lower and its upper
bound (`Bound::suspended_on`), so compaction applies `σ` to `𝛼`'s content as it walks to it, the
way it applies an edge's substitution. `𝛽`'s telescope is `𝛼`'s with `σ`'s domain removed and the
names `σ`'s range reads added, and it shares `𝛼`'s kind.

`𝛽` is recorded on `𝛼`, so a later application of the same `σ` finds it, only when a write mints it:
recording a constraint. A read, a compaction or a materialization (`Solver::read`), keeps the
suspensions it mints for the rest of the outermost read, so a walk that meets `𝛼[σ]` again reuses
`𝛽`, which ends a walk through a cycle, and forgets them when it ends. A read then leaves nothing on
`𝛼`, so what a later read or a freshening finds there does not depend on which reads came before.
A constraint entered during a read opens a write scope (`Solver::write`), suspending the read's
private map. It records its own suspensions on their variables. A further substitution on a view
minted in the same read is composed directly on its source, because the view has no further
constraints. A nested write ends that guarantee for the previous views.

A substitution whose entries act on neither the term nor the witness scopes of `𝛼` leaves `𝛼`
unchanged, by the variable's scope invariant ([The invariant](#the-invariant)). A correspondence
from a term binder to itself leaves no entry and creates no suspension. The suspension's bound
keeps `σ` whole. Other bounds have
their witness half applied when they are stored (`Bound::with_subst`), and here that application is
`𝛼[σ]` again.

A substitution crossing into a refinement's predicate passes under the refinement's element binder,
where every element reference it acts on or puts in place is one refinement further out
([A refinement's element is referenced by index](#a-refinements-element-is-referenced-by-index)).

Compaction already applies a substitution to a variable met in a type's structure, by walking the
variable's bounds under it. A variable met in a type slot of a term the type holds is different.
The slot is part of a refinement's predicate, which compaction forces whole
(`Subst::force_refinement`), and coalescing resolves the slot later, on its own
(`coalesce_type_predicates`). Without the suspension, `σ` misses what the slot resolves to. A
dependent type holds terms whose slots are such variables: a loop's source read at a position, a
`let`'s definition, a key's projection. Discharging a loop variable into one leaves its slots
naming the variable once they resolve.

### Dependent application and reconstruction

A unary compute call with a known binder-free signature reads the function's codomain as its
result. The function comparison checks the argument and delivers the call's capabilities.
A materialized empty capability clause is checked directly. A clause that can still contribute
capabilities gets a call-site variable that flows into the enclosing body through its filter.

Other calls in `InferCtx::apply` create a fresh expected binder with `Name::solver_arg` and a result
variable. The result is the expected function's codomain, so it is minted under the binder.
When the application leaves its function kind to inference, a known compute callee supplies that
kind. A unary compute call can use the argument type as its expected domain where the callee
can read that type. If the argument type reads a caller-local name outside an inferred callee's
scope, the call checks the argument against a separate domain in the callee's scope.

The expected compute function becomes an upper bound of the variable for the callee.
When the callee stands at a shallower level and the domain fits there, emission creates
the fresh parts of that bound at the callee's level. For example, in `f(f(x))` with
`x: Int`, the temporary holding `f(x)` needs no proxy for the result of `f`. A domain
that retains a deeper variable still crosses levels with its result by extrusion.
The call expression always receives its own result at the caller's level, with the
actual argument substituted into the result and capabilities.

A known compute parameter
list can use its actual argument types as domains when no parameter domain reads an earlier
formal, including through an unresolved type or capability. A unary lookup can use the argument
type when a whole-scope plain collection bound gives it that same invariant domain.
Other applications mint domain variables. The rule emits the constraints described under
[Apply is one-way](#apply-is-one-way). When the codomain still needs inference, a fresh variable
receives the result as a lower bound with the binder discharged to the argument.

A lookup on a plain collection whose type already states a codomain reads that codomain at the
argument. A compute call also reads the declared codomain at its arguments when that type is free
of solver handles and free witness references. The shape, argument and capability checks still
apply. A result of type `V(k)` thus stays a family application at the supplied key.

The discharge stays suspended while the result's refinements are in the bound graph. Coalescing
forces it after the function correspondence has reached the result. The expected binder is fresh
even when the dependent function's type is already known. The application's temporary
correspondence has its own scope.

`CheckCtx::apply` reads the function through `Type::read_view` for all three operations: shape,
argument constraint, and result discharge. For a dependent recorded function, `discharge_codomain`
opens indexed references at the argument and handles any remaining name-spelled references.
Checking reconstructs this result instead of starting another inference pass.


### Scoped inference variables: a stored bound closes against a telescope

An inference variable carries the term-binder telescope at its creation, and resolves to a type
naming those binders and nothing else. A stored bound may name a binder of its own edge
substitutions, since the edge maps it, but what the edge maps it to lands in the holder like
anything else. Separately, references bound by functions inside a stored type use Pi indices.
These mechanisms let the solver check scope at record time and compare closed types without
depending on their binder spellings.

A group-by annotation can place its refinement on a variable outside the function node that
visually contains the key binder. The variable's telescope, not that node's shape, determines
whether the free key reference is permitted. A later whole-tree scope check cannot replace this
record-time obligation.

#### The invariant

A variable resolves to a type naming its telescope's binders and nothing else. Every test that
decides a substitution leaves a variable alone rests on this: a binder outside the telescope is
one the variable's content cannot name
([A substitution reaching a variable suspends on it](#a-substitution-reaching-a-variable-suspends-on-it)).

A bound on a discharged instance may read the free names of the terms supplied for its binders,
including the collection from which a witness elimination projects its witnesses.
Codomain constraints check for escaping binders in that instance's context. A lower bound joins
over a codomain binder only if the instance does not already name it.

Two checks hold it, because no single point sees the whole of what a variable resolves to:

- **At record time**, `bound_scope_gaps` reads a bound as its edge leaves it: each free term name
  of the bound's type, with a name the edge discharges replaced by its term's names and one it
  renames by the target (`Bound::rendered_names`). Every name read that way must be in the
  holder's telescope. A bound on an instance of its holder is read against the instance's
  context instead
  ([An edge through a discharge is a fact about an instance](#an-edge-through-a-discharge-is-a-fact-about-an-instance)).
  `enforce_bound_scope` panics on a gap in every build, naming the holder, bound side, and
  escaping reference. A bound's type can hold variables whose content is not known yet, so this
  sees the names the bound states, not what those variables bring.
- **At resolution**, a debug build checks the type each variable resolves to against its
  telescope (`assert_resolves_in_scope`).

Both are internal invariant failures, not recoverable user diagnostics, with two exceptions at
record time, both reported before the bound is recorded:

- **A variable standing for a type chosen outside every binder of its type** records what it
  stands for (`InferVar::stands_for`), as do its proxies and suspensions. These variables include
  instances of declared type parameters and holes in constant families. A lower contribution
  across a comparison binder must hold for every possible input. A singleton domain supplies
  its only value. A transparent local can carry its definition in a type `let`. Otherwise the
  ordinary join can remove a covariant refinement of the argument or result.
  A bound from the value's side of the edge that still reads an unavailable binder gives it
  a value differing with the binder:
  `ConstrainError::ParamReadsBinder` (`docs/chl-spec.md`, "Family parameters"). The value is on
  the left of an edge the descent has swapped the sides of an even number of times, and on the
  right otherwise (`ConstrainCache::value_on_right`). Every edge that relates the sides the other
  way round swaps them, the second direction of an invariant pair included. For invariant
  keys either direction can expose the dependency. When a collection crosses a binder,
  `joined_keys` identifies any key refinement that the join cannot preserve. The solver
  reports the parameter and the binder before the join loses the binder's declared name.
  In a one-way comparison a bound from the demand's side can read a binder the value does
  not. The second exception applies if the comparison introduced that binder.
- **A gap naming a scoped binder** (`ConstrainCache::scoped_binders`) can occur in a body,
  a quantified subtype premise, or a dependent tuple's later component. `InferCtx::scoped_input`
  tracks function parameters, pattern and handler bindings, and loop inputs while
  checking their bodies. A function comparison tracks the parameters of
  both functions throughout the comparison. In `f(f(v))`, for example, supplying the type of
  `f` during a domain comparison can deliver a bound mentioning `v` through the inner call.
  This tracking detects bounds that leave a scope. The parameter's name still enters scope in
  the written type only after its declaration.

  A variable outside that scope has one type for every value of the binder.
  A lower bound is the join over those values. Bound recording composes its content side
  with the exit for each binder it can reach (`crossed_scoped_binders`). A singleton supplies
  a substitution. Before a join removes a local definition, the solver can use the
  singleton type of its value. For example, `y = f(v)` can have type
  `{Int where _ == v + 1}`. Substituting `v + 1` for `y` preserves the result
  when the join removes `f`. The solver reads only the contributions to the
  local value and rechecks the comparison if those contributions widen.
  A substitution can expose an earlier input, such as `v` in `v + 1`.
  When retrying the comparison, the solver looks up that input's domain if
  the input lies outside the comparison's original scope.
  For each remaining comparison binder, a `Mapping::Join` lets compaction
  decide each refinement naming it by its position in the bound
  ([A contribution crosses the binders after its target](#a-contribution-crosses-the-binders-after-its-target)).
  If the joined bound still reads a comparison binder, the solver reports the unsupported edge
  before recording it. For example, a single element type cannot stand for collections whose
  invariant domains still depend on the outer key.
  A bound reaches a binder by naming it, or by holding a variable whose telescope holds it
  (`Bound::reachable_names`), since that variable's resolution can name it later.
  `max([x * x for x in xs])` bounds the aggregate's element below by
  `{Int | __elem == xs(𝑘) * xs(𝑘)}` at each key `𝑘`, and the element is `Int`.
  `set([(x ^+ 1, 0) for x in xs])` bounds the set's element below by `(?𝑒, Int@0)`, with `?𝑒` in
  the scope of `x`, and the element's first component is `Int`. An upper bound is a meet.
  On a declared singleton domain this is the same substitution as for a lower bound.
  An input observed so far cannot justify that substitution because another can arrive.
  The solver does not compute general meets. Before reporting `scoped_binder_gap`, the solver checks
  whether the requested witness projection follows from an upper bound already valid
  throughout the variable's scope. For example, a bound at every collection `c` also
  holds at `elements(xs)`. A bound recorded at one particular collection proves nothing
  about the projection at another.
  When closing a variable's bounds, including guarded bounds, a definite mismatch takes
  precedence over a not-compiled-yet edge. If no definite failure occurs, the first
  not-compiled-yet edge is reported.

`InferCtx::fresh` passes the current telescope to `InferVar::fresh_in`. Emission extends that
telescope for term binders, and normalization extends it when descending dependent annotations.
The scope invariant also applies to bounds recorded during specialization and post-pass derivation.

An operator scheme's template stands nowhere but under its own functions, so a template variable's
telescope holds only the binders of the functions it stands under: `box`'s element variable
stands under `__box_k`. Instantiation names each such binder afresh, and a copy stands at the use
site's telescope with its template binders entered after it, as that instantiation names them
(`FreshenScope::Template`).

An opaque binder is bound by the function body, or the program's top level, whose `let` binds it.
The walk enters each such binder where that body's walk starts (`body_opaque_binders`), so every
variable minted in the body stands under it, one minted before the binder's `let` included. A
mutable variable declared before a read binder therefore receives a refinement naming that read:
`x := x + 1` contributes `__elem == __read + 1` to the variable created for `x`. A nested function's
opaque binders are its own. A function's result passes through a barrier variable that hides its
body's opaque binders (`opaque_output`), and a type naming one outside the function is out of scope
there, as any other binder's name is. An instantiation renames a definition's opaque binders with
its other binders, its barrier variables' opaque binders included. `check_scope_valid` enters them
at the same places. A transparent let is discharged instead; a `for` target has no such exemption.
The read-binder contract is described under
[A read is named while inference runs](mutability.md#a-read-is-named-while-inference-runs).

`ConstrainCache::for_derivation` distinguishes `LiveSolve` from the two re-derivations, `PostPass`
and `RefinementBlind`, for the codomain-opening policy. `RefinementBlind` is `PostPass` after
refinement erasure: it compares refinements only between two data function domains (see
[Refinement Erasure](optimization.md#refinement-erasure-cclerase_refinementsrs)). Neither
disables the bound-scope check. A transformed tree must still provide the
binders required by the types its rules reconstruct.

Registered sources use `TypedExprNode::Source`, not a free `Var` reference. The source registry
types them, while ordinary variables resolve through lexical scope. Source names therefore need
no exemption in the term-name telescope check.

The later `check_scope_valid` checks coalesced expression types in every build.
It reports `ScopeViolation` for an escaping term reference. Passing the record-time check does
not prove every later rewrite preserves lexical scope, so neither check is redundant.

#### A binder reference is stored in one of two forms

The representation is locally nameless:

- A reference to a surrounding telescope entry is a free, uniquified `Name`. Each variable
  receiving a bound checks that name, as the edge's substitutions leave it, against its own
  telescope.
- A reference bound by a function inside the type is `Name::PiBound(PiRef)`. Its index counts
  enclosing function-codomain crossings to that function. Function domains do not enter their
  own term binder's scope.

Names identify the captured environment. Indices identify binders carried inside the compared
type, so alpha-renaming those binders does not change the stored references. Refinement equality,
compaction, and keys can compare a predicate without recovering a discarded outer name pairing.

The function's binder supplies the address used when opening its codomain and a display
spelling, not the identity of its closed references. `binder_reads` determines whether
materialization keeps the binder. Indices count named and unnamed function crossings alike;
removing spelling metadata must not change what they count.

#### Interior term binders stay named, and compare by position

A lambda inside a refinement predicate remains a term lambda with a named parameter.
`eq_term_modulo_ty_slots` pairs these interior binders while comparing their terms;
`hash_term_modulo_ty_slots` uses the corresponding binder positions. Independently named
interior lambdas can therefore compare equal without changing their stored syntax.

Pi closing treats an interior binder as a shadow. A reference to that binder must not become
an index for a same-spelled enclosing function. The closing walk handles this explicitly,
even though uniquification normally gives the two binders different identities.

Interior alpha-equivalence and exterior Pi indices solve different problems. Two authored
filtered comprehensions can have alpha-equivalent predicate lambdas with different parameter
uids. Name-only comparison would split their refinements and cause an invariant data-domain
mismatch. `test_case_with_filtered_comprehension_arms_passes_consistency_wall` exercises that case.

#### A refinement's element is referenced by index

`__elem^𝑛` (`Name::elem_at`) is a de Bruijn index over refinement binders, counting from 0. `𝑛`
counts the refinement predicates between the reference and the refinement whose element it reads,
and `__elem` is `𝑛 = 0`. Lambda binders and function codomains do not count. Function binders have
their own index space (`Name::PiBound`,
[A binder reference is stored in one of two forms](#a-binder-reference-is-stored-in-one-of-two-forms)).

A type inside a predicate reads the predicate's element as `__elem^1`. The groups
`𝑠 = groupby(xs, 𝑓)` have type `(𝑘 : 𝐾) ⤇ ({𝐼 | __elem ▷ xs ▷ 𝑓 == 𝑘} ⤇ 𝑇)`. The filter in
`[g for g in 𝑠 if 𝑝(g)]` refines the keys by `__elem ▷ 𝑠 ▷ (λ g → 𝑝(g))`, where the group
`__elem ▷ 𝑠` has type `{𝐼 | __elem ▷ xs ▷ 𝑓 == __elem^1} ⤇ 𝑇`.

Refinement equality and normal forms compare predicates structurally. Indices shift on entry and
lower on exit:

- Placing a term under `𝑚` more refinements adds `𝑚` to each element index the term reads free
  (`subst::shift_elems`). A substitution entering a refinement shifts its keys and its terms by one
  (`Subst::under_element`), and opening a function shifts the argument it places inside a
  refinement by the refinements entered (`PiWalk`).
- A free-variable walk leaving a refinement drops that refinement's `__elem` and lowers each other
  index by one (`collect_predicate_fv`, `ccl_utils::free_names`).

Element indices count refinement binders alone, so no lambda binds an element reference. A function
made from a predicate binds a fresh parameter and renames the predicate's element to it, a nested
refinement's `__elem^1` included (`fn_of_bare_predicate` in `src/ccl/planning/predicates.rs`).

Constraint emission opens each predicate's element at a fresh lexical name. The solver records
the element's type under that name. Emission closes the stored predicate back to element indices.
The substitution acts on unresolved type slots as well as the predicate's explicit reads. A
slot's telescope carries the element index at the slot's refinement depth. A slot defined by a
suspension uses the source variable's scheme parameter at the substituted arguments. A recorded
suspension can carry a lexical renaming alongside an element index it inherits from its source.

### Closing and opening stored binders

A stored type spells a reference to a binder inside it as an index and one to a binder around it as
a name ([A binder reference is stored in one of two
forms](#a-binder-reference-is-stored-in-one-of-two-forms)). Construction and compaction close
references; descent into a function, application and reading a stored predicate open them.

#### Where the conversions run

`PiWalk` implements closing and opening across mixed type and predicate-term structure.
`close_pi_binder` closes occurrences of one named binder. `open_pi_binder` replaces references
to the enclosing function with a `Mapping`, leaving references bound inside the codomain intact.
Opening receives the binder's input type. Component references become projections over that type;
whole-input references opened at component names become tuples with typed elements. Tuple and family
opening carry each binder's type through the same API. The conversion memo includes the input type
because the resulting projection types depend on it.

**Construction closes.** `Type::pi`, `pi_kinded`, and `fun_like` close the codomain they
construct. Rebuilds such as `emit_cast` and `emit_compose` also close dependent results. A
codomain carried from another function must first be aligned with its new binder;
`complete_annotation` does this before filling an annotation from an initializer.

Two direct function constructions have different inputs. `emit_lambda` keeps the live in-solve
codomain in named form; some of its refinements can still be hidden behind variables.
`coalesce_compact_go` assembles a function from refinements already closed by compaction.
Closing indiscriminately at the former site could mix indexed and named versions at one position.

**Compaction and keying close their reads.** `compact_go` and `key_go` force bound substitutions
and close each predicate under the enclosing `RefinementScope`. Deduplication happens while
contributions merge, before a final function is assembled, so waiting until materialization is
too late. `coalesce_type_predicates` closes rebuilt predicates again: resolving their interior
type slots can expose named references from the live graph after the enclosing type was closed.
It closes a determined projection's one candidate too, which replaces the projection. The
candidate is read off the projected term's type, written where the enclosing binders are term
variables, so it reads them by name.

**Function results are compared over the demanded domain.** After checking the domains,
the solver checks both results at the same arbitrary input of the demanded type. For
`(x: Int) => {Int where _ == x + 1}` below `{Int where _ == 5} => {Int where _ == 6}`,
the refinement proof can assume that the input is 5. A demand accepting 6 as well would fail.

During `LiveSolve`, a comparison with a live variable or a result that reads its binder by
name uses the names of the two telescopes. A concrete closed pair compares by index when
the caller requests only structural checks. For a refinement proof the two results share
fresh names. A display name could capture an unrelated free reference. A `PostPass` or
`RefinementBlind` derivation uses the stored names to relate different representations of
the same type.

A result variable outside the input binder receives one type covering every input. For
`F <: (A => B)` and the increment function above, the contribution to `B` is the join of
`{Int where _ == x + 1}` over `x: A`. A live edge propagates its shape immediately. When
the contribution has a determined type but the domain is still a variable, the pending
subtype comparison retains the input binder and its domain. An upper bound can arrive
later and read a parameter absent from the original endpoints. The pending check retains
the domains of the parameters in scope for that comparison. It also keeps the
emitting rule's diagnostic, just as a barrier upper bound does. A retry passes
that diagnostic to any checks it defers. For example, if a collection's element
type turns out to be `String` after the walk has left `sum(xs)`, the mismatch
still names `sum`.

`ConstrainCache::settle_bounds` reads the domain from its positive contributions. With
5 alone, the result is `{Int where _ == 5 + 1}`. This type can supply the input to a
second comparison `F <: (B => C)`. If another value reaches `A`, the solver contributes
the result over the wider domain as well. An input still unknown at the fixed point
takes the ordinary join. The edge cache compares substitutions after crossing the
binder, so two different input domains can contribute to the same result. The
specialization pin settles its comparisons by the same rule.

**A walk that reads a type's terms opens every binder above them.** `walk_children_opened` and
planning's `compile_predicates_in_type` open a function's codomain, a dependent tuple's components,
and a family's body at their binders' names before reading the terms inside, and the latter closes
them again (`map_opened_codomain`, `map_opened_family_body`). A predicate compiled closed carries
its indices under the crossings its compiled morphisms add, where they name another binder.

`open_codomain` is the rebuild entry point used by composition adjacency, lambda elimination's
application transformer, and the group-by recognizer. The recognizer needs a free key reference
to match its equality predicate. A missing name on a function whose codomain references it
is debug-asserted rather than treated as a valid anonymous dependency.

Scope entry accompanies opening. `emit_compose`'s recursive chain walk enters preceding dependent
function binders before checking following morphisms. Adjacent steps are coupled by that name, so
a rewrite that splices a nested dependent chain into its enclosing one renames the nested chain's
last step's binder to the chain's own: `simplify`'s compose flattening does
(`flatten_compose_arm`). `normalize_annotation` extends the telescope
for a named function's codomain. Variables minted under either traversal must admit the names the
opened refinements contain.

**Application opens at the argument.** Replacing Pi indices with an argument term uses the same
opening walk as replacing them with a name. `discharge_codomain` supplies this operation to
post-inference application checking. It is not an index-rebasing pass over an arbitrary type.

**Reading a stored predicate as a term opens.** A predicate's subterms carry types, and a reader
that compiles or checks the predicate builds new function types around them: lambda elimination
wraps the predicate in `λ __elem → …`, and the checker rebuilds each subterm's type from its
children. An index those subterm types hold, read in the stored form, lands under the crossings
the new function types add, where it names another function. Planning's predicate compilation
therefore runs on a codomain opened at its binder and closes the result
(`subst::map_opened_codomain`), and the checker visits a type's children opened, with the binders
they were opened at in scope (`subst::walk_children_opened`). A dependent tuple's components are
opened at the names of the components before them. Closing leaves a name reference to a function
inside the closed structure that binds the same name, since that function binds it.

The checker types a predicate at the node whose type slot holds it (`check_slot_predicates`), so
the predicate's free names resolve against the binders enclosing that node, and a refinement
nested inside the predicate is typed under the predicate's own binders.

#### Display opens what it descended through

Type display tracks the enclosing function binders and renders Pi references with those names.
For example, a grouped collection can display as:

```text
(k: Int) ⤇ ({0..3 | __elem ▷ xs ▷ key == k} ⤇ Int)
```

`PiRef` also carries a spelling hint for a reference displayed without its enclosing function,
as in a domain fragment reported by an error. Equality, ordering, and hashing use only the index.
Two equal references can have different hints and therefore print differently when detached.

Display does not rewrite the stored type into named form. Later passes still construct closed
functions through the same APIs; closing is not a one-time post-inference conversion.

#### Freshening and `SpecKey`

In a type shaped as `(k: ?K) ⤇ ((i: {?D | __elem ▷ f == #0}) ⤇ ?V)`, the `#0` in the
inner domain refers to `k`: the inner binder is not in scope in its own domain.
The same outer reference inside the inner codomain would have index 1.

Freshening preserves these indices and function names while copying eligible inference variables.
`transport_refinement` freshens predicate type slots without renaming its term structure.
Captured outer names remain names and continue to reference the definition's environment.
Held predicates retain their origin so coalescing can share equivalent reads of one predicate
([Copies of one held term share after coalesce](#copies-of-one-held-term-share-after-coalesce)).

`SpecKey` closes references under the functions it walks and retains names outside that scope.
Alpha-variant closed binders therefore need not split otherwise equal keys, while distinct captured
binders can. Discharges are forced before predicates enter the key, so different arguments can
remain distinguishable. These are contributions to the full
[specialization key](#keying-a-specialization), not sufficient conditions for clone reuse alone.

Specialization pins the fresh clone to the use's live instantiation, not merely its preliminary
materialized type. Closed function sides can open into the clone's named telescope context as
the relation reaches its variables. Indices themselves are copied unchanged until a binder
crossing opens them at a name or an application opens them at an argument.

### A type leaving a binder's scope

A type written under a binder can name it, and a position outside the binder cannot. Each binder has
its own exit: a `let` discharges its definition, a lambda's codomain drops what names its body's
opaque binders, a contribution to a history is joined or keyed over the binders it crosses, and a
chain reads each position as its input carried there.

#### `let` binders and scope exit

When a result type leaves a transparent `let` binder's scope, the type holds the binder's
definition as `let 𝑥 = 𝑒 in 𝑇` ([A type `let`](#a-type-let)). A definition no
larger than a read of its binder, a literal or a path of projections of a variable named in a
scope, is discharged at each read instead (`Subst::let_exit`). The mutable-definition exceptions
below apply to both. A Pi binder has no defining value to substitute; leaving that binder instead
abstracts the result into a function type.

An opaque entry (`x ^= e`) is not discharged: its name remains in the lifted type.
`scoped_let` records its bound type in `opaque_binders` on entry, so refinement queries can
recover that fact after lexical scope exit. `close_let_type` returns the body type unchanged
for this case in both emission and checking. Mutability elimination makes the entry transparent
and discharges the name it left in the lifted types
([A read is named while inference runs](mutability.md#a-read-is-named-while-inference-runs)).

For a transparent value binding, `InferCtx::close_let_type` runs after restoring the enclosing
telescope. A result whose type and bounds cannot read the binder leaves the scope directly
when its value-read type agrees.
When a result still reads the binder, the let creates a result variable in the enclosing scope
and adds the body's type as a lower bound with the binder's exit `[𝑥 ↦ definition]`. The edge
carries the discharge to refinements stored on the body's variable. If both the fixed result and
its value-read type are independent of the binder, their edges carry the identity substitution.
This avoids preparing a transparent definition that the result never names.

When inference quantifies a result, a transparent definition held by such an edge supplies a
family index only if the contract still reads its binder. The dependency walk checks the retained
premises and the types of the other indices. If one reads the binder, the walk retains its
definition and checks what that definition reads in turn. This keeps predicates that depend on a
local value and leaves out constraints reachable only through unused definitions.

The implementation leaves the body type unchanged for `MutDecl` and `MutWrite` definitions.
They do not denote the immutable value required by this substitution: a mutable history is not
its seed, and a write is not the written value. They are eliminated before consumers of the
lifted type use that representation.

Coalescing closes the result using the resolved body and definition. Nested lets close from inside
outward. Coalescing does not resolve a `let`'s own result variable, nor an effect statement's or a
mutable introduction's type, which is its body's own: each takes its body's coalesced type, and
resolving the variable would compact the whole spine below it, quadratic in the spine's length. An
upper bound on the `let`'s variable is constrained against its one lower bound, the body's type
under the discharge, when it is recorded (`Typing::close_let_type`). A conflict is reported at the
body. If lambda elimination rewrites a definition, the
`let` it rebuilds holds the rewritten definition in the `let`'s type. The post-pass check likewise
reconstructs from the tree it receives, not from a pre-transformation held term.

#### A type `let`

`Type::Let` (`TypeLet`) is `let 𝑥 = 𝑒 in 𝑇`: the values of `𝑇[𝑥 ↦ 𝑒]`, with the definition `𝑒`
stored once rather than at each read of `𝑥`. No program writes one. A transparent `let`'s scope
exit creates it ([`let` binders and scope exit](#let-binders-and-scope-exit)). Inference keeps the
checked definition with its local bindings. The first scope exit that needs to carry the
definition in a type prepares its predicate form once for that binding. A diagnostic writes
a binder the program named by its name and a binder the compiler minted as its definition, a term
the program wrote once (`chl_print`).

**Scope.** `𝑥` is bound in `𝑇`, the terms `𝑇` holds and the types inside those terms included.
`𝑒` stands where the `let` does: it reads the term binders around the `let` by name and the
functions around it by index. A run holds each definition under one name, equal definitions under
one name and two definitions under two (`TypeLetNames` in `solver/compact.rs`).

**Sharing.** Copies of one definition that are equal terms and read the same names and witnesses
share one allocation, as copies of one predicate do ([Copies of one held term share after
coalesce](#copies-of-one-held-term-share-after-coalesce)). A run's compactions
(`TypeLetNames::shared`), annotation removal (`clear_annotations_in` in `api.rs`) and
planning (`TypeLetScope::share_definition`) each use `ccl_utils::SharedTerms`. Without
sharing, a definition held at 𝑛 positions is 𝑛 copies, and a chain of `let`s, each defined by
reading the one before, grows quadratically in its length (`tests/it/let_definition_cost.rs`).

**Placement.** A type `let` stands at the innermost position holding every read of its binder,
and is gone where its body reads none (`TypeLet::innermost`). A definition moved under a function is
closed against that function's binder. A definition that is a literal or a path of projections of
a variable is discharged (`TypeLet::inline_atomic`), at each read raised by the binders between the
`let` and the read, which its indices count (`TypeLet::discharged`). A held definition may
name a call of `Iterable::elements` whose obligation was unresolved when the definition was
recorded. If the collection rule answers it, compaction reads the identity call as its argument.
It discharges an atomic definition into its readers and holds the other definitions
(`CompactLets::hold`).

A dependent collection viewed at its projected witnesses gets a fresh key binder
(`Subst::eliminate_top`). The projection holds the original collection and its codomain still
reads the original binder. The solver records each binder with its own domain.

**Reading a type's parts.** A part taken out of a type is read from `Type::lets_distributed`, which
moves the `let`s at the root into the parts that read them, so the part stands with its
definitions. A test of which former a type is reads `Type::former`. A projection's witness is read
with its candidates under the `let`s of the projected term's type (`CollectionProjection::witness`).

**Substitution.** A substitution acting on `let 𝑥 = 𝑒 in 𝑇` rewrites `𝑒` once and `𝑇` under `𝑥`.
Composition stacks `let` exits rather than rewriting the first substitution's terms through them
(`Subst::then`), so a composite holds each definition once. A join over a binder a definition reads
first discharges the definition into its readers, which then name the joined binder
(`Subst::lets_joined_by`). This applies both to a `let` already in the type and to `let` exits
held by the substitution. A comparison holds the `let` exit on a projection it substitutes:
`σ(𝑥)` under `[𝑥 ↦ 𝑒]` is `let 𝑥 = 𝑒 in σ(𝑥)`, a projection to every rule of the comparison
(`constrain::substituted_projection`). A substitution acting on a realized conditional acts on the
conditional it stages as on its legs (`Subst::apply_staged`).

**Equality.** A type `let` is sharing. `Type`'s `==` and hash read `let 𝑥 = 𝑒 in 𝑇` as `𝑇` with `𝑒`
discharged at each read of `𝑥` (`type_eq_go`, `type_hash_go`), so a type holding a definition and
the type with the definition discharged are one type. A held term's read of `𝑥` compares as `𝑒` in
normal form, raised by the binders between the `let` and the read, and the term's normal form has
`𝑒` discharged where a reduction takes the read apart
([Predicates are compared by normal form](#predicates-are-compared-by-normal-form)). The hash builds
each node's hash from its children's, and a read hashes as its definition (`TermHasher`).
The comparison and hash memoize definitions in their current definition contexts. Types are
compared as they stand: a binder one side defines and the other reads free are two binders, and two
definitions of one binder compare each where its own `let` stands. A debug build checks that types
`==` equates through a definition hash alike. Equal under definitions (`type_eq_under_definitions`)
is the same walk with each side's binders paired, alpha-equivalence, and a free read of a binder
its caller defines read as the definition.

**Projections in a comparison.** A transparent source binder has a unique name. A comparison
can follow a bound back into that binder's scope after emission has left it. For example, the
domain `Keys(c)` of a comprehension whose source is `let c = r::elements(xs)` agrees with
`Keys(r::elements(xs))` in the result annotation. Constraint solving and generalization check
this equality under the source definitions. Compaction reads the same definitions when hashing
and comparing a projection. A bound that leaves the scope of `c` holds its definition in a type
`let`. An explicit type `let` takes precedence over the source definition. An assumption
about a quantified binder applies only inside the premise that supplies it.

**Refinements in a comparison.** `constrain` forces each side's refinements through that side's
morphism with the morphism's `let` exits held (`Subst::force_refinement_holding`): a forced
refinement keeps reading the binder, and the side's `let`s stand beside it (`constrain::Ambient`).
A refinement of one side is among the other's where it is equal under both sides' `let`s
(`ty::refinement_eq_under_lets`), and the solver takes each binder as equal to its definition
(`smt::UnderLets`). A guarded bound stores its guard as `let 𝐿 in {_ | 𝑅}`, and a specialization key
keys a refinement beside the `let`s it reads. `Subst::force_refinement` refuses a refinement reading
a `let` exit.

**Compaction.** A walk holds each definition it reaches through a `let` exit (`CompactLets`), at the
scope of the innermost binder the definition reads. The compacted position that scope opens over
carries it (`CompactType::lets`), and coalescing wraps the position's materialized type in it. Each
scope keeps the copy held in it: copies closed alike can differ in type slots whose variables
resolve to that scope's binders. Two positions are equal where they also bind the same names to
definitions equal up to type slots (`TypeLets`). A projection or family application reading a type
`let`'s definition is one atom with the one holding the definition discharged: the atom hashes and
compares through the definitions it reads (`ClosedAtom::held`).

**Generalized definitions.** In a type `let`'s body, its binder names the type `let`'s definition,
never a generalized `let` of the program spelled the same (`CoalesceCtx::let_shadows`). Once the
program's generalized `let`s are specialized, a generalized definition a type holds becomes the
specializations its reads need: `let f = 𝑒 in 𝑇` reading `f` at an instantiation the program
specialized as `f₁` becomes `let f₁ = 𝑒₁ in 𝑇[f ↦ f₁]` (`specialize_generic_type_lets` in
`solve.rs`). A read matches the specialization whose instantiation resolves to the read's type.

**The post-pass check.** An edge is drawn under the `let`s around the position checked
(`CheckCtx::scope_lets`): the type `let`s of the type being walked, and the tree's transparent
`let`s whose binders a type reads. Both sides start under the exits of the ones they read
(`CheckCtx::scope_exits`), the morphism constrain composes for a type `let` around a side, so a
rule meets each side's own shape. A definition a pass made a statement, as mutability elimination
makes a generator's call a `letrec`, is no term a type holds, so a type reads its binder by name.

**Planning.** The program's root binds each type `let`'s definition a compiled refinement reads
when every typed view of the definition is interchangeable and its dependencies can stand at
the root. A definition with different typed views, and each definition reading it, stays local.
The compiled refinement reads the root binder where one exists (`planning/held.rs`); it has
every other type `let`'s definition it reads discharged
(`TypeLetScope::compiled_form` in `planning/predicates.rs`). A `restrict`'s domains compare equal
under the definitions the root binds (`ccl_utils::make_restrict_stating_under`).

#### A lambda's codomain drops the body's opaque binders

Each call gives a body's opaque binders fresh values. A function's inferred result type drops a
positive refinement when its predicate reads one of those binders. Other refinements survive. For
example, a function that reads and writes a borrowed place and then returns an immutable argument
preserves that argument's refinements. A predicate equating the result to the private read would
give callers a name for a value local to one call.

A refinement at a negative position, such as the domain of a returned function, is kept: dropping
it widens what the codomain accepts, so the codomain would not be a supertype of the body's type. A
refinement at an invariant position, such as an invariant nominal argument or a history's value or
domain, is kept for the same reason: changing a type that must stay equal gives no supertype
(`a_refinement_in_an_invariant_nominal_argument_survives_the_barrier` in
`tests/it/compilation_pipeline/type_annotations.rs`). A kept refinement that names an opaque binder the body introduced can be neither kept nor dropped, and
inference rejects the lambda with `InferError::OpaqueEscape`, which asks for a result annotation
that names no such binder (`return_opaque_annotated_function_from_unannotated_function` in
`tests/it/compilation_pipeline/type_annotations.rs`).

`opaque_output::run` runs before inference and rewrites such a lambda to
`λ 𝑥 → let __output : 𝐻 = body in __output`, where `𝐻` is a `Type::BarrierHole` naming the
opaque binders the body binds. A copy of the body renames the barrier's list with its binding sites.
When the body returns an ordinary inference variable whose telescope contains none of those names,
annotation completion keeps that variable. Every bound on it must close in its telescope. A `let`
whose binder lies outside the variable's scope can return the variable directly when it already
denotes a value. An argument returned unchanged therefore keeps its type before the first call.
Otherwise normalization replaces the hole with a barrier variable. This variable has the
annotation's level and stands in the annotation's telescope with those binders
entered (`InferVar::barrier`, `InferVar::opaque`). Its bounds are closed against that telescope
when recorded, as any variable's are, so its lower bounds name the opaque binders and nothing out
of scope. A substitution acting on a binder in its telescope suspends on it, as on any variable.

Inference records each edge into a barrier variable from a type other than an ordinary inference
variable as a lower bound and each such edge out of it as an upper bound, and closes neither
against the other. An edge between a barrier variable and an ordinary inference variable is
recorded on the ordinary one, which closes it against its own bounds. If the barrier stands at a
higher level, extrusion places its proxy at the ordinary variable's level before recording.
A barrier variable resolves to
the join of its lower bounds with opaque-dependent positive refinements removed
(`CompactType::resolve_barrier_refinements` in `solver/compact.rs`). Its proxy in an extrusion is a
barrier variable over the same opaque binders, and its copy in a freshening is one over the copies
of its opaque binders.

`solver::barrier::solve_barrier_vars` checks each barrier variable against its resolution. It
reports the escape above, or checks each upper bound against the resolution. The deferred check
can use facts in the resolution itself. For example, a result equal to 3 meets the demand for a
positive integer. It assumes nothing about free names at the checking site. A failed check is
blamed on the node that recorded the bound and raises the error that bound's edge raises when it
fails as it is drawn: an annotation's edge raises `InferError::AnnotationMismatch`, and an edge drawn
with a label raises the constraint error under that label. The edge's caller gives each upper bound
recorded during the edge that error after the edge returns (`ConstrainCache::report_recorded`). The
check's value position is the origin of the barrier variable's first lower bound that has one, and
its demand position is the upper bound's origin, so the error carries the secondary labels an
ordinary edge does (`the_resolution_of_a_function_result_barrier` in
`tests/it/compilation_pipeline/secondary_labels.rs`). A check is a
`constrain`, so it adds bounds to the variables it reaches, other barrier variables' lower bounds
included. The phase therefore repeats until a round checks nothing, and each variable records what
it was last checked against (`InferVar::checked`), so an unchanged resolution has only its newly
arrived upper bounds checked. The phase runs once after emission and again after each
specialization pin in `solve::specialize_use`, which gives the clone's copies of the barrier
variables new bounds. Both runs precede every compaction that reads the bounds they add, so
compaction reads a barrier variable's lower bounds and changes nothing
(`return_unrefined_function_from_function` in `tests/it/compilation_pipeline/type_annotations.rs`).

Because an upper bound is not closed against the lower bounds, a demand on the codomain does not
narrow a variable inside the body. A conflict between the two surfaces when the phase checks the
upper bound.

Recording a lower bound runs no occurs check, so a lower bound can reach its own barrier variable
again through structure (`𝐻` with lower bound `Int ⇒ 𝐻`). The resolution is then a recursive type.
Compaction cuts the walk at the second visit and records the join as a recursive variable, which
coalescing reports as `CoalesceError::RecursiveType`; the phase above skips the check of such a
resolution, as it skips any resolution that does not materialize. `spec_key` cuts the same edge
(`a_barrier_reaching_itself_through_its_lower_is_a_recursive_type` in `solver/compact.rs`).

The phase skips a resolution nothing determines too, a lower bound that is a variable with no
bounds of its own, such as a poison a run that starts over binds a left-out definition at. Such a
resolution materializes as a variable minted for it alone, afresh at each check, so checking it
records bounds on that variable and nothing else, and the check's memo, which compares
resolutions, would never match.

`opaque_output::run` leaves a lambda unwrapped in two cases. Its body binds no opaque variable, or
its body is `let 𝑦 : 𝑇 = body in 𝑦` with a concrete user annotation `𝑇`, the lowering of a `=> 𝑇`
output annotation. A-normalization peels the temporaries `body` hoists onto the spine ahead of that
`let`, and `opaque_output::annotated_result` recognizes it behind them; `𝑇` names none of them. A
concrete annotation holds no `_`, inference variable, or barrier variable at
any depth. An annotation holding one leaves part of the codomain to inference, so the lambda is
wrapped around the annotated `let` (`dont_discharge_opaques_out_of_fun_bodies_with_a_hole_codomain`
in `tests/it/compilation_pipeline/type_annotations.rs`). An annotated `let` with any other
continuation annotates only its definiens, so the lambda is wrapped. The search for an opaque binder
stops at a nested lambda, which receives its own `__output`. An unwrapped lambda's codomain keeps
the body's refinements, so a refinement naming a binder bound outside the function stays
(`a_function_s_codomain_drops_its_body_s_opaque_binders`, case `bound_outside`, in
`tests/it/type_check.rs`).

#### A contribution crosses the binders after its target

A feed (`<<`), a define (`<<=`) and a mutable write (`:=`, keyed or not) contribute to a history
whose value type stands where the target is bound. The write stands inside every binder entered
since, so the contribution can name binders the history's type cannot, and no scope exit of the
value path lies between them. The scope crossing carries one exit per crossed binder, innermost
first. The crossed binders are the telescope entries entered after the target's own
(`Telescope::split_at`).

When an unkeyed feed crosses binders, the channel's domain stands on both sides of the
constraint and the contributed value is checked under the exits. A define or a write through
`InferCtx::require_contribution` records the contribution on a variable minted in the target's
scope. Its lower edge carries the exits.

Emission records each binder's exit as it enters the binder (`ScopeExit`), and `close_let_type`
reads the same entry when it lifts a `let` body's type past its binding:

| Binder | `ScopeExit` | Exit of a crossing |
| --- | --- | --- |
| A transparent `let` whose definition typed | `Discharge` | `[𝑥 ↦ definition]` |
| An opaque `let`, a `:=` binder or definiens, a definition that failed, was recovered from or is poisoned | `Keep` | None: the name stays |
| A loop's binder, where the feed is keyed by the loop's position | `Join` | `Mapping::Join` with the binder's term at the key |
| Any other lambda's, loop's or pattern's binder, a `letrec` member, a chain's intermediate | `Join` | `Mapping::Join` |

A kept binder inside a joined binder of the crossing holds one value per value of the joined one,
so it is joined over as well.

A place received through a parameter contributes to its incoming contract. Named parameters
in one source signature share a group. The contribution crosses the
target and earlier parameters in that group, except names explicitly mentioned in the history
annotation. Thus `def emit(v: Int, out: Feed(_))` does not infer a write contract depending on the
particular value of `v`. An explicit dependency in a written element type remains in scope.
Nested source functions start their own parameter groups. A place is identified by its declaration
or borrowed parameter; source `=` bindings read values and create no writable aliases.
The same declaration identity determines storage scope and feed-place count. Every feed uses
`require_feed`; an unknown incoming contract falls back to the ordinary contribution join there.

A feed also records its **row** on the `Feed` node: the fed value's type with every binder of the
crossing exited except the loops' (`InferCtx::feed_row`). A loop's variable and position stay in
scope, and still join the kept binders inside them, so a read binder `mut_read` mints in a loop body
is joined over. The row is what mutability elimination types a feed's tap at
([Loop-body bindings](mutability.md#loop-body-bindings)). The channel's value type does not serve: it
is the join over every place that feeds the channel, and a channel fed from one place reads its
loops through its key, which a writer body does not hold.

A feed into a joined binder, a `def`'s parameter or a pattern's binder, records the binder's channel
value type as its row. The channel arrives through the binder, so the binders in scope at it take
one value per call rather than one value where the channel is declared. A row stated among them
reads a call's argument, and after the call is inlined that argument is the caller's expression: a
read of a mutable variable the caller's loop writes, say. The channel value type is the contract
the contribution is checked against, and the call's argument edge carries it to the caller's
channel, so it reads no argument the parameter does not.

A history's type is the join of every value written to it (`docs/chl-spec.md`, "Joining the types
of several values"). The contribution is joined over the values of each joined binder. A loop's or
lambda's binder takes one per iteration or call; a pattern's binder takes one per evaluation of its
`match`. A join mapping has no term. Where the solver forces the edge, compaction composes it into
the accumulated substitution, and a refinement naming a joined binder is decided by its position.
The position is the refinement's place in the bound whose edge introduced the join
(`CompactState::join_entries`): the join is over that bound's values, so a data domain enclosing
the bound's holder does not count, and polarity is relative to the polarity the bound is walked
at. A set's element type joined over the comprehension's key stands in the set's data domain, and
its refinements are dropped as at any positive position.

- On a sum's candidate, the candidate widens to `SubtypesOf` what remains and the candidates' kinds
  join. A row `box([v for v in xs if v > r])` fed from a loop over `r` contributes
  `Σ (σ : SubtypesOf(0..3)). σ ⤇ Int`.
- In a data function's domain, or a function's whose kind is not known to be compute
  (`FunKind::has_data_domain`), there is no join: each value has its own keys. Compaction records
  a `JoinViolation` and coalescing reports `NoJoinOverBinder`.
- Elsewhere at positive polarity, it is dropped: the join keeps what every value establishes.
- Elsewhere at negative polarity, as in a compute function's domain, dropping it narrows the type:
  the join of `{𝐷 | 𝑝(𝑟)} ⇒ 𝑉` over `𝑟` accepts only what every value of `𝑟` accepts. Compaction
  does not compute that refinement, so it records a `JoinViolation` and coalescing reports
  `NoJoinOverBinder` naming the parameter.

`Subst::apply_type` drops the refinement wherever it is not a data domain, since it has no
polarity. Its readers of a joined edge, the occurrence sweep and the position lookups, read a
type's shape; compaction alone materializes one.

A discharge whose definition names a joined binder composes into a join (`Subst::then`), so `k = r`
inside a loop over `r` is joined over as `r` is, with `r`'s term at the key where `r` has one, and
an error names `r` (`InferCtx::name_varying_binders`). The decision is syntactic: a domain naming a
joined binder has no join even where its keys are the same for every value. Check mode trusts the
types recorded at a feed or a write, so only emission records the edge.

A `def`'s parameter is joined over however many calls reach the `def`. Inference types the body
once, before any call site supplies an argument, so `def f(y): out << [v for v in xs if v > y]` is
refused with `NoJoinOverBinder` when `f` is called once as well.

A `def` whose body writes to a place declared outside it is generalized like any other `def`, so a
variable its contribution carries must not be quantified. A `let` of a `Defer` binds
monomorphically, and `emit_let` mints the channel's element variable at the binding's level rather
than the right-hand side's. The edge from `def f(y): out << y` into `out` then lowers `y`'s variable
to that level, `f` is monomorphic in `y`, and the channel receives what each call passes rather
than the generic variable.

#### A history's value may depend on its position

A history's type holds a data function, `Type::History { function, .. }` with `function` the
`(𝑘 : 𝐷) ⤇ 𝑉` its reads see. The binder names the position, and `𝑉` may read it: a feed of
`[v for v in xs if v > r]` inside a loop over `r` holds, at each position, the row filtered by that
position's `r`. Coalescing keeps the binder only where the value reads it, as it does a function's.

`InferCtx::require_feed` keys a feed's contribution when the target is fed from one place
(one `<<` naming it, no `<<=`, and no call it is passed to), outside a transaction, and every binder
the feed crosses is a `let` or a loop variable. A loop that writes a mutable variable declared
outside it is keyed the same way: its feed is a tap of the recurrence's decision, whose history is
read at each position ([mut_elim](mutability.md#mut_elim-eliminating-overwrite-mutability), step
4). The key is the position of the loop around the feed, or the tuple of positions of the loops
around it, outermost first. A loop variable `𝑥` over the source `𝑠` exits as
`Mapping::Join` with the term `𝑘.𝑖 ▷ 𝑠` at the key, `𝑘` itself for a single loop. A dependent
source's binder, which the chain scopes over the loop's body as the position, exits with `𝑘.𝑖`.
The term reads the source's values: a filter's `cast` states which positions exist, which the key's
type carries, so the term reads through it.

A refinement naming a keyed binder is decided by position, as for any joined binder, except that a
collection's domain reads the term instead of having no join. The value at `𝑘` is then a collection
whose keys depend on `𝑘`, which is what lets a loop feed rows filtered by its variable. A witness
projection `σᵢ(𝑡)` is a collection's domain wherever it stands, so it reads the term too, whether or
not the function around it is known to be a collection when the exit reaches it. So does a sum's
elimination through a term, which becomes such a projection (`Subst::then`). A loop over boxed rows
feeds each row at its own keys this way.

Channelize builds the same key (`flatten_nested_contribution`). Where an inner loop's keys depend on
an outer loop's value, through its source or its filter, the key is the dependent tuple of the
positions ([4.8](#48-dependent-tuples)), and each projection out of it binds the key, as the
key terms inference builds do.

A chain `𝑠 ≫ 𝑓` with `𝑓 : (𝑥 : 𝑋) ⇒ 𝐶` is the loop that binds `𝑥`, and its type reads `𝑥` at each
position, `(𝑘 : 𝐷) ⇒ 𝐶[𝑥 ↦ 𝑘 ▷ 𝑠]`, by the rule in
[A chain names each position](#a-chain-names-each-position).

A contribution that is not keyed is joined over as before: a `def` parameter, a target fed from
several places, and a pattern binder. A row that reads a mutable variable its own loop writes would
read the history holding that variable, and is refused. Where a feed would be keyed but for
another place feeding its target, the `NoJoinOverBinder` naming one of its loop variables points at
that place (`RelatedRole::OtherFeed`). **[Planned]** Several
places feeding one target are keyed by the place, whose payload is that place's positions, and a
pattern binder exits as the scrutinee's payload. Both need a term that reads a variant's payload.

#### A chain names each position

A chain `𝑒₀ ≫ 𝑒₁ ≫ … ≫ 𝑒ₙ` names each position it passes through by the binder of the morphism
there: `𝑒ᵢ`'s binder `𝑥ᵢ` is its input, and `𝑥₀` is the chain's. `𝑥ᵢ` binds within `𝑒ᵢ`'s own type
and nowhere else, so no morphism after `𝑒ᵢ` names it
([Every stored type is well-scoped](ir.md#every-stored-type-is-well-scoped)). `compose_chain` types
every morphism in the chain's own scope and opens each codomain at its own binder for the adjacency
with the next. A morphism whose type depends on what an earlier one hands it is generic in that
part, and the adjacency instantiates it from the codomain before it
([Generalized types](type-parameters.md#generalized-types)).

A type that names a position does not depend on how the position is computed. Planning rewrites a
morphism's implementation by equivalences normal form does not identify, a group-by into
`converse` and `map` or a join into its plan, and the types stay valid. No type names another
morphism's binder, so a pass that removes, merges or splices morphisms restates none: flattening a
nested chain splices its elements in place.

A chain's own type is a function of its input alone. Each position its codomain reads is written
as the input carried there: `(𝑥₀ : 𝐷) ⇒ 𝐶[𝑥ᵢ ↦ 𝑥₀ ▷ 𝑒₀ ≫ … ≫ 𝑒ᵢ₋₁]`, where leading morphisms that map
each position to itself (`id`, an iteration source, `filter_values`) drop out of the read. The
held morphisms keep their types, whose binders can share a name with a binder of the type that
holds them, so a substitution through the type checks for capture only at the binders whose
scope it acts inside (`Subst::under_binder`). A read through several morphisms holds their
composite, whose type binds its input under a fresh name rather than the first morphism's binder:
its codomain names later positions, which the discharge replaces by reads at `𝑥₀`, and under `𝑥₀`'s
own binder those reads would be captured (`ccl_utils::read_at_position`).
Emission discharges a codomain not resolved yet by suspension
([A substitution reaching a variable suspends on it](#a-substitution-reaching-a-variable-suspends-on-it)).
After inference every pass that builds or rebuilds a chain types it by the same rule
(`ccl_utils::chain_type_of`).

Lambda elimination states an operation's dependent result over the operation's own input,
`(𝑞 : (Int, Int)) ⇒ {Int | __elem == 𝑞.0 + 𝑞.1}`, rather than over the eliminated parameter its
operands were written with (`operation_type`). An application whose result reads the parameter
states `apply`'s type the same way, over the pair of argument and function:
`(𝑞 : (𝐴, (𝑘 : 𝐴) ⤇ 𝐶(𝑘))) ⇒ 𝐶(𝑞.0)`.


### Predicate compilation after lambda elimination

Type-borne predicates remain in bare pointful form while the enclosing term undergoes lambda
elimination. Planning's group-by and join recognizers consume that form before it is lost to
generic predicate compilation. A compiler pass must not compile those predicates early merely
because they are expression trees.

Planning compiles predicates at iteration sites and then calls `compile_refinement_predicates`
across the remaining tree. The whole-tree pass also reaches consumer contracts outside those
sites, which must compare structurally with their producers after planning.
`fn_of_bare_predicate` uses the lambda-elimination/simplification path for the predicate function.
Compilation uses `PredMemo<Type>`: both original predicate allocation and base context matter.

Nested refinements inside predicate type slots are compiled recursively. The pass asserts in all
builds that a freshly minted pairing binder does not survive in a compiled predicate's term.
A binder occurring only in a type slot has a different role and is excluded from that term check.

Single-key grouping lookups and nested filtered-source groupings exercise this ordering.
The pipeline sequence is specified under [Planning](optimization.md#planning-cclplanning);
recognizer ordering and the whole-tree contract pass must remain consistent with it.

## 4.6 Data vs compute functions

`FunKind` distinguishes a data function, which represents a collection, from a compute function,
which can be called. It also permits an unresolved funkind variable that constraints can pin.
Concrete `Data` and `Compute` kinds are not interchangeable through subtyping.

Lowering supplies kinds from constructs. Lists, comprehensions, groupings, and collection union
are data functions. A lambda or `def` is a compute function, including a generator definition
whose result is a collection. A function-valued parameter can carry a funkind variable until its
argument or a use determines the kind. Inference must preserve those declarations rather than
infer kind solely from the domain's shape or a later consumer's intent.

Uses decide kinds as well, so no value an operation consumes is left undecided between data and
compute. A call the program writes applies a compute function, and its demand is `Compute`. A
proven lookup `c[k]!` applies a collection, and each operand of `++` is one, so their demands carry
a funkind variable pinned to data (`FunKind::fresh_data_at`). Lowering labels a call's root
`lower.call` and a proven lookup's `lower.lookup`, every copy keeps the label, and inference reads
it at the application (`Typing::kind_by_use`). A parameter a call applies is therefore a compute
function, and one that is looked up in or joined with `++` is a collection.

An annotation carries a funkind variable in one form: the **funkind hole** of a data-function type
whose domain is a bare `_` (`_ |=> 𝑉`, `FunKind::data_hole`), which admits a plain collection and
a sum. Normalization replaces each occurrence with a fresh funkind variable pinned to data, as it
replaces a `Hole` with a fresh type variable. Every other annotation states its kind. An
instance's associated type closes its funkind holes to a plain collection, since it is one type at
every use.

Rebuilds use `Type::fun_like` to retain the exemplar's kind while changing its domain or codomain.
`wrap_with_iterate` requires an iteration site already to be data; it does not turn a compute
function into a collection. A lost kind is a typing/rebuild error, not an instruction to stamp
`Data` later.

A data kind can also carry witness binders for a dependent sum. The data/compute decision and
the binder slot have different transfer rules. A cast adopts its target's kind decision while
preserving the value's own binders, as implemented by `canonical_cast_ty`. Copying another type's
slot could bind a witness that the new type's domain never names; see
[Binder resolution at materialization](#binder-resolution-at-materialization).

### A refinement predicate is a data function

The function form of a collection predicate yields one boolean per domain element.
`fn_of_bare_predicate` constructs a data function; when its domain is a bound witness, the function
carries the corresponding sum binders. A predicate whose result type reads the element, as a refined
operator's result does, makes the function dependent: its Pi names the fresh parameter and closes
the codomain over it (`Type::fun_over`). Its bare stored form remains
`__elem ▷ predicate_function`. `Restrict` evaluates the function over the collection's extent.

`FunKind::Compute` has no witness-binder slot. Stamping that kind on a predicate whose domain names
a bound witness would leave its function type relying on an external witness context. The data
representation carries the binders needed to check the predicate at its own boundary.

### Generalizing a collection is filter pushdown

`should_generalize` excludes data functions even when their expression node is a lambda and their
type has variables above the binding level. It reads the kind through its variable
(`FunKind::resolved`): a comprehension's lambda carries a funkind variable lowering has already
pinned to a data function. A grouping is such a case: its lowering uses lambdas,
but the result represents shared collection data. The full eligibility rule is specified under
[Let-polymorphism](#31-let-polymorphism-is-freshening-instantiation).

Specializing a grouping at each key lookup could copy its source with that key's dependent filter.
This would change the placement of computation and sharing, rather than merely freshen a callable
interface. It can help selective uses or repeat work across overlapping uses; inference has no
cost model to choose between them. The current rule preserves the data binding. Inlining makes
the related term-level distinction described under
[Collection sharing](optimization.md#collection-sharing).

### Data domains are invariant

A compute function's domain is contravariant: a function accepting more inputs can satisfy a
consumer requiring fewer. A data function's domain describes the collection's actual elements.
Implicitly narrowing or widening it would change what the compiled program enumerates.

For example, the `Iterate` conversion constructs an iteration source from the predicate's static
domain. Treating `[0,10] ⤇ 𝑉` as `[0,5] ⤇ 𝑉` would enumerate six indices of an eleven-element
collection. Record width subtyping does not have this effect: a record consumer reads only the
fields named by its contract. Collection transformations also reproduce their input domain in
their output, so the domain cannot be treated solely as a contravariant input parameter.

Ranges are ordered by inclusion at every other position: `0..𝑚 <: 0..𝑛` for `𝑚 ≤ 𝑛`, the case
that lets a key proven inside a narrower range index a collection over it. The function edge
relates two concrete data domains in both directions, and inclusion both ways is equality, so the
order leaves data domains invariant.

The same requirement applies at joins. Subtyping and joining are one order, so a contravariant
data domain would also change what a join computes. Under contravariance the join of the arms of
`[1,2] if c else [1,2,3]` is `[0,1] ⤇ Int`, and `sum` of it returns `3` even when the else-arm
ran, with nothing in the type recording the dropped row. Under invariance the two collections are
incomparable, so they have no join and the conditional is rejected. Programs that combine them
need the explicit boxing described under [The domain join needs `box`](#the-domain-join-needs-box),
whose Σ over both domains loses no row.

The rule holds when a data domain becomes writable in the surface language, as
[`Array(𝑛, 𝑇)`](../../../docs/chl-spec.md#63-direction-collection-types-decided), a collection of
`𝑛` values with `𝑛` known at compile time, would make it. The two things a contravariant domain
would provide have explicit forms. A function accepting every length is the scheme
`∀𝑛. Array(𝑛, 𝑇) ⇒ …`, which the solver freshens per use; a subsumption edge relates one pair of
extents at one site. A prefix is a term that takes the rows it wants, so the truncation is visible
at the use site rather than hidden in a declaration.

The function constraint arm first relates kinds. If either resolved kind is data, it uses the
invariant-domain path:

1. Draw the reversed domain edge and the forward one, whatever the two domains are: invariance is
   two inequalities, and a variable on either side receives both bounds.
2. Preserve `NotProven` as an undecided comparison. Where both domains are inference variables,
   report a failure as `DomainJoinConflict` over the two domains that disagreed: neither side is
   a stated demand, so the two reached one variable as contributions. Wrap any other domain
   failure in `DataDomainMismatch`, retaining its cause.

Two collections over different domains reaching one variable therefore meet as an equation. Where
both bases are concrete, the edge that closes them reports it; where a base is a variable, the
comparison waits until the bases resolve
([A variable base takes a guarded bound](#a-variable-base-takes-a-guarded-bound)). A `DisjointJoin`'s
operands are partial maps over one
domain, not collections standing for it: each operand's domain is a lower bound of the join's
(`emit_disjoint_join`).

Both directions matter for refinements. One direction rejects dropping a collection's declared
filter; the other rejects treating an unfiltered collection as though that filter had already
restricted its data. SMT can establish supported predicate equivalences, but a failed or undecided
query does not authorize an implicit filter. `a_data_domain_relates_only_to_itself` tests refined
and unrefined directions, reflexivity, and the compute-function contrast.

At a keyed contribution, the predicate reads the contributed value at that key. Constraint
comparison uses the same `Subst::in_data_domain` conversion as compaction to supply that value.
When predicates read through type `let`s, the comparison also reads settled structural collection
calls in their definitions through `RefinementScope::read_collection_calls`. Only the built-in
collection rule identifies `Iterable::elements` with its receiver. A nominal implementation keeps
its own application.

Post-inference checks use the same constraint relation. Invariance is not confined to emission,
and the known variable-accumulation cases do not establish general constraint-order independence.

#### A variable base takes a guarded bound

A refined side whose base is an inference variable, meeting a refinement it lacks, constrains only
part of that variable. `{𝑏 | 𝑞} <: {𝑇 | 𝑝}` says that the values of `𝑏` satisfying `𝑞` satisfy
`𝑝`. It says nothing of the values of `𝑏` outside `𝑞`. `map(kvs)` produces such a side: its keys
are the variable for the pairs' key type, refined by membership in the pairs, so an annotation
`Map({String where _ != ""}, Int)` relates `{𝑘 | _ in kvs} <: {String | _ != ""}`.

No bound on the whole of `𝑏` states this edge. `𝑏 <: {𝑇 | 𝑝}` also narrows the values outside
`𝑞`. Two collections reaching one variable, as the arms of a conditional do at a consumer's
domain, would then each take the other's filter, agree, and join with nothing reported for
collections whose rows differ. `𝑏 <: 𝑇` alone states nothing about `𝑝`, and accepts a map with
the key `""` above. The exact whole-variable form, `𝑏 <: {𝑇 | ¬𝑞 ∨ 𝑝}`, is a predicate that no
refinement comparison reads.

So the edge relates the bases, `𝑏 <: 𝑇`, and is kept as written: a **guarded bound**
`{𝑏 | 𝑞} <: {𝑇 | 𝑝}` in `𝑏`'s `guarded_upper` list, next to its bounds. It is a [`Bound`] with
the guard `𝑞` beside it, which reads in the holder's frame, under the holder-side morphism. Each
lower bound `𝐿` of `𝑏`, already recorded or arriving later, is checked as `{𝐿 | 𝑞} <: {𝑇 | 𝑝}`,
the two views of `𝑏` bridged as an ordinary bound's are (`close_guarded`). A concrete `𝐿` meets
the deficit rule for a concrete base: structural matching, then the caller's SMT policy. A
variable `𝐿` takes the same guarded bound. A guarded bound already recorded on a variable is not
recorded again, which ends the walk on a cyclic bound graph.

Instantiation copies a variable's guarded bounds with its bounds, so each instance's lower bounds
are checked under its own copy. Extrusion gives a proxy flowing into the variable its guarded
bounds, as it gives it the upper bounds. Compaction does not read them: they restrict which values
reach the variable, and say nothing of the type it stands for.

A coalescing pin adds its chosen type to a variable without checking it against the variable's
guarded bounds (`pin_both_ways`). The pinned position is one that no value reaches, and a guarded
bound restricts only the values that reach its holder. The pin still meets the variable's ordinary
bounds, including the base edge each guarded bound drew.

Within two data domains the edge is one direction of an equation, and the variable base takes no
guarded bound there. Whether two such domains are one is decided where they materialize, once
their bases have resolved, by the comparison every join of collections reaches
(`data_domains_disagree`). Between two refined variable bases the edge relates nothing at all.
Each base is settled by its own collection, and a base can hold filters in its own bounds: the
domain of `[y for y in [x for x in xs if x > 1] if t]` is a variable bounded by the inner
comprehension's filtered domain, refined by `t`. Tying it to the base of a sibling arm
`[x for x in xs if t]`, whose layers match, would give the sibling the inner filter, and the two
arms would agree. Arms whose filters differ report `DomainJoinConflict`, naming each
domain as the program wrote it: a domain variable both arms reach unions their filters, and keeps
the two sets it met (`met_refinements`) for the report. Arms with the same filter join, whether
written inline, bound by `let` or passed as parameters: A-normalization names a variable's
collection read once in scope (`share_collection_reads`), so the two filters hold one temp.

## 4.7 Dependent sums

A dependent sum `Σ (𝑤 : 𝐾). 𝐵[𝑤]` pairs a type witness `𝑤` in kind `𝐾` with a value of
`𝐵[𝑤]`. Cambra represents collection sums as data functions with witness binders:
`Σ (𝐷 : 𝐾). 𝐷 ⤇ 𝑉` is a collection whose domain is some member of `𝐾`. The element type
`𝑉` is shared across the candidate domains.

The representation is `Type::Fun` with a nonempty `FunKind::Data` witness slot. Each
[`Witness`] stores an ID and a [`TypeKind`]; `Type::WitnessRef` stores only the ID.
A plain data function has no witnesses. Subtyping does not implicitly convert between these
forms. Multiple conditional generators can contribute multiple binders, with a product domain
containing one witness reference per generator.

The intended collection shape puts witness references in the domain. The representation does not
enforce witness independence of the codomain: [`Type::sum_binding`] debug-asserts that the
whole body mentions the witness, not that only its domain does. It requires a data-function body
and avoids adding an ID already bound by that function. General witness-dependent kinds are not
implemented; see [Implementation limits](#implementation-limits).

[collections.md](collections.md) defines the collection types and their runtime operations.

### Type kinds

A type kind classifies types, rather than function provenance or witness identity.

| Kind | Members | Collection use |
| --- | --- | --- |
| `Enumerated` | A finite list of candidate types | `box` and joins of boxed collections |
| `UIntRanges` | Unrefined `UIntRange` types | `List` domains |
| `SubtypesOf(𝑇)` | Types below `𝑇` | `Map` and `Set` key domains |
| `Type` | All types | `Collection` domains |

Containment is defined in [Type kind containment](#type-kind-containment). Compaction combines
kinds using the lattice described in [Kind merges](#kind-merges). These are separate operations:
containment may record constraints, whereas compact merging combines existing contributions.

#### Membership is decided at materialization

`admits` in `infer/solver/constrain.rs` is the one membership judgment. A candidate that is an
inference variable, refinements peeled, records the kind on that variable in
`InferBounds::type_kinds`. An enumeration that already names the exact variable in the comparison
scope admits it by equality. The record draws no bound: an edge whose presence
depended on an arbitrarily selected member would have to be met with every other bound the
variable receives. A singleton enumeration does give an equality. A variable naming the whole
candidate receives an ordinary comparison in each direction, and keeps the membership record
for exact equality at materialization. This also applies when the singleton's member is the
variable: the same equality and membership are recorded with the roles exchanged.

Recorded kinds have no polarity. Compaction joins them into the variable's compact type as a
conjunction, and extrusion carries them at both polarities. A negative occurrence can carry a
kind: `r: List(Int) = box(…)` records `UIntRanges` on the domain variable at the annotation, and
`test_kinding_constraint_survives_instantiation` covers it through scheme instantiation.

Coalescing decides each recorded kind where the position is kept in a tree. `coalesce_compact_go`
collects the kinds of a position that materializes to a type (`collecting_memberships`), and
`coalesce_node` and `resolve_binder_slot` decide them once the type's predicates are coalesced,
through `admits_resolved` under the walk's binders (`BinderScope`). A refinement is therefore
judged whole: equality compares its coalesced predicate, and subtyping reads its scope. A
resolution kept for no tree, such as a display or a specialization key, decides none. A position
that materializes as a variable has no membership to decide, and the kind stays on the variable.

A kind whose bound is still open records its membership before any check reads it. The membership
`𝑑 ∈ SubtypesOf(𝐵)` is the edge `𝑑 <: 𝐵`, and where `𝐵` is an annotation hole (`g: Map(_, _) =
box(…)`) that edge is the only bound determining it. At the end of the write pass
([Coalescing in two passes](#coalescing-in-two-passes)), `settle_open_memberships` in
`infer/solve.rs` materializes each variable carrying a kind whose bound does not resolve to a closed
type. It records `𝑑 <: 𝐵` for each membership the materialization collects whose bound is still
open. A recording can open another, so the sweep repeats until one records nothing. A check at
materialization reads the kind's bound resolved, and records nothing on the graph.

An edge that reads the candidate's variable through a substitution records the kind on the
suspension standing for it there
([A substitution reaching a variable suspends on it](#a-substitution-reaching-a-variable-suspends-on-it)).
No tree position holds a suspension, so no materialization collects it, and the coalesce pass
decides each such kind after the walk (`decide_suspended_memberships`), under the witness context
of the edge that recorded it. The suspension is resolved as the one candidate of a sum, so a
candidate naming a binder its edge joins widens to every subtype of the rest
([A contribution crosses the binders after its target](#a-contribution-crosses-the-binders-after-its-target)),
and the sum's kind must be contained in the recorded one. A conditional with a filtered arm
reaching a `List` parameter is refused there, and so is a filtered collection written to a
`Mut(List(…))` inside a loop, whose candidate widens to every subtype of its range.

Instantiating a scheme copies these decisions with the variables. A copied suspension carries its
memberships to the copy, and a variable's copy also copies each of its suspensions that holds one,
since only the original's suspension list reaches it. A loop over a definition's parameter reads its
`Elements` through an elimination, so the kind a collection annotation states inside the body sits
on such a suspension, and each use decides it at its own types.

On a materialized type the check abstains only on an inference variable left in it or in the kind's
bound. On the concrete fragment it is a decision: `formal/CclFormal/TypeKind.lean` proves its image
`admitsCheck` decides `Admits` (`admitsCheck_iff_admits`), and `differential_admits_vs_lean_model`
compares the two. A failure is a `CoalesceError::KindMismatch`, reported against the kind's sum.

A candidate whose head is resolved is decided when the edge is drawn: equality for
`Enumerated`, the head for `UIntRanges`, and an ordinary subtype edge to `𝑏` for
`SubtypesOf(𝑏)`.

### The witness context

A witness reference denotes the binder with that ID in the surrounding type context. The
kind is stored on the binder, not copied onto references. Copying the kind onto each reference
would permit different occurrences to retain different stages of candidate resolution.

Subtyping compares witness references after applying the caller's correspondence. Equal
candidate lists do not identify witnesses: two independent collections can select different
domains from the same list. Two sums establish a positional correspondence through
[The Σ rule](#the-σ-rule); an argument comparison uses `witness_instantiation` to align
witness references at corresponding positions in the demanded domain and the argument.

A witness against a type that is not a witness, refined or not, is ordered by its range. A
refined witness is compared by the refinement arms, which reach the witness beneath it. This holds
for a reference and for a projection `σᵢ(𝑐)` alike. `σ <: 𝑇` holds when the range is contained in
`SubtypesOf(𝑇)`, which is membership once per candidate. `𝑇 <: σ` holds when `𝑇` lies below
every candidate, so a range that names no candidates has nothing below it. The rule is
directional. Invariance belongs to the data-domain position: the function arm compares two
concrete data domains in both directions
([Data domains are invariant](#data-domains-are-invariant)), and the two directions together
equate the type with every candidate.

An edge's substitution acts before the arms compare: a reference it discharges is the domain the
discharge put there, and a projection under it is the projection of the substituted term. Two
projections through different binders that each discharge to one term are then one projection.

A reference must remain under a binder that classifies it. A sum binds its witnesses within its
own type and nowhere else, so a node's type names only witnesses its own sums bind
([Every stored type is well-scoped](ir.md#every-stored-type-is-well-scoped)). Reference equality
alone does not check this: a free ID compares equal to itself. `check_scope_valid` checks witness
references in node types after coalescing and returns `ScopeViolation` in every build. Bound
recording's `enforce_bound_scope` checks term names in every build and witnesses only under
`debug_assertions`. The debug-only `debug_assert_no_free_witness` also checks boundaries after
inference, lambda elimination and planning, including type slots inside refinement predicates.
`CCL_SHOW_BINDERS=1` includes witness IDs in rendered types; otherwise references render as `σ`.

Substitution must preserve the receiving position's witness names. For example,
`at_own_witnesses` in `src/ccl/subst.rs` aligns the domain of a recomputed composition
with that composition's binders. Taking the replacement's domain unchanged would leave
references naming its binders under the original function's slot.

This context differs from the term [`Telescope`] in [The invariant](#the-invariant).
The telescope records which term binders a stored bound may reference. A witness is bound in
a type rather than a term-binding node, so its kind must be supplied by the enclosing sum.

### Only a term builds a sum

Subtyping does not introduce a sum around a plain collection. A term such as `box`
introduces the witness; a join can then combine already boxed values. The join need not
occur at the introduction site.

`box` is a polymorphic builtin with scheme:

```text
box : ∀d v. ((k: d) ⤇ v) ⇒ Σ (σ : [d]). (k: σ) ⤇ v
```

Its argument must be a plain data function. The candidate `𝑑` is invariant, so boxing
retains the argument's domain rather than widening it. Both functions name the element
binder: a dependent collection's element type can reference that binder, and the result
must bind it over the witness domain. Boxing a scalar, compute function or already boxed
collection fails the application's type constraints.

A one-candidate sum remains distinct from its plain collection type in every phase. At runtime
`box` is the identity: a collection carries its own domain, so a sum's value carries its witness
in its keys ([Compiling a conditional collection](collections.md#compiling-a-conditional-collection)).
It is not a [`Cast`](ir.md#cast--explicit-refinement-acquisition), whose type is derived from its
value's.

### An elimination reads a sum through a term

`unbox(𝑐)` is typed `(𝑐 : 𝐴) ⇒ 𝐴‹elim(𝑐)›`, `𝐴` a fresh variable stamped data. `elim(𝑐)` is a
substitution component (`subst::Elim`): `𝐴`'s collection type with each binder `σᵢ` of its sum
read as `σᵢ(𝑐)`, and the function plain. A plain collection is the sum over no binders, so the
elimination leaves it unchanged. Which binders a sum has is its funkind's to say, so the type
names none of them, and nothing is minted before the binders exist.

`Elim::Top(𝑐)` waits for a function and acts on the outermost one it meets:

- a settled sum: its binders are discharged to `σᵢ(𝑐)`, which opens the slot;
- a function whose funkind is a variable `κ`: the elimination becomes `Elim::Kind(κ, 𝑐)` for the
  function's parts, which discharges `κ`'s binders once its arity says which they are, and the
  function is plain;
- a variable: it suspends. The suspension has a plain collection kind of its own, because what an
  elimination leaves is plain whatever the variable turns out to be;
- anything else is not a collection and is unchanged.

The component is separate from the witness half, so storing a bound does not force it, and it
acts on type structure only: a held term's type slots are what the term says. A substitution
eliminates the outermost function at most once, since its result is already plain. A nested
collection read has its own elimination when the graph walk reaches it. The solver eliminates
on entry to an edge (`eliminate_at`), and a variable arm relates an eliminated end's funkind as
plain. Subtyping and compaction project the witnesses of an aligned function through
`Subst::project_witnesses_through`. Compaction adds the kind's binder correspondence before that
operation, so each witness reaching it has the corresponding binder's spelling.

`Elim::Kind(κ, 𝑐)` also acts on a binder of a sum a kind edge relates to `κ`, at the same
position, since such a binder's occurrences reach a part of the function before the
correspondence renames them (`FunKindVar::binder_position`). A witness rename's target reaches the
elimination as well: the component acts after the witness half.

A bound recorded on a variable read through `𝑐` is about `𝑣‹elim(𝑐)›`, so its content can name
`σᵢ(𝑐)`. The variable is a part of a function of kind `κ` and names that function's binders, never
the witness one value carries. Rendering the bound in the holder's frame therefore reads `σᵢ(𝑐)`
back as `κ`'s binder `σᵢ` (`Elim::ReadBack`, emitted by `Bound::render_subst` once `κ`'s arity is
known). Subtyping uses the same rendering when it records the kinds of the two types. The
record-time scope check reads the projection back the same way. An elimination and its read-back
through one term compose to whichever acts later. The first read-back for a given kind and
term answers every projection a repeated entry for that pair could answer.

The first elimination of a kind consumes its name class's witness references. A later elimination
of that class contributes nothing unless an intervening operation can introduce another reference.
Composition retains the first elimination across other kind eliminations and respellings. A
read-back, a witness map, or an outermost-sum elimination can introduce references, so composition
retains eliminations on both sides of those operations.

The post-inference check types an `unbox` by its argument's settled sum instead
([collections.md, "Typing"](collections.md#typing)).

### Subtyping for sums

The function rule relates sums to sums. It has no implicit introduction or elimination
between a sum and a plain data function. A mixed boxed/unboxed conditional therefore fails
instead of silently boxing the plain arm or discarding the boxed arm's witness.

A consumer can accept either form through a funkind variable. This instantiates the
consumer's kind; it does not read a sum as a concrete plain function. See
[Consuming a sum: pinning the consumer's kind](#consuming-a-sum-pinning-the-consumers-kind).

#### The Σ rule

Two sums of the same arity are related positionally. Their kinds must satisfy containment,
their domains must satisfy the data-domain constraints, and their codomains must satisfy
one covariant constraint.

```text
    ρ = [w₀⁰ ↦ w₁⁰, …, w₀ⁿ⁻¹ ↦ w₁ⁿ⁻¹]
    Γ ⊢ K₀ⁱ <: K₁ⁱ                         (each i < n)
    Γ, w₁⁰ … w₁ⁿ⁻¹ ⊢ D₀‹ρ› <: D₁
    Γ, w₁⁰ … w₁ⁿ⁻¹ ⊢ V₀‹ρ› <: V₁
    ───────────────────────────────────────────────────────
    Σ (w₀⁰ : K₀⁰, …, w₀ⁿ⁻¹ : K₀ⁿ⁻¹). D₀ ⤇ V₀
        <: Σ (w₁⁰ : K₁⁰, …, w₁ⁿ⁻¹ : K₁ⁿ⁻¹). D₁ ⤇ V₁
```

The domain premise uses the invariant data-domain relation, not compute-function
contravariance; [Data domains are invariant](#data-domains-are-invariant) specifies its
concrete and variable cases. For a single witness domain, the correspondence discharges
that premise. For a product of witness domains, the domain edge also checks their positions.

The Fun/Fun arm of `constrain_go` performs these operations:

1. Relate function kinds using `constrain_fun_kind`.
2. Check `constrain_type_kinds` for each position where both sides state concrete
   sum binders. This precedes the new witness correspondence, so the kinds are compared
   under the incoming substitutions.
3. Between two funkind variables, extend the subtype's substitution with `Elim::Onto(κ₁)`, which
   respells a binder of any sum in `κ₁`'s kind component as `κ₁`'s binder at that position
   (`FunKindVar::binder_position`). Otherwise read both sides' binder IDs. If both lists are
   nonempty, assert equal lengths and extend the subtype's substitution with one positional
   rename per pair.
4. Check the domain and codomain using that substitution. The codomain also receives
   the ordinary Pi-binder alignment for named functions.

Binder IDs are available for a funkind variable once its arity is known, even though it states
no candidate kind yet. Using only `sum_binders` for the correspondence would omit the
consumer's IDs and compare unrelated domain spellings. The rule asserts that each kind
supplies one ID per known position.

A rename per pair needs both arities, and an edge between two funkind variables is often drawn
before either is known. Drawn without a correspondence, two consumers of one sum meet with a
binder each. Drawn with renames for positions minted early, it names binders for positions a
kind may never get, and the renames composed around cycles leave one substitution per path, so
one bound is recorded once per path. `Elim::Onto` reads the position where a reference stands,
so it is one entry whether or not the arities are known. Two respellings onto kinds of one
component compose to the later (`Subst::then`), so a chain of such edges carries one.

Composition preserves the order of witness maps, respellings and kind eliminations. A later map
reads the names that the earlier respellings and eliminations leave (`Elim::Map`). Two respellings
onto the same kind compose to the later one across a map that preserves each witness position in
that kind.
The map remains in the substitution because it also acts on the type slots of held terms.
A sum's own binder moves by the same ordered application as its references.

The correspondence applies to the codomain as well as the domain. Although generated
collection sums normally share a witness-independent codomain, the representation does not
enforce that restriction. Omitting the codomain rename would therefore make the rule depend
on an unchecked invariant.

Compaction and specialization keys read a funkind variable's range through `kind_range::fold`.
The fold follows the source owning the position where present. Otherwise it joins lower
contributions, falling back to a meet of upper contributions. A variable upper demand states no
range; following it would include sibling collections reaching the same consumer. Compaction
uses the candidate lattice's join and meet, while a specialization key accumulates the evidence
from both operations without merging it. The occurrence polarity applies to the candidate
types, not to the choice of join or meet.

Compaction computes the witness correspondence once per kind in a fixed graph read. Each
position composes that correspondence with its own substitution.

A kind edge carries the substitution of the type edge it was recorded at, rendered as the
bound recorded beside it renders (`FunKindVar::record_under`). It keeps the entries that act on its
far side, as a type edge keeps those acting on its content: the entries for a funkind variable's
telescope, and those acting on the types a sum's binders range over. A compute function or a
plain collection keeps no binder entry. A candidate read across the edge is read under the edge's
substitution, composed before the walk's own, as that bound's content is. A
contribution leaving a scope relates its kind to the channel's under its exits, so a boxed row
whose candidate names a loop variable is read with that variable joined over, as its domain
would be.

The post-inference check uses the same rule. Settled kinds can be compared without recording
new bounds, and omitting the kind premise would accept incompatible collection annotations
when the domain correspondence alone succeeds.

##### What checks each premise

Tests cover the full sum rule; the differential compact-type oracle does not. The Lean
`CompactTy` in `formal/CclFormal/Merge.lean` has no witness-binder slot, and
`tests/differential_oracle.rs` excludes functions with binders and witness atoms from
its wire representation.

The kind operations have separate coverage:
`differential_admits_vs_lean_model` compares `admits_resolved`, and
`differential_type_kind_merge_vs_lean_model` compares `CompactTypeKind::merge_kinds`.
`formal/CclFormal/TypeKindIsALattice.lean` proves laws for the model's kind order.
These do not establish the Rust sum rule's binder correspondence or domain/codomain premises.

##### Type kind containment

`𝐾₀ <: 𝐾₁` means that every type classified by `𝐾₀` is classified by `𝐾₁`.
`constrain_type_kinds` implements this matrix:

| sub \ sup | `Enumerated(sups)` | `UIntRanges` | `SubtypesOf(𝑏)` | `Type` |
| --- | --- | --- | --- | --- |
| `Enumerated(subs)` | Every candidate equals a member of `sups` | Check each candidate | Draw `𝑑 <: 𝑏` per candidate | Accept |
| `UIntRanges` | Reject | Accept | Reject | Accept |
| `SubtypesOf(𝑎)` | Reject | Reject | Draw `𝑎 <: 𝑏` | Accept |
| `Type` | Reject | Reject | Reject | Accept |

Enumerated membership uses type equality. In particular, a refined domain is a different
candidate from its unrefined base. `UIntRanges` tests the whole candidate and refuses
a refinement over a range, because that domain may have holes.

`SubtypesOf` membership of a resolved candidate is a subtype edge, so an unresolved
`Map(_, 𝑉)` key parameter receives its domains as lower bounds. An unresolved candidate is
decided where it materializes
([Membership is decided at materialization](#membership-is-decided-at-materialization)).

### The domain join needs `box`

Plain data functions over distinct domains have no common collection type. A contravariant
meet that reduced `0..2 ⤇ Int` and `0..3 ⤇ Int` to the shorter domain would
discard a row. Inference reports `CoalesceError::DomainJoinConflict` instead.

Boxing each arm permits a join of sums. For domains `𝐷ₓ` and `𝐷ᵧ`, the result can
retain both in `Σ (σ : [𝐷ₓ, 𝐷ᵧ]). σ ⤇ 𝑉`. This is an upper bound of the boxed
arms, not an implicit upper bound of the plain collections.

| Expression | Result for distinct domains and compatible elements |
| --- | --- |
| `xs if c else ys` | Domain conflict |
| `box(xs) if c else box(ys)` | Sum retaining both candidate domains |
| `list(xs) if c else list(ys)` | `List(𝑉)`, with rows reindexed and exact range hidden |

The list conversion does not preserve which original domain supplied the rows. Its lookup
is checked; see [Lookup: membership discharge](collections.md#lookup-membership-discharge).

The solver and compaction share one test for conflicting data domains. The solver
asks it of two collections among a variable's lower bounds (`distinct_data_domains`), and the
merge asks it of two function slots and of two arguments at an invariant nominal parameter. Two
domains are one when their represented shapes agree recursively, including variant tags and
payloads, nominal arguments, function domains and codomains, histories, and families.
`(0..1, 0..1)` and `(0..1, 0..2)` are two domains. `CompactType::equiv_in` supplies
this walk; a position naming an unresolved variable or
witness cannot yet establish disagreement. Function binder spellings do not distinguish domains.

#### Where the candidates come from

`emit_case` constrains each arm into a shared result variable. Compaction joins the
contributions that reach that variable; it does not require the source `Case` to enumerate
domains. For example:

```python
def f(a, b, c):
    b if a else c
f(True, box([1, 2]), box([1, 2, 3]))
```

The definition has unknown arm types. Its collection specialization obtains both candidate
domains from the boxed arguments; a scalar specialization such as `f(True, 1, 2)` has
no sum. UDF-call arms likewise reach the result through transitive lower-bound propagation,
not a separate syntactic candidate search.

Enumerated joins union candidates, nested joins flatten, and duplicate candidates collapse.
They still require a representable shared codomain. Unboxed arms do not acquire a witness
through this process.

Each candidate retains its own refinements. Joining a boxed filtered collection with an
unfiltered one must not apply the filter to both domains. `CompactTypeKind::Enumerated`
keeps that association; `denoted_domains` does not extract alternatives from a position
carrying refinements or witness atoms.

#### The codomain join

The codomain is joined covariantly once for the whole sum. This loses the association
between an individual domain and its element type. Record codomains retain common fields;
refinement joins retain common predicates. Incompatible scalar codomains cannot become an
untagged union and fail at coalesce. For example, boxing both arms of a conditional does not
make `box([1, 2]) if flag else box(["a", "b"])` a collection with a valid common
element type.

A consumer requiring a more specific element type must satisfy the resulting type
constraints. To preserve different element types per branch, the program must construct
a tagged variant and match it explicitly. Cambra does not narrow these types from an
opaque boolean condition.

### Consuming a sum: pinning the consumer's kind

Applications use ordinary function constraints. A collection consumer that accepts both a
plain collection and a sum carries a [`FunKind::Var`]. The incoming collection determines
its [`KindPin`] and witness arity; this is kind instantiation, not subtyping from a sum
to a concrete plain function.

Lowering uses [`FunKind::fresh_data`] where the construct requires data, so a compute
function is incompatible there. Relations between funkind variables propagate requirements;
[`FunKindVar::resolved`] detects conflicting pins across the related component, its pin class
([Kind edges form pin classes](#kind-edges-form-pin-classes)).

#### Kind edges form pin classes

A kind edge equates the pins of its two ends. The kind lattice is flat, so either direction and
any substitution fixes both ends to one point. `KindClasses` holds the joined pin at the root of
each class. A separate union-find shares witness positions among related kinds and their copies.
A copy's pin is independent of its original, so the definition's later pins do not reach that use.
A binder's range remains directional and is read from the bounds that supply it.

#### A consumer's binders are a scope, not a name

Each consumer funkind variable allocates its own binder IDs when its arity becomes known.
An edge from a sum renames that sum's references into the consumer's scope. All bounds
recorded through the edge retain the correspondence.

[`FunKind::sum_binders`] reports only a concrete written sum's binders and kinds.
[`FunKindVar::binder_ids`] supplies a variable's IDs; compaction derives their kinds.
Confusing these queries either omits a required rename or makes a premature decision from
an incomplete candidate set.

#### Binder resolution at materialization

The compact function slot supplies the binders under which its domain and codomain
materialize. It does not discover binder names by reading the final domain. Correspondences
from related funkind variables must therefore be applied before resolving those parts.
[Materialization](#materialization) specifies the choice among merged IDs and the treatment
of unbound references.

A concrete type compared with a witness must satisfy every enumerated candidate in both
subtyping directions. An unresolved candidate receives these as ordinary bounds. A kind
that does not enumerate candidates cannot supply this comparison and yields a mismatch.
An inference variable compared with a witness instead records the reference as a bound;
it is not treated as a concrete demand that selects one candidate.

Refinement predicates also contain type slots. After resolving a predicate,
`type_element_reads_from_base` types its element reads from the refined base, following
projection paths through products. Updating only the element binder's occurrence would
leave projection slots with stale witness names.

A proven lookup `xs[i]!` on a sum emits the same application constraint as any other proven
lookup: `type(xs) <: (type(i) ⇒ ?r)`, with a funkind variable on the demand. The codomain receives
one covariant constraint. The index type and witness reference constrain the domain; any
unresolved domain comparison must remain valid when the bounds materialize. See
[Apply is one-way](#apply-is-one-way) and [Data domains are invariant](#data-domains-are-invariant).

A concatenation `a ++ b` tags the keys of its operands in the result domain. Each key
leaves the scope of the operand's witnesses. Emission and checking therefore project
those witnesses through the corresponding operand before forming the tagged domain.
The comparison of element types still takes place under the original witnesses.

#### One rule for the solve and the check

The live solve and the post-inference check use the same witness relation. After applying
the correspondence, two witness references match by ID. Comparing their kinds instead
would equate independent domain selections; checking kind containment instead would not
establish domain identity either.

The caller supplies the correspondence: the Fun/Fun rule pairs binders positionally,
whereas `constrain_argument` uses `witness_instantiation` to match a demanded shape
against the argument. A settled check records no new inference information.

#### A binder is minted where a scope needs one

Sum construction, scheme freshening and consumer-kind scopes allocate witness IDs.
Deriving a type by mapping its components preserves or explicitly renames its existing
binders. Freshening separates independent uses of a scheme, even when they have equal
candidate lists. Neither equal kinds nor unrelated allocation order establishes identity.

### How a sum flows through the solver

Emission instantiates `box` with fresh variables and witness IDs. Its result can initially
be `Σ (σ : [?d]). σ ⤇ ?v`. Consumer funkind variables acquire binder IDs through their
relations to sums.

Compaction stores both sums and plain functions in the `fun` slot. [`CompactFun::binders`]
holds the compact witnesses, and the domain and codomain remain complete types. Witness
references become atoms. Keeping the complete domain allows a consumer's domain variable
to meet a witness occurrence rather than losing that position during compaction.

[`CompactFun::merge`] combines the domain at opposite polarity and the codomain at
the enclosing polarity. `merge_binders` pairs positions and merges their kinds. Each pair uses
the lesser existing ID and retains the contributing IDs as aliases. The function-kind conflict
reports unequal arities. Unmatched positions remain available until that failure.

| Contributions | Result |
| --- | --- |
| Two sums at a join | Join witness kinds and codomains, preserving data-domain constraints |
| Two sums at a meet | Meet witness kinds and codomains, preserving data-domain constraints |
| Sum and concrete plain data function | Kind conflict |
| Sum and kind-polymorphic consumer | Resolve the consumer's kind and compare corresponding sum positions |

Variables and kinding requirements do not themselves contribute a concrete type shape.
A witness reference denotes one selected domain, not an enumerable set of domains.
Treating either as a candidate set would introduce alternatives that no value supplied.

#### Kind merges

`CompactTypeKind::merge` supports mixed kinds as well as equal constructors. Its
polarity is the enclosing function's: the set of permitted witnesses widens with the
collection type. `Type` absorbs joins and is the identity for meets.

| Pair | Join | Meet |
| --- | --- | --- |
| Two enumerations | Union | Intersection |
| Enumeration and `UIntRanges` | `UIntRanges` if every candidate denotes a range; otherwise `Type` | Keep range candidates |
| Two `SubtypesOf` kinds | Merge parameters positively | Merge parameters negatively |
| Enumeration and `SubtypesOf(𝑇)` | `SubtypesOf` the join of `𝑇` and the candidates | Keep candidates known below `𝑇` |
| `UIntRanges` and `SubtypesOf(𝑇)` | `Type` | The singleton `𝑇` if it denotes a range; otherwise empty |

Meet membership uses the compact representation's `is_below` relation. It is incomplete
with respect to subtyping, so an uncertain candidate is omitted rather than admitted.
An unresolved bound parameter with no shape contributes an empty kind at a meet. A
conflicting parameter remains reportable as a materialization error when retained; the
membership rows do not interpret multiple shapes as a valid type.

#### Materialization

`coalesce_compact_go` settles each binder's kind under the binders before it, then materializes
the domain and codomain under all of them. `coalesce_type_kind` resolves and deduplicates candidate
types and sorts them by their rendered type. Containment quantifies over those candidates.

Witness atoms resolve against the enclosing scope:

- If the IDs name one position directly or through an alias, use its canonical ID.
- If the IDs name two distinct positions, report `CoalesceError::WitnessScope`.
- If none is bound there yet, retain the least ID. The expression-tree scope check decides
  whether an enclosing type binds it.

The last case is required by bottom-up coalescing: a node's type can be materialized before
the enclosing binder is known. A per-type rejection would reject references that are valid
in the complete tree. An ultimately free witness in a node type fails the post-inference
scope check in every build.

Data-domain disagreement is retained separately from function-kind disagreement.
Materialization reports `DomainJoinConflict` for incompatible domains and `KindConflict`
for incompatible function kinds. A single surviving sum preserves its binder IDs.

Nested joins of boxed conditionals flatten their enumerated candidates. A candidate is a
domain, not itself a sum; `Witness::formed` asserts this. This does not permit nested
introduction through `box(box(xs))`, since the outer call requires a plain collection.

#### Which `Case` a site realizes, and what a leg instantiates

Planning realizes a conditional through its arms even when its witness has one candidate, and
the realized conditional's type keeps the witness bound.
[Compiling a conditional collection](collections.md#compiling-a-conditional-collection)
owns the compilation rules and runtime restrictions.

A site is a collection-valued `Case`, realized where it stands. Its witnesses are the ones its
own type names, and the conditional each names is the `Case` itself (`conditional_below`).
Consumers read the conditional through `unbox`, over its projected domain, so no consumer is a
site.

Each realized leg replaces the conditional with its arm. Predicate copies of the conditional in
the leg's types are replaced too. This can free references whose binders were in the removed
copies, so the leg instantiates both the site's witness and every newly free witness with
the chosen domain. Other sums in the leg keep their own binders.

A leg is the sum's body at its candidate, a plain collection, so realization also erases each arm's
`box` whose sum has one candidate and instantiates every single-candidate sum in the arm's types
(`discharge_determined_witnesses`). It does not descend into refinement predicates for this;
realization replaces conditional predicate copies separately.

#### A realized conditional is typed as its sum

A realized conditional is a [`TypedExprNode::Realized`] node holding its gated legs, typed as
the sum `Σ (σ : 𝐾). σ ⤇ 𝑉` the `Case` had, so enclosing compositions, products and projections
keep that type. The check after planning holds each leg to the sum's body at one candidate:
the leg's domain is a candidate `𝑑 ∈ 𝐾` further refined by its gate, and its type is a subtype
of `𝑑 ⤇ 𝑉` over that domain (`check_realized`). A sum over several witnesses has a leg per
combination of their candidates, and every candidate has at least one leg.

For a sum over `UIntRanges` or `SubtypesOf(𝐾)`, a leg instantiates the sum's body at its own
domain. The domain before the branch condition must belong to the type kind. The condition is
constant in the element, so it selects the whole domain or the empty collection.

A `Realized` with no leg, or typed as a sum that neither lists its candidates nor has one witness
of a described kind, is a compiler bug (`check_realized_domain_membership`). First-match branch
conditions make the legs disjoint.

The node also keeps the `Case` it replaces as the term it stages. A consumer's type holds that
`Case`, and normal form reads the node as it, so the type rebuilt over the realized tree equals
the recorded one
([The check after planning reads planning's rewrites back](#the-check-after-planning-reads-plannings-rewrites-back)).

### Funkind variables are copied by level

A funkind variable a run mints stands at the level of what owns it, given when it is minted
(`FunKindVar::fresh`, `FunKindVar::level`): a variable's own funkind variable stands at the
variable's level and is lowered with it, a demand's at the level it is made at, and the one an
annotation's normalization mints stands at the level the annotation is normalized at. Lowering
mints data funkind variables outside every run, a consumer's and an annotation's hole
(`FunKind::fresh_data`, `FunKind::data_hole`). Normalization replaces each with a fresh one of the
run's per occurrence (`InferCtx::normalize_fun_kind_in`), for an annotation and for a cast's
target alike, so no run records on lowering's. `copy_var` copies a funkind variable above
the freshening's cutoff and leaves one at or below it in place, as freshening treats a type
variable.
`lower_levels` lowers a function type's funkind variable to the binding's level, including when
its domain and codomain contain no variable above that level. Extrusion gives a funkind variable
above the destination level a proxy there instead (`proxy_of`), and a type variable's proxy
stands over its original's kind's proxy. The proxy is related to the original as the extrusion's
polarity relates a type variable's proxy, and in both directions at an invariant position. The
proxy binds the original's binders (`FunKindVar::proxy`), as a type variable's proxy keeps its
original's telescope: binder names belong to the function, and a proxy changes only the level it
is read at. The function type's parts name them, and so do the telescopes of the variables in
those parts, so nothing an extrusion carries is renamed, and content reaching the original back
from the proxy is already in the original's names. A binder reference is a name rather than a
stored variable, so the shared names hold the level invariant. A proxied type variable is placed
under the proxies of the kinds its original is placed under. A copy of the proxy binds the binders
of the copy of the original (`Copied::copy_fixed` for `FunKind`). A fixed-field dependency is
minted before its owner but installs its records only after the owner has registered. Type-variable
records are installed by a worklist at the outermost copy. A kind's witness names are installed
before the types that read them.

An edge between funkind variables within one level is recorded on both ends. A kind names nothing
deeper than itself, so an edge between kinds at two levels is recorded on the deeper one alone, as
a type variable's bound to a shallower variable is, and the shallower kind relates to the deeper
one's proxy at its own level instead (`FunKindVar::record_under`, `proxy_of`). A proxy's link to its
original is such an edge. The proxy starts with what the original knows on the link's side: its
lowers for a positive proxy and concrete uppers for a negative one. The receiver records each
incoming route and how many bounds it has read. A new bound or a move to a shallower level delivers
the remaining bounds to its proxy in its own binder frame. Other kinds read those ranges through
the substitutions on their edges to the proxy. Lowering delivers after the walk settles the
levels, since a source can move with its receiver. Copying delivers once the copy installs its
type-variable bounds and renames its binders. A kind's range can mention a copied type variable,
and extrusion reads that variable's bounds when it makes the range available to the receiver.

Kinds an edge relates are one kind, so what they resolve to and which binder each position is are
facts of a class, held by the solver (`KindClasses`), and not walked for. A pin class, over kind
edges, joins its members' points (`FunKindVar::resolved_in`). A name class, over kind edges and
copies, holds each minted binder's position and the members (`FunKindVar::binder_position`,
`same_component`, `component_binder_ids`).
Each witness identity has one position throughout a name class. Insertions and class merges
assert that repeated names agree at that position.
A copy shares which binder each position is with its original, and not what the kind resolves to, so
a copy joins its original's name class and not its pin class (`FunKindVar::copied_from`).

A funkind variable also stands in a telescope, given when it is minted: a type variable's own
funkind variable in the variable's telescope, and a demand's or an annotation's in the walk's scope
where the function is built. The candidates recorded on it read only that telescope's binders, as a
type variable's bounds read its telescope. A copy stands where a type variable's copy of the same
original would (`FreshenCache::copied_telescope`), so an instantiation renames the definition's
binders in funkind telescopes as in type variables'.

A copy carries the data stamp and both bound lists, with fresh binder IDs.
The edges shallower kinds drew to the original, held on it, are recorded from each such kind, its
copy or itself where it stays, to the copy, and `FunKindVar::record_under` places each where the
two stand (`copy_var`). So a closure's scheme instantiated inside a definition relates its copies
to the funkind variables the definition owns, the bound `_ |=> 𝑉` on an associated type among
them, and a specialization of the definition copies both sides with the correspondence between
them. A copied bound's substitution names the copies too: `freshen_subst_payloads` freshens each
kind the substitution's eliminations name before mapping it, so an `Onto(κ)` reads the copy's
binders through `κ`'s copy whether or not the walk had reached `κ` yet.

Each instantiation, and each specialization's clone, is checked in debug builds against what it
copied (`PolyScheme::instantiate*`, `specialize_use`, `assert_copied_apart`): no variable or
funkind variable that stood before it, above the cutoff, is reached from the instance or the
clone's type slots, through their structure or the copies' bounds and funkind edges. Such a one
would be shared between the scheme and every use, and would carry whatever one use records into the
others.
The audit enters held predicate, family-argument and projection terms, and follows copied
variables' bounds and funkind edges, with the funkind variables their substitutions' eliminations
name. Those substitutions name no binder the freshening renamed. A function's own funkind is checked
even when its domain and codomain contain no inference variables. Reaching an enclosing variable or
funkind at or below the cutoff stops that path: its graph is shared by design.

A copied function places only variables minted by that freshening under its witness scope.
Captured variables retain their existing placement. Adding a new scope to a captured variable
would change which substitutions act on it after earlier reads had already discarded them.
Registration preserves the first occurrence of each scope. A concrete scope keeps its binder
group so a suspension can leave that scope when it discharges one of the binders.


Every copy of a variable or a funkind variable (freshening, and an extrusion's proxy) destructures
`InferVar::fields` or `FunKindVar::fields`, which name each field, and states for each what the copy
makes of it. A field added to either fails to compile at each copy until the copy says whether it
carries it. The proxy an extrusion makes carries the original's named-domain mark, and its funkind
variable is related to the original's as the link bound relates the two variables, as a bound the
solver records between two variables relates theirs.

Freshening preserves an obligation's operand separately from the watches propagated below it.
`TraitObligation::copy_watch` copies each watch and its frame, and registers the copy as an operand
only if the original variable was that operand. Redelivery reads the copied operand's bounds in
its own frame.

### Implementation limits

- Enumerated membership has no disjunctive constraint representation. Unresolved candidate
  equality is limited to matching expressions; property-kind requirements and subtype
  bounds can still be recorded. This does not impose a groundness precondition on joins.
- Arbitrary witness-dependent kinds are not implemented. In particular, the solver does
  not provide a general rule for a later kind depending on an enclosing witness; the
  kind premise precedes the new positional correspondence.
- The represented sum is a data function, not a heterogeneous scalar package such as
  `Σ (𝑇 : [Int, String]). 𝑇`. Supporting such packages would require introduction
  and consumer typing rules as well as an appropriate representation.
- Inference success does not imply runtime compilation support. Current examples and
  named rejections are in `tests/it/compilation_pipeline/sums.rs` and
  [Compiling a conditional collection](collections.md#compiling-a-conditional-collection).
  Jagged collections, comprehensions over witness-domained collections, and `for` loops over
  sums are supported. Collection-valued variant payloads
  and rows fixed by mutable storage before reaching a jagged position remain unsupported.
  `jagged_rows_merged_by_a_keyed_write_do_not_compile` pins a keyed write of a boxed row with
  a different domain, which fails group-by recognition's type check, reported as
  `Bad group expr`.

Inferred candidate domains cross level boundaries through `extrude_invariant`, which
preserves both directions of bounds. A one-sided proxy can discard the upper bounds that
determine a collection domain. This is an implemented requirement, not a restriction to
literal or unfiltered arms.

The domain of a conditional collection carries alternative candidates. A reference
to its parameter sees these alternatives through the lambda's domain. Reading the
variable in isolation would instead try to join the candidates as ordinary values.
See [Binder-slot resolution](#binder-slot-resolution),
`a_udf_call_arm_joins_through_the_bound_graph` and
`a_lambda_parameter_and_its_uses_share_the_domain`.

---

## 4.8 Dependent tuples

A dependent tuple `(𝑎 : 𝐴) × 𝐷(𝑎)` is the type of pairs whose second component ranges over a
type chosen by the first component's value. It is the domain a nested collection has when read
as one collection: uncurrying the family `(𝑎 : 𝐴) ⇒ (𝐷(𝑎) ⤇ 𝑉)` gives
`((𝑎 : 𝐴) × 𝐷(𝑎)) ⤇ 𝑉`, and the two are isomorphic only with the dependent tuple on the
uncurried side. Where `𝐷` does not depend on `𝑎` it is the product `(𝐴, 𝐷)`, and the
isomorphism is the `curry` and `uncurry` pair the IR already has. The Pi type of
[4.5](#45-dependent-refinements-via-pi-types) is the curried half; the dependent tuple is the
uncurried half.

A dependent tuple differs from a sum of [4.7](#47-dependent-sums): a sum's witness is a type
fixed per collection, while a dependent tuple's first component is a value and each value has its
own fiber.

### Where a dependent tuple is born

`lambda_elim`'s nested-lambda rule packs two binders into one, so `λ 𝑎 : 𝐴 → λ 𝑏 : 𝐷(𝑎) → body`
becomes `curry(λ 𝑝 : (𝑎 : 𝐴) × 𝐷(𝑎) → body)` when the inner binder's type still reads `𝑎` after
the rule lifts the inner binder's filters onto the pair. What still reads it is a membership
refinement: a group-by under a loop whose key reads the loop's binder has keys
`{𝐾 | 𝑘 ∈ 𝑀(𝑎)}`. A pair whose second component reads nothing of the first is the `Tuple` it
always was.

A program writes a dependent tuple as a product naming its components,
`{(𝑎: 𝐴), (𝑏: 𝐷(𝑎))}` (`docs/chl-spec.md`, "Named components"), and a function of several
parameters takes one. A lambda's domain names its parameters whether or not a later one's type
reads an earlier one yet, as `uncurry`'s scheme below does, so a written dependent domain meeting
it has names to align to. A hole in component `𝑘` is a variable standing under the components
before it. Lowering keeps the product dependent when any component after the first contains
a hole (`lower::stmts::product`). Normalization supplies names for the unnamed components
of `{_, _}` just as it does for a partially named product.
Inference also introduces one
through `uncurry(𝑛)`, which
flattens a comprehension over several generators ([ir.md, "Several
generators"](ir.md#several-generators)). Its scheme keys the flattened collection by
`(𝑘₁ : 𝛼₁) × … × 𝛼ₙ`, each `𝛼ᵢ` a variable standing under `𝑘₁ … 𝑘ᵢ₋₁`, so a generator whose source
reads an outer element, as in `[x for xs in xss for x in xs]`, keys the result by a tuple whose
component reads the outer key. The scheme builds the `DepTuple` whether or not a component reads
an earlier one; compaction collapses it to the plain tuple where none does. The value `𝜈` stands
under every key binder too, and the result reads it through the flattened tuple's projections,
`(𝑝 : (𝑘₁ : 𝛼₁) × …) ⤇ 𝜈[𝑘ᵢ ↦ 𝑝.𝑖]`, which emission puts in at each use
(`schemes::uncurried_value_at_its_tuple`). `channelize` keys a feed under nested loops by a
dependent tuple when an inner loop's keys depend on an outer loop's value
([A history's value may depend on its position](#a-historys-value-may-depend-on-its-position)).

### Representation

`Type::DepTuple(Vec<(Option<Name>, Type)>)` is a telescope: each component is a binder in the
shape of a `Fun`'s, whose scope is the components after it. The name slot is an opening address
and a display spelling, as `Fun::binder`'s names are; it is not part of the type's identity.

A reference to an earlier component is a `Name::PiBound`, and its index counts crossings into a
binder's scope, of which a function's codomain and the components after a tuple component are
the two kinds. This widens
[A binder reference is stored in one of two forms](#a-binder-reference-is-stored-in-one-of-two-forms),
where an index counts function codomains alone. A reference from component `𝑘` to component `𝑗`
is index `𝑘 − 1 − 𝑗`, and a reference to a function around the tuple adds `𝑘`. The index of a
reference in a curried family is the same as in its uncurried domain: in
`(𝑖 : 𝐴) ⇒ ((𝑗 : 𝐵(𝑖)) ⇒ (𝐶(𝑖, 𝑗) ⤇ 𝑉))`, `𝐶` reaches `𝑗` at 0 and `𝑖` at 1, and in
`(𝑖 : 𝐴) × (𝑗 : 𝐵(𝑖)) × 𝐶(𝑖, 𝑗)` component 2 does too.
Uncurrying copies the domains along the chain unchanged.

A telescope displays as `(𝑖 : 𝐴) × (𝑗 : 𝐵(𝑖)) × 𝐶(𝑖, 𝑗)`, one tuple of three components. A
component that is itself a dependent tuple displays in parentheses,
`(𝑝 : (𝑎 : 𝐴) × 𝐵(𝑎)) × 𝐶(𝑝.0, 𝑝.1)`, and is a different type.

`Type::dep_tuple` closes the components' references to earlier components' names and returns the
`Type::Tuple` of the components when none references an earlier one, so a tuple has one spelling.
A plain tuple's components cross no binder, so the collapse lowers component `𝑘`'s references to
binders around the tuple by `𝑘` (`subst::tuple_of_components`): uncurrying
`(𝑥 : Int) ⇒ ((𝑖 : Int) ⇒ {Int | 𝑥})` copies `{Int | #1}` into component 1, and the plain tuple holds
`{Int | #0}`.
Nested tuples are not flattened: `(𝐴, (𝐵, 𝐶))` and `(𝐴, 𝐵, 𝐶)` are different types, because a
key's `.1` is a pair in one and a `𝐵` in the other.

The closing and opening walk (`subst::PiWalk`) walks component `𝑘` at `𝑘` crossings below the
tuple. Code that only recurses through a tuple treats `DepTuple` as it treats `Tuple`.

### Projection

`𝑝.𝑘` has component `𝑘`'s type opened at `𝑝.0‥𝑝.𝑘−1`, outermost first (`Type::component_type`).
Opening the outermost binder changes no distance to a binder inside it, and the binders around the
tuple are already open wherever the tuple is held, so no index shifts. In
`λ 𝑝 : (𝑎 : Int) × {Int | __elem ∈ keys(𝑎)} → …`, the term `𝑝.1` has type
`{Int | __elem ∈ keys(𝑝.0)}`. The projection rule (`emit_proj`) requires a projection's
codomain to be that type, read with the projection's own binder as `𝑝`. Check mode reads the
binder off the recorded type; emission, which applies `.𝑘` to an argument already typed, seeds the
projection's type as a function of that dependent tuple (`emit_apply`), since an open tuple's
positions stand outside the components a later one reads.

`Type::projection_type` constructs the function whose result reads earlier components of its own
input. `Expr::projection_of` applies that function to the projected value and discharges its binder.
Each projection function binds the input its result reads, including projections inside a quoted
term's type slots.

The nested-lambda rule types `.1` out of the pair it builds as `(𝑝 : 𝑇) ⇒ 𝐷(𝑝.0)`, with the
pair's own binder as the projection's, as every morphism eliminated from `λ 𝑝 → …` binds it. The
projection applied to `𝑝` discharges `𝑝` at itself, which `subst::discharge_codomain` answers by
opening the codomain at the name.

### Flattening

`flatten_domain` reshapes keys, `((𝑖, 𝑗), 𝑘)` into `(𝑖, 𝑗, 𝑘)`. Its type rule takes
`(𝑝 : (𝑎 : 𝐴) × 𝐵(𝑎)) × 𝐶(𝑝.0, 𝑝.1)` to `(𝑎 : 𝐴) × (𝑏 : 𝐵(𝑎)) × 𝐶(𝑎, 𝑏)`, rewriting `𝐶`'s reads of
`𝑝.0` and `𝑝.1` into references to the new components. The reshaping is an operation in the types as
at run time. A feed under several loops takes its flat key
(`docs/chl-spec.md`, "8.4 Deferred collections") from one `uncurry(𝑛)` over its levels instead
(`feed_nest::flatten_nested_contribution`), as a comprehension over several generators does
([ir.md, "Several generators"](ir.md#several-generators)).

### Subtyping

Two dependent tuples of one length relate component by component (`constrain_go`). During
inference a component reads the ones before it by name, as a codomain reads its function's
binder, so each side's names are aligned onto the other's for the components after them, and a
comparison opens both sides at their corresponding names when either side holds variables.
Compaction places every positional component `𝑘` under the `𝑘` components before it. A plain tuple introduces unnamed
crossings and weakens references to enclosing binders by `𝑘` (`subst::weaken_pi_binders`).
A dependent tuple uses its component binders. Both presentations use the same coordinates.
Equal closed widths merge component by component into `CompactType::dep_tuple`.
Materializing a plain tuple removes the unnamed crossings with `subst::tuple_of_components`.

A plain tuple meets a dependent one with its components unnamed, so the dependent side opens at
its names, and each later component is judged with the earlier names bound at the plain tuple's
component types (`ComponentScope`): `{Int | __elem == 1} × {Int | __elem == 5}` is below
`(𝑎 : Int) × {Int | __elem >= 𝑎}` since `5 >= 𝑎` given `𝑎 == 1`. A tuple built in place meets a
written dependent annotation with the earlier components read at its parts instead
(`emit::dep_tuple_at`). A dependent tuple meets an open tuple position by position, each
component joined over the earlier ones (`Mapping::Join`), and compaction meets an open tuple into
a dependent one when the open prefix fits its closed width. Materialization builds the tuple
with `Type::dep_tuple`, which collapses it to
the plain tuple where no component reads an earlier one. As a collection's domain it is
invariant, like every domain.

### A refinement on a collection's domain is data

A refinement on a value records a fact about a value already fixed. A refinement on a
collection's domain decides which entries exist. A body that holds a collection whose domain reads
a lambda's parameter varies with the parameter, so the body is not constant in it, and the lambda
belongs to the nested-lambda rule rather than to the Pi-constant form
([A parameter only the type reads: the Pi-constant form](optimization.md#a-parameter-only-the-type-reads-the-pi-constant-form)). `λ 𝑖 → λ 𝑘 : {Int | 𝑘 ∈ keys(𝑖)} → …`, a
group-by whose key reads `𝑖`, has such a parameter, as does a comprehension filtered by the
enclosing binder, `λ 𝑟 → λ 𝑣 : {Int | 𝑣 > 𝑟} → …`.

The collection may sit below the body's own domain. Under `λ 𝑖`, the rows of
`(𝑗 : 𝐽) ⤇ ({𝐾 | 𝑝(𝑖, 𝑗)} ⤇ 𝑉)` have domains that read `𝑖`, so the rows' entries differ for each
`𝑖` while the outer domain `𝐽` does not read it. The collections a body holds are its rows, the
components of a tuple, record or variant, and a history's function.

A compute function's type cannot say whether a collection in its result is one it builds or one
it takes and returns: the group `λ 𝑔 : 𝐺(𝑘) → (𝑔, 1)` returns its argument, and a loop's writer
builds the row it feeds. Its term can. A filter defines a collection's domain, as a cast's target
or, once an enclosing elimination has rewritten the cast, as a refinement on a comprehension's
binder, so a body that holds one reading the parameter varies with it, inside a compute function
as anywhere else. A comprehension's binder ranges over the keys of the source it applies it to,
so the refinements that source's domain carries are restated there rather than built, and only
the ones beyond them count. A compute lambda's binder type is what it takes, and does not count.

A domain that reads a binder of the body's own type does not vary the body. A group's domain reads
the group's key, `(𝑘 : 𝐾) ⤇ ({𝐼 | key(𝑒) == 𝑘} ⤇ 𝑉)`, and that family is the Pi-constant
type the group-by recognizer plans. A collection the body takes as an argument does not vary the
body either: `sum` over a collection whose domain reads the parameter is the same `sum` for every
value of it.

### A group-by whose key reads an enclosing binder

The group-by recognizer (`src/ccl/planning/groupby.rs`) buckets a partition
`{𝐼 | key(𝑒) == 𝑘}` with one `converse`, which needs `key` closed. A key that reads an
enclosing binder partitions differently for each value of the binder, so lambda elimination reads
the partition as a filter on the group's elements that reads the enclosing binder, and the
nested-lambda rule lifts it onto the pair, where planning applies it once per pair. A partition
that reads the enclosing binder only as the comparand `𝑘` stays the Pi-constant group-by.

### One binder for one value

Two binders that denote one value give every type that reads either two spellings, and types
compare structurally, so the two spellings disagree.

A lambda applied to a term becomes, after lambda elimination, a pairing `⟨id, 𝑔⟩ ≫ ℎ` whose pair
`𝑥 = (𝑎, 𝑔(𝑎))` is bound by the dependent projection that starts `ℎ`. The types after the
projection read `𝑥`. Product β removes the pairing with the projection, so it rewrites `𝑥.0` to
`𝑎` and `𝑥.1` to `𝑎 ▷ 𝑔` in those types, and declines where the pairing names no binder for `𝑎`
(`docs/operational-semantics/lowering.md`, "Simplifying expressions").

### Lifting a filter onto the pair

The nested-lambda rule writes a lifted filter over the pair's element, `𝑎 ↦ __elem.0`. A
refinement nested in the filter's subterm types reads it as `__elem^1.0`, one refinement out
([A refinement's element is referenced by index](#a-refinements-element-is-referenced-by-index)).
A filter reading `𝑎` where the pair is otherwise not dependent is not lifted: it stays on the
second component, which makes the pair the dependent tuple `(𝑎 : 𝐴) × {𝐾 | 𝑝(𝑎, ·)}`. Planning
applies it as `filter_values` over the pair of `𝑎` and the keys (`planning/correlated.rs`,
`emit_component_filter`). Keys that read `𝑎`, a boxed row's `σ₁(𝑎)`, keep that pair the dependent
tuple `(𝑎 : 𝐴) × 𝐾(𝑎)`.

Where the pair is iterated, planning applies the lifted filter (`emit_pair_filter` in
`src/ccl/planning/correlated.rs`). Where it is built by applying the curried lambda, the zip
states it: exponential beta rewrites `⟨𝑔, curry(ℎ)⟩ ≫ apply` to `⟨id, 𝑔⟩ ≫ ℎ` and refines the
zip's pairs with `ℎ`'s domain refinements (`simplify::stating_domain_of`), since every pair it
gives, `(𝑥, 𝑔(𝑥))`, is one `ℎ` was applied to.

A filtered cast can wrap a collection `𝑐` instead of a lambda: `cast(𝑐, {𝐷 | 𝑝} ⤇ 𝑉)`. Lambda
elimination eta-expands `𝑐` to `λ 𝑦 → 𝑦 ▷ 𝑐` (`lambda_elim.rs`, `eta_expanded`), which makes the
cast `λ 𝑦 : {𝐷 | 𝑝} → 𝑦 ▷ 𝑐`, and the nested-lambda rule lifts `𝑝` onto the pair as above. A
guarded loop over the outer loop's element produces this shape with a `𝑐` that reads `𝑎`: the
element is a boxed row or a group, and `𝑐` is that element.

Eta expansion opens `𝑐`'s codomain at its fresh element binder and binds the name
in the lambda's type. Lifted filters read pair components through `pair_projection`. If the
selected component reads an earlier component, the projection's function type binds the pair.

Only a data function's binder carries filters. A compute function's parameter refinement is the
type each argument already has, as `λ 𝑛 : Int@10 → …` over the values of `[10]`, so it stays on
the second component and nothing lifts.

### Iterating a dependent tuple

A curried site over a dependent tuple, `curry(𝑔)` with `𝑔 : ((𝑥 : 𝑋) × 𝐷(𝑥)) ⤇ 𝑉`, has no one
key collection every row shares. Planning writes it `(𝐹, 𝑔) ▷ curry_over`, where
`𝐹 : (𝑥 : 𝑋) ⇒ (𝐷(𝑥) ⤇ 𝐷(𝑥))` gives each row its keys (`src/ccl/planning/correlated.rs`,
`keys_family`), and op-conversion pairs each row with its own keys through `strength_over`
(`src/interpreter/design-operators.md`, "A correlated inner comprehension"). A collection every
row shares is `𝐹 = const(𝐾)`.

A membership component `{𝐾 | 𝑘 ∈ 𝑀(𝑥)}` has the image of `𝑀(𝑥)` as its keys, so `𝐹` is
`(λ 𝑥 → 𝑀(𝑥)) ≫ converse ≫ map_domain`, with `𝑀(𝑥)` written in the indexed form a
comprehension reaches lambda elimination in, `λ 𝑟 → 𝑟 ▷ 𝑠 ▷ 𝑓` for the chain `𝑠 ≫ 𝑓`. The
first morphism binds `𝑥`, whether or not its codomain reads it, since the keys `map_domain` yields
are stated at `𝑥`. A witness projection through the row, `σᵢ(𝑡(𝑥))`, has the row's own keys
([A `for` loop over a sum](collections.md#a-for-loop-over-a-sum)). A second component of any other
shape, and a tuple of more than two components under one `curry`, are refused.

A domain whose keys are a dependent tuple is enumerated as a family too, where an iteration site
ranges over it, as a filtered flattening does (`iterate::domain_keys`). Predicates on the second
component become pair filters when its keys can be enumerated before applying them, as at a
curried site (`correlated::emit_component_filter`). The first component's
keys, composed with the family `𝐹`, flatten with `uncurry(2)` and take their keys as their values
by `map_domain`. A tuple of more components is the tuple of all but the last, as one component,
and the last read at that prefix's projections; the pairs this enumerates splice back into one
tuple through `[0] ▷ flatten_domain`.

A closed sum with dependent arm keys enumerates each arm under its own type. A `Copair`
tags the resulting keys, with `Unit` as its shared value type. `map_domain` yields the tagged
keys as values for the iteration.

A site over a plain pair whose element is read out of a collection the enclosing value carries,
`(.1, .0 ≫ 𝑝) ▷ zip ≫ apply` for projections `𝑝`, takes that collection's keys per row as well: `𝐹`
is `𝑝 ≫ map_domain`, the identity's where `𝑝` is empty (`row_collection`). The collection's domain
is a generalized parameter, bare or a family's application (`Type::generalized_param`), which
differs per row, so it is matched with the projection's type instantiated at the site's input. A
body that reads no element names no collection, and the site's own type does: its inner domain, a
generalized parameter, is the domain of a collection the enclosing value holds, which
`collection_typed_at` finds through the enclosing value's tuple components. A site whose inner
domain is a generalized parameter that no such collection has is refused, since enumerating the
parameter's bound would look each row up at keys it lacks. An inner domain that is one membership
refinement `{𝐾 | 𝑘 ∈ 𝑀}`, with `𝑀` reading nothing the row binds, is the same keys at every row:
the image of `𝑀`, keyed by itself, as an iteration site's membership is (`membership_keys`).

### At run time

A dependent tuple's extent bounds its keys component by component (`extent_of`), as a plain
tuple's does: a component that reads an earlier one does so in which keys it holds, and its bound
is its kind's. Which keys exist is the data's, so the tuple's entries are a family of collections
rather than one collection, and planning rewrites a site that ranges over one into a site over
that family before any operator is built
([Iterating a dependent tuple](#iterating-a-dependent-tuple)). A
nested `Tile::DataFunction` already keeps a separate run of keys per row, and `Converse` and
`MapDomain` act beneath standing levels, each row's collection on its own, which is how a key
family runs per row.

### Open

- A row typed by a sum and reached through a loop has its own domain as its fiber. The fiber may
  be the key type refined by membership in that row, with a check-mode rule that a key in
  `dom(𝑐)` indexes `𝑐`.
- A dependent tuple as the witness of a `SubtypesOf` kind needs a membership check against the
  kind's tuple of key types.
- The projection rule where the projected tuple is a refinement's own element, as in a lifted
  filter. A nested refinement reads that element as `__elem^1`
  ([A refinement's element is referenced by index](#a-refinements-element-is-referenced-by-index)).
- A pairing `⟨id, 𝑔⟩ ≫ ℎ` that reaches a type check without product β removing it compares a
  product against the dependent tuple `ℎ` takes. Typing the pairing at that dependent tuple and
  comparing types up to projections out of a pairing would accept it.

---

## Traits

The constraint lattice can state that two positions are **equal** or **related by subtyping**. That is everything an operator needs when its result *is* one of its operands — `max(xs)` returns an element, `x.f` returns the field — because "is one of" is a shared lattice position. It is not enough for an operator whose result is **computed from** its operands, and `+` is the smallest example: the sum of two values is neither of them.

### Vocabulary

* A **trait** is a named requirement a list of types may satisfy — `Addable`, `Orderable`, `Equatable`. **A trait is not a type**: no `Type` variant, no lattice point, no subtyping edge, and the type grammar and `constrain_go`'s rules are untouched. Types *satisfy* traits.
* An **instance** is one row of a trait's table: the types it accepts, and the types it associates with them. Written `Addable(Int, Int ⇝ Int)` — accepted types, then `⇝`, then the associated ones.
* An **associated type** is a type a trait *names* — `Output`, the type an arithmetic operator's result takes. A trait is a requirement rather than a function, so it associates any number, **including none**. A type is associated only when it *depends* on the types satisfying the trait: a comparison's `Bool` is the same for every pair `Equatable` accepts, so it belongs to the operator's signature and `Equatable` associates nothing — recording it as an association would claim the trait determines something it does not.
* An **obligation** is what one *use* of a trait records: the demand that some instance fit the type positions at that use — one **operand position** per argument the trait takes, and one **associated position** per type it names. It is a single claim with two halves, and neither alone is the obligation: *the operand positions are types some instance accepts*, **and** *each associated position is what that same instance associates*. Every position is an ordinary inference variable, unrelated to the others.

A signature carries an obligation beside its type — `𝑓 : 𝐴 ⇒ 𝐵 requires MyTrait(𝐴 ⇝ 𝐵)` — and inference must find an instance satisfying it. Nothing about that is operator-specific: obligations ride variables into schemes ([Requirements are generalized](#requirements-are-generalized)), so a function inherits the requirements of the operators in its body, and `λ 𝑎 𝑏 → 𝑎 + 𝑏` is `∀ 𝐴 𝐵 𝑂. 𝐴 ⇒ 𝐵 ⇒ 𝑂 requires Addable(𝐴, 𝐵 ⇝ 𝑂)`. An operator mints one, and so do a `requires` clause at a use ([type-parameters.md](type-parameters.md)), a call of a trait's function ([Trait functions](#trait-functions)), and a method call whose receiver's type is unknown where it stands, of the method's own trait ([nominal-types.md, "Method calls"](nominal-types.md#method-calls)).

An operator's own signature is `𝐴₁ ⇒ … ⇒ 𝐴ₙ ⇒ 𝑅` plus its obligation, for the trait's arity `𝑛`, where `𝑅` is either one of the associated positions or a type the operator fixes. The three shapes the current operators take:

| operator | signature | obligation |
|---|---|---|
| `+` | `∀ 𝐴 𝐵 𝑂. 𝐴 ⇒ 𝐵 ⇒ 𝑂` | `Addable(𝐴, 𝐵 ⇝ 𝑂)` |
| `==` | `∀ 𝐴 𝐵. 𝐴 ⇒ 𝐵 ⇒ Bool` | `Equatable(𝐴, 𝐵)` |
| unary `-` | `∀ 𝐴 𝑂. 𝐴 ⇒ 𝑂` | `Negatable(𝐴 ⇝ 𝑂)` |

Mechanism: `src/ccl/infer/solver/traits.rs`.

An associated position like `𝑂` is an ordinary inference variable, not a marker standing for a computation. So information flows *backwards* through an operator's result, and misusing that result is an ordinary diagnostic: `(1 + 2) and True` fails as a bound conflict. A marker could not do this — the solver cannot compare an unreduced computation against anything — and a function could then not be typechecked without seeing its call sites.

### A trait is a relation, and today it relates only types

A trait over `𝑁` operand positions, `𝐴` associated types and `𝐹` associated
**functions** is an `(𝑁 + 𝐴 + 𝐹)`-ary relation in which the `𝑁` operand types
functionally determine the `𝐴` types and the `𝐹` functions; `⇝` separates the
determining side from the determined one. An instance is one hyper-edge, and
resolution is the search for a hyper-edge consistent with what inference has determined
about the operand positions.

The compiler's traits, which `std` declares (`StdTrait`), have `𝑁 ∈ {1, 2}`, `𝐴 ∈ {0, 1}` (`Output`, or nothing) and `𝐹 ∈ {0, 1}`:
each arithmetic trait associates the function its operator calls, `add` for `+`, and
`Equatable`, `Orderable` and `AddableRefined` (the trait of the temporary `^+`; see
[An operator is refined by the operation it computes](#an-operator-is-refined-by-the-operation-it-computes))
associate none. A trait a module declares has any
`𝑁`, `𝐴` and `𝐹` ([Trait functions](#trait-functions)).

An arithmetic trait's rows denote distinct functions: `Addable(String, String ⇝ String)` is
concatenation and `Addable(Int, Int ⇝ Int)` is integer addition. Each compiler row is a
`@Builtin instance` of `std`, which lowering gives a primitive for each function its trait
declares (`InstanceBody`, from `StdTrait::primitive`), and an operator a compiler row answers runs that
primitive ([An operator's instance](#an-operators-instance)), so `+` on strings is `Concat` once
coalescing has chosen the row. A primitive is one operation at every base its rows accept: `Add`
at `Int` and at `UInt` is one primitive, and the interpreter runs it at the operand column's
representation (`apply_binop_column`, in `src/interpreter/binop.rs`).

A comparison associates no function because it is by value: two values are equal when they are
the same value, and a nominal type's order is the one its declaration writes (`docs/chl-spec.md`,
"Equality and order"). No instance redefines either, which is what lets a hash join's equality,
`groupby`'s partition and a refinement's `==` mean one thing.

Traits and instances are *data*, one representation for the compiler's and a module's alike.
Every trait is a declaration (`TraitDecl`, held by `Trait`): its operands, its associated types
and its functions. Lowering builds every one, the compiler's included: they are `std`'s
(`stdlib/src/std.cambra`), and a `@Builtin` trait takes its product reading and its collection
reading from `StdTrait::builtin_reading`. An instance (`TraitInstance`) is a head of patterns over
its type variables, the associated types it fixes, its conditions and its functions. A compiler
instance is a `@Builtin` one, whose head names base types and whose functions are primitives;
every other instance's functions are its `def`s' bindings (`TraitInstance::binds_functions`), and
inference reads that, not where an instance is declared.
A program's `InstanceTable` holds every instance lowering adds, `std`'s among them, and the traits
the compiler names (`InstanceTable::std_trait`), which an operator, a loop and `max` require. A
test over a tree no program lowered passes the table of `std` alone (`lower::std_instances`).
Inference reads every obligation's candidates from the table it is given, so a declared trait or
instance is a table extension rather than a new mechanism.

#### What the tables hold

An instance names a **pattern** at each operand: a type variable, a base type, or a nominal type
applied to patterns. The pattern's **head** (`InstanceHead`) is a base type, a nominal type at any
arguments, or `Any` for a variable standing as the whole operand, which is what narrowing reads.
Every compiler instance accepts bases only, and every one is homogeneous:
`Addable(Int, Int ⇝ Int)`, never `Addable(Int, String ⇝ …)`.
`Equatable(Option(𝑇), Option(𝑇)) requires Equatable(𝑇, 𝑇)` is `std`'s declared instance, beside
`Option` (`docs/chl-spec.md`, "Equality and order"). Two instances overlap when their patterns unify (`unify_all`), which
lowering refuses. These are the tables' content, not properties of resolution: nothing in
narrowing or deposit assumes them. So a trait rejecting a variant is what these rows happen to be,
and not a judgement that such types are incomparable.

The compiler's rows mirror the interpreter's primitives (`apply_binop_column`, in
`src/interpreter/binop.rs`), so a program inference accepts is one the interpreter can run.
`Equatable` has a `Unit` row, which `Option(Unit)` requires (`nominal-types.md`,
[A constructed value states its constructor and payload](nominal-types.md#a-constructed-value-states-its-constructor-and-payload)),
and `Orderable` has none. There is no cross-base row, since `Int` and `UInt` never join.

A nominal head names no one type, so the requirement sweep deposits nothing for
it ([Requirements are read together, once](#requirements-are-read-together-once)), and a pin never
chooses it. An `Any` head accepts every contribution: a base or a nominal type narrows the
candidates to those with its head or `Any` there, and anything else, a product, a function, a
variant or a type parameter, to those with `Any` (`narrow_to_variables`). A position some
candidate takes any type at is no requirement on its own place, so the sweep and a pin skip it.

#### An instance's arguments

Instances of one nominal type at different arguments, `Describe(Two(Int))` and
`Describe(Two(String))`, share the operand's head, so the operand's declaration leaves both. Once a
nominal type arrives at a position whose candidates differ below it, the obligation opens an
**argument position** for each of its arguments (`TraitObligation::expand`). The position's path is
the operand and the argument indices into the nominal types along the way. A variable standing
at an argument is watched there, and one already determined is offered at once, so `Int` reaching
`Two(𝑋)`'s `𝑋` narrows to the first instance as a base reaching an operand would.

A candidate admits a contribution at an argument position when its pattern there is that head, or
a type variable at or above it; a type variable admits anything, including a product or a type
parameter. An assumption admits it when it states that type there. An argument position is no
requirement on its own place, so the requirement sweep reads only operand positions. Narrowing
at argument positions is not a match: a variable named twice in a head stands for one type, which
the selected instance's bound enforces, and dispatch matches the whole pattern (`matches`).

#### Selecting a declared instance

A declared instance states its associated types and its conditions over its head's variables,
`Container(Two(𝑇) ⇝ 𝑇)` or `Area(Two(𝑇)) requires Area(𝑇)`, so they are known only at an
obligation's operand types; so does the compiler's instance for `Option`. Once a contribution has
narrowed an obligation's candidates to one such instance (`TraitObligation::try_select`), its
variables become fresh variables `𝛼`, and:

- each operand is bounded **above** by the type the head names there, `Two(𝛼)`. That is what the
  instance accepts, and the bound carries the operand's arguments into `𝛼`;
- each associated position receives the instance's type for it, `𝛼` for `Elem`;
- each condition becomes an obligation of its own at `𝛼`, answered by the instances and by the
  assumptions in scope where the selecting obligation was minted.

The fresh variables for the instance's parameters and its conditions inherit the operand scopes.
A nominal argument can carry a refinement that refers to a collection key in one of those scopes.

Selection waits for a contribution: a trait with one instance has not chosen it before anything is
known about the operands, so a definition that calls the trait's function on a parameter states the
requirement rather than the instance. An obligation an assumption still answers selects nothing.

#### An instance's conditions end

Selecting an instance mints an obligation for each of its conditions, and each of those selects an
instance in turn. Lowering refuses an instance whose conditions could select without end where the
instance is declared (`traits::check_conditions_end`), by the rule of `docs/chl-spec.md`,
"Declaring an instance":

- A type's **depth** is how deeply it nests, a type variable counting 0.
- Each condition is **no deeper** than the head: its depth is at most the head's, and each type
  variable stands in it no deeper than at its deepest place in the head. No instantiation then
  makes the condition deeper than the head.
- A condition on the instance's own trait, or on a trait not declared before it
  (`declared_before`), is **shallower**: both comparisons are strict, so every instantiation makes
  the condition shallower than the head.

Traits are ordered by declaration: the compiler's first, then a module's in source order. Along a
chain of obligations depth never grows, and a step that keeps the depth moves to an earlier trait.
Traits are finitely many, so an endless chain would shrink a natural number infinitely often, and
every chain ends. The check covers every entry of the instance's `requires`, since `try_select`
mints an obligation for each. `traits::entailed`, lowering's
check of a trait's requirements at an instance, follows the same conditions and a product's
components, which are shallower than the product, so it ends too.

An instance is judged by its head, its conditions and the order of the traits they name, all of
which its module declares or imports. A variable may stand in a condition more often than in the
head: repeating a variable leaves depth unchanged, and a binary trait at one type,
`Equatable(𝑇, 𝑇)`, repeats one.

##### Termination rules not taken

Instance resolution is resolution over Horn clauses, for which termination is undecidable; GHC's
type classes under `UndecidableInstances` are Turing-complete. Each rule here is a sufficient
condition. The rule above measures terms by depth and orders traits, a level mapping in the terms of
termination proofs for logic programs (Bezem's recurrent programs; De Schreye and Decorte,
"Termination of logic programs: the never-ending story").

- **Size, with traits unordered** (GHC's Paterson conditions): each condition has fewer
  constructors and variables than the head, and no variable more often. It refuses
  `instance forall (F) Scales(Vec2, F) requires Multipliable(Int, F)`, whose condition has the
  head's size, and `requires Equatable(T, T)` under a head that names `T` once.
- **Size within cycles of the instance graph**: only a condition whose instance can reach its own
  again shrinks. Whether it can depends on instances its module need not see. With traits `P` and
  `Q` and a type `Pair` in one module,
  `instance forall (X, Y) P(Pair(Wa(X), Y)) requires Q(Pair(Y, Wa(X)))` in `Wa`'s module and
  `instance forall (U, V) Q(Pair(Wb(U), V)) requires P(Pair(V, Wb(U)))` in `Wb`'s resolve
  `P(Pair(Wa(𝑎), Wb(𝑏)))` back to itself, and only a module importing both sees the cycle.
- **A check along each chain as it resolves**, refusing a condition whose types embed an earlier
  one's, as Scala's implicit divergence check does and as calls of an instance's function are
  judged ([Trait functions](#trait-functions)): it reports at a use rather than at the instance.
- **A depth limit**, as Rust's `recursion_limit` and GHC's `-freduction-depth` impose: it refuses by
  a number the language does not state.
- **Coinduction**, answering a goal identical to one being resolved, as GHC's recursive
  dictionaries and Rust's auto traits do: it ends only a chain that repeats a goal, not one that
  grows.

### A product is answered off the table

`Equatable` holds of two tuples or records of the same shape when each field's components are
`Equatable` in turn: `{𝑎₁ … 𝑎ₙ}` and `{𝑏₁ … 𝑏ₙ}` when each pair `𝑎ᵢ`, `𝑏ᵢ` is. No row states it,
since a row accepts bases, so it is a **comparison rule**: a candidate beside the rows, whose state
an obligation records (`ComparisonRule`). A base contribution rules the rule out; the first product
contribution leaves it the one candidate and applies it (`apply_comparison_rule`), and a product
arriving afterwards has to have the same shape. Applying it records:

- One condition per field: an obligation of the same trait over a fresh variable per operand
  position, the component that operand holds at that field. A variable is minted in its operand
  variable's telescope, since the component it receives can name any binder the operand can
  ([The invariant](#the-invariant)).
- Each operand bounded above by a product of the shape over its own variables, which carries the
  operand's components into their positions as they arrive.

- **The components pair by field, one position per operand.** `𝑎ᵢ` and `𝑏ᵢ` stand at different
  positions of one condition, so the rule relates them as a row would, and they need not be one
  type.
- **A component still unknown resolves later.** It reaches its condition by the ordinary
  delivery path, so a record key whose field type has not arrived is deferred rather than read
  early and missed.
- **The bound is the base case's write-back, one level up.** It is an upper bound for the reason
  [What an obligation determines](#what-an-obligation-determines) gives, and over fresh
  variables, so no component's refinement holds the operand beside it to one literal
  ([Refinements are transparent](#refinements-are-transparent)).
- **Once applied, the rows have no part.** The requirement sweep skips the obligation, and a
  base arriving afterwards contradicts the product rather than narrowing the rows.

Only the comparisons have the rule (`Trait::is_structural`): `Equatable` on any product, and
`Orderable` on a tuple only, lexicographically (`Trait::admits_product`). A record's fields carry
no order, so a record reaching an `Orderable` position is rejected; arithmetic has no product
reading at all.

Variants use the comparison rule for equality only. A tag arriving on either operand adds
one payload condition. Each operand is bounded above by an open variant naming that tag over a
fresh payload variable. An operand that does not have the tag contributes nothing at that payload;
an operand that acquires it later contributes its type to the condition. The rule compares the
union of the operands' tags, not the intersection. Every payload must be equatable. The same tag
on both operands must have a common equatable payload type.

For a nominal comparison, a parameter can have different subtypes in covariant argument
positions. The instance applies at their common nominal supertype. Inference's check of a repeated
head parameter (`check_repeated_parameters`) and the post-inference check both recover that type
from concrete operands with the join a `case`'s arms take (`join_resolved_types`).

### A collection is answered off the table

`Iterable(𝐶)` holds of a structural collection, whose `Elements` is the collection itself. A loop's
source `𝑐` lowers to `𝑐 ▷ Iterable::elements` (`lower_loop_source`), and over a data function, a
sum, or a feed that call returns its argument. No row states it, so it is a **collection
rule**: a candidate beside the rows, whose state an obligation records (`CollectionRule`). Only a
trait with a collection reading has the rule (`Trait::reads_collections`), and only `Iterable` has
one.

- **The first collection applies it.** A contribution that is a function or an append history
  clears the rows and relates the operand's variable to `Elements` (`narrow_collection`). Later
  contributions reach `Elements` along that edge. A contribution is delivered without the edge
  substitutions it was recorded under, so a copy of it would name a dependent source's discharged
  binder free: a group-by's group names its key binder.
- **A base or a nominal type rules it out**, as it rules out the comparison rule. A collection
  arriving after either is rejected, and a base or a nominal type arriving after a collection is
  rejected.
- **An upper bound decides it as a lower bound does.** Only a collection is below a collection. A
  structural upper bound on a watched variable is delivered to an obligation that reads
  collections (`notify_upper`), and `link_watches` replays a linked variable's structural bounds on
  both sides. A bounded annotation `xs <: Map(K, V)` gives its variable no lower bound at all.
- **While the rule may answer, the rows do not agree.** The rule associates the operand, which no
  row states, so `agreed_assoc` settles nothing for an obligation whose rule is open. Otherwise a
  program with one `Iterable` instance would deposit that instance's `Elements` on every loop
  before the loop's source arrives.
- **The requirement sweep skips the obligation** while the rule may answer, as it skips one the
  comparison rule answered: the rule accepts every collection, which an intersection of bases cannot
  state.
- **Emission removes a proved identity.** For `𝑐 ▷ Iterable::elements` with an inferred trait
  operand, the type of `𝑐` or an upper bound in the same scope can establish a data kind.
  Emission replaces the call with the typed `𝑐` when there is no annotation to apply.
  An explicit `Iterable` assumption can constrain the associated type further, so a call under
  such an assumption places its obligation.
- **Coalescing carries out a later answer.** A call whose obligation the collection rule answers
  is replaced by `𝑐` before any other rule reads it, in the tree and in each predicate copy
  (`elements_of_a_collection`; [A call reads its obligation's
  answer](#a-call-reads-its-obligations-answer)). A message's predicate copy drops it the same way,
  so a diagnostic spells the source as the program does. A call a declared instance answers is
  replaced by that instance's function, as any trait function's is ([Trait
  functions](#trait-functions)).

A comprehension's encoding states two facts about the collection it walks, and states them on the
`elements` call: its kind, and, for an unfiltered single generator, the equation between its
domain and the comprehension's
([A shared hole naming a domain states an equation](#a-shared-hole-naming-a-domain-states-an-equation)).
The call's type is a variable, so the annotation names its own binder. A dependent source's
codomain reads the source's binder, and the annotation's codomain variable is minted in the scope
of the binder it names, which the codomain edge renames the source's to.

### Refinements are transparent

`{𝑇 | 𝑝}` satisfies a trait exactly when `𝑇` does. This holds by construction: satisfaction is judged on each bound contribution as it arrives, and refinements are peeled at that moment, when the base exists. Peeling at emission instead would have nothing to work on, an operand usually being still a variable there.

Transparency follows from incremental resolution and is permanent. A candidate set only ever shrinks ([Resolution is incremental](#resolution-is-incremental)), and a refinement is one of the things a bound can deliver late; if `{𝑇 | 𝑝}` could satisfy a requirement `𝑇` does not, a refinement arriving after the base would have to re-admit a dropped candidate, and order would start to matter.

Growing `𝐹` above zero would not change this. Choosing between two functions by `𝑝` is dispatch on a fact about a *value*, which a table keyed on types cannot express — and which no refinement survives in any case: `𝑥 + 𝑥` where `𝑥` is `2` produces `4`.

### Resolution is incremental

Each operand contribution narrows the candidate instances. The obligation deposits the
associated type once the remaining candidates agree on it, including the value guarantee of
a refining operator. Both the common base and the final result accumulate monotonically.

A contribution arriving at a position is one of six things, and each has its own outcome:

| contribution | example | outcome |
|---|---|---|
| a **base** or a **nominal type** | `Int`, `Two(Int)` | narrows the candidate set by its head, and by a nominal type's arguments where the instances differ below it ([An instance's arguments](#an-instances-arguments)) |
| **not determined yet** | a variable, a hole, a `Feed` place whose payload arrives separately, to every trait but `Iterable` | nothing to say |
| a **product** | a tuple, a record | answered componentwise by a structural trait, rejected by every other ([A product is answered off the table](#a-product-is-answered-off-the-table)) |
| a **collection** | a function, a sum; a feed, to `Iterable` | answered by `Iterable` as itself, rejected by every other trait ([A collection is answered off the table](#a-collection-is-answered-off-the-table)) |
| **determined, and none of these** | a variant | rejected — no instance accepts it ([What the tables hold](#what-the-tables-hold)) |
| a **type parameter** | `T` in `def f(T, x: T)` | answered by a `requires` assumption naming it; otherwise its bound is offered in its place, and with no bound, `MissingRequirement` ([type-parameters.md, "Obligations under assumptions"](type-parameters.md#obligations-under-assumptions)) |

A variant's rejection, and a collection's by every trait but `Iterable`, is not silence, because "no
base here" is true of both it and the second row. A collection that merely failed to narrow would
leave `[1, 2] == [3, 4]` well-typed: a comparison has no associated position to strand, so nothing
downstream would object either.

A position that stays in the second row for the whole program — nothing ever determines it — is not a rejection either. Its obligation simply never narrows, and the variable is reported as unresolved rather than as a missing instance.

Two types of different heads at one position have no join. A second head that leaves no candidate
is reported as that missing join (`ConstrainError::NoJoin`, which coalesce reports as
`IncompatibleBounds`), not as a missing instance, whether or not an instance takes it alone. The
obligation records the first type that narrowed each position (`TraitObligation::arrived`).

### What an obligation determines

A deposit records what every surviving instance agrees on. It reaches both kinds of position, at opposite polarities:

| position | bound | because |
|---|---|---|
| associated | **lower** | the obligation supplies the result its candidates agree on |
| associated, pending a choice of operation | **upper** | the result is a subtype of the base every candidate returns |
| operand | **upper** | the table states what *may* reach the operand, not what does |

A lower bound on an operand would invent a value the program never supplied, and would let an under-connected lowering pass by supplying the type its missing edge should have carried. An upper bound cannot: it gives coalesce nothing to resolve *to*.

How much is determined follows from the table. `λ 𝑥 → 𝑥 + 1` is `Int ⇒ Int`, because `Int` at the second position leaves only `Addable(Int, Int ⇝ Int)` and one surviving row fixes every position of it. `λ 𝑎 𝑏 → 𝑎 + 𝑏` determines nothing, and both parameters stay open. Adding `Addable(Float, Int ⇝ Float)` would reopen the first case, two rows disagreeing — which is why a deposit waits for agreement rather than firing on a unique candidate.

**A deposit assumes the candidates are every instance a use can pass.** Non-overlap does not give
that: `instance Addable(M, Int)` with `Output = M` overlaps no compiler row, and for `𝐴 = M` it
breaks "every `Addable(_, Int)` gives an `Int`". It holds today because no use reaches an instance
its definition's module did not see: within a module, an instance a use answers a generic
definition with is declared above the definition (`docs/chl-spec.md`, "Declaring an
instance"), and a use a module importing the definition's would answer is refused (whether one
may is **[Open]** in "Traits and instances across modules [Decided]"). If that item
is decided to admit such instances, a deposit inside a generic definition is no longer a fact of
its uses, and has to wait for the use's types.

Until it is decided, a printed contract does not rely on a deposit
([type-parameters.md](type-parameters.md), "Printing an inferred polymorphic type"). The `Int`
deposited on `inc`'s `Output` reaches its result, so `def inc(a): a + 1` prints as
`forall (A, B, C) A => C requires r: Addable(A, Int), r::Output <: B, B <: C, Int <: C`, with the
join kept rather than read as implied by `Output`. That contract, written back as an annotation,
checks. `forall (A) A => r::Output requires r: Addable(A, Int)` does not: the definition's result
holds the deposited `Int`, which an abstract `r` does not promise.

### Requirements are read together, once

Narrowing consumes one contribution at a time, so an obligation learns only what is *delivered* to it. Requirements that are individually satisfiable and jointly not therefore pass: in `λ 𝑎 → (𝑎 + 1, 𝑎 + "s")` each obligation narrows through its **other** operand, to `{Int}` and `{String}`; neither set is empty, and nothing compares them.

A pass between emission and coalesce closes this. For each value it intersects what every requirement on that value accepts, with three outcomes:

* **Empty** — nothing satisfies them all, so no argument could. `UnsatisfiableOperand`, listing each requirement together with what the trait's other operand accepts, that being what narrowed it.
* **One base** — the requirements determine the value. It is deposited as an upper bound, and the obligations there are narrowed by it directly, since an upper bound does not reach them on its own.
* **Several** — the value stays open.

A value that fails deposits nothing and the pass goes on, so each failing value is reported once,
whichever variable the pass reaches it from and however many rounds it takes.

An obligation records the obligation it copied (`TraitObligation::copied_from`). A copy with the
same candidate rows carries the parent's requirement (`TraitObligation::requirement_source`);
narrowing those rows establishes a distinct requirement for that instantiation. The sweep identifies
an unsatisfiable intersection by these requirement identities and operand positions, combining the
variables of its copies before finding the node that owns the failure. A conflict containing every
requirement of another conflict is a carrier too. Smaller conflicting sets are grouped first,
independently of the order the solver minted the variables in. Distinct instantiations that narrow
the same source requirements differently remain distinct.

The attribution walk reads the grouped variables from the emitted tree. Failing to find any is an
attribution bug, not a reason to blame the program root: that root can be an unrelated definition
that recovery would then omit. `defect_reports.rs` covers a broken definition carried through
aliases, carriers with additional compatible requirements, and separately narrowed copies.

Before depositing, the pass reads the bounds the value already carries. A base that disagrees is `RequirementContradictsBound`, naming both it and the required type. Left to the write, the same contradiction reaches coalesce as two `IncompatibleBounds` naming no trait: a *bounded* annotation and a monomorphic operator's operand are ordinary bounds, so no intersection of requirements sees them. An *exact* annotation does not reach here at all — it delivers a base, so the obligation narrows and fails on its own ([Annotation kinds: exact and bounded](#annotation-kinds-exact-and-bounded)).

A deposit can also fail through a transitive bound that the direct base check does not see.
`OperandFailure::Conflict` keeps the failed edge's origins and its place's variables. A recorded
value origin locates the error even when the value's type is already concrete, as for a wrong-base
checked lookup key. The error retains the edge's related positions too.

Both rejections say no argument could work, and they differ in what collides. An empty intersection is the requirements contradicting each other. A bound conflict is the requirements agreeing, on something the program has already ruled out.

Placement is forced at both ends. **After emission**, because that is when a definition's requirements are all recorded. **Before coalesce**, because a generalized definition's subtree is never coalesced in place, so a walk of the tree would see only use-site clones — and a clone that goes unsatisfiable already fails by delivery. The pass repeats **to a fixpoint**: determining one value can leave a neighbouring obligation with a single row, determining another.

**The pins land after the sweep, and they only select.** A pin site ([An unobservable variable takes the type of its position](#an-unobservable-variable-takes-the-type-of-its-position)) is a variable nothing determined, and only coalesce can tell that nothing did. A pin chooses the type of the variable's position when every requirement on it accepts that type (`accepted_position_type`); an arm payload or an empty literal's element otherwise takes a base every requirement accepts, else `Unit`. Each is a selection from a set this pass read rather than a restriction past it, which `assert_post_emission_narrowing_selects` checks. The pin records its choice in both directions, because an upper bound does not participate in a merge: the `Case`'s join would read the position as contributing nothing and settle on a type narrower than the arm's own slot, which the post-inference check rejects.

A delivery also tightens what the obligation's other positions accept: `Addable` narrowed to `Int` at position 0 accepts only `Int` at position 1. Nothing re-reads a variable standing at such a position against the requirements this pass already intersected for it. What the pin can deliver bounds the exposure. A base the sweep deposited was narrowed into the obligations by the sweep itself, at fixpoint, so the tightening is not new. `payload_trait_default` delivers `Int`, which every trait table contains, so every sibling intersection still accepts it. A base read off the payload's position is neither of those, and an obligation that cannot accept it empties and fails the pin's own assertion rather than narrowing quietly. Whether a stale sibling verdict is reachable at all is unresolved — no program in the corpus reaches one, and the bound is a property of the trait tables rather than of this code.

This is the gap [Checking a definition alone](#checking-a-definition-alone) names. The two are complementary. That walk resolves a definition's recorded bounds, which catches `λ 𝑎 → (𝑎.0, 𝑎.foo)`; this pass needs no delivery, and does not depend on whether anything calls the definition.

#### An operand nothing reaches is judged by its resolution

Narrowing acts on what flows into an operand, so an operand bounded only from above is offered
nothing and its obligations stay undecided, while coalesce resolves the variable to its upper bound.
A loop's positions are such an operand: inference sees them only as the domain of the collection the
loop iterates, so the key type reaches the position variable as an upper bound. After the sweep,
`deliver_resolutions` offers each watched variable with no lower bound the type it resolves to, and
the obligation judges it as one that arrived: a record the loop's positions resolve to fails
`Orderable` there. A variable that stays a variable is offered nothing. The pass runs after the
sweep, whose deposits are upper bounds too, and before the emission seal, since it narrows a
definition's obligations. It runs again over a specialization clone's variables once the pin has
tied them to the use's types (`specialize_use`): the pin can bound an operand from above alone, and
coalescing reads the clone's obligations' answers ([A call reads its obligation's
answer](#a-call-reads-its-obligations-answer)).

#### The unit is a place, not a variable

Every position of a requirement is an ordinary inference variable, but a requirement is *about* a value, and one value is generally several variables. A **place** is that value. It is named by a root variable plus the path of field selections reaching it — each element of the path a **step** — and the empty path names the root's own value. `places_under` returns, per place, the variables standing at it together with the requirements they carry; it is one *place*'s requirements that are read together.

Places are found by following **upper** bounds: `𝑣 <: 𝑈` means `𝑣`'s value reaches `𝑈`, so a requirement on `𝑈` is one on `𝑣`. A variable bound stays at the same place, `𝑣` and `𝑈` being two variables for one value; a structural one descends, so in `𝑣 <: (𝑈₀, 𝑈₁)` the requirements on `𝑈₀` belong one field deeper and not to `𝑣`. Each `𝑈ᵢ` is itself a variable, which is why the path is load-bearing rather than decorative: it is what separates the value `𝑈₀` stands for from `𝑣`'s, and what lets variables reached by different routes be recognized as one value.

Which positions are steps is decided per type former, by an exhaustive match. The rules are one comment per former at `places_under`, in `src/ccl/infer/solver/traits.rs`.

A function's **codomain** is a step; its **domain** is not. Descent groups requirements that constrain the same value, and is not how they are reached — every variable is a root, so all requirements are reached regardless. Across `𝑣 <: (𝐷 ⇒ 𝐶)` and `𝑣 <: (𝐷′ ⇒ 𝐶′)`, the codomains `𝐶` and `𝐶′` consume one value, `𝑣`'s result, and so group. `𝐷` and `𝐷′` are two arguments feeding one parameter — two values — and intersecting their requirements would ask a question the program does not pose. `dom(𝑣)` is a root in its own right, so nothing is missed.

[`link_watches`](#delivery-the-watch-follows-the-edge) runs when an edge is recorded and follows
variable edges only. Reading the completed graph also reaches requirements behind structural
bounds, including tuple fields. Grouping those requirements by the value they constrain is
independent of lambda parameter grouping.

Two problems look like they want an obligation of their own, and are not:

* **A mutable variable's value type** is the *join* over its seed and every write, and the join is already the lattice's: every contribution is a *lower* bound of the mutable variable's value variable, and a positive-position read intersects refinement sets, so a refinement survives exactly when every contribution establishes it. Nothing needs to weaken a contribution to get that — the three rules that emit a contribution edge (`MutWrite`, a mutable binding's initializer, and a `Transact` key's seed) each flow theirs in verbatim. The first two are what define a `:=` mutable variable's `V`; the third is the same rule shape one variable over, on the planning-time `Transact`, whose key has its own value variable and is checked long after `V` is concrete. A mutable variable with a single contribution therefore *keeps* its refinement (`x := 1` is a `Mut(1)`), which is correct: it really does hold that value at every position.

  A write reaching a mutable variable through a borrowed parameter uses the ordinary
  invariance rule. `emit_apply` preserves an explicit `Borrow` argument's place type and reads
  every unmarked argument as a value. The `(History, History)` arm relates the caller's and
  callee's value types in both directions, carrying writes back to the declaration. Borrowing
  does not depend on finding a declared parameter through the application's inferred type.

  A syntactic strip cannot stand in for any of this: `strip_refinements` returns a `Type::Infer` untouched, so it covers a *literal* seed and nothing else — `x := r.a` would type the mutable variable as `{Int | __elem == 0}`. A second strip, on `MutWrite`'s *target*, would weaken a check that should hold; a target that is not a mutable variable is instead refused where the write is emitted (`MutWriteToNonMutable`).
* **A projection's domain** resolving to its open-product *demand* rather than to the value flowing in. Replacing the codomain with a field-selection rule does not fix this, because the demand is load-bearing *inference*: `λ 𝑟 → 𝑟.x` infers `{x: ?} ⇒ ?` from that demand alone, and restoring it as a bound puts the narrow record back on the domain. The problem is that a negative position resolves to its demand, which is the same thing the opposite-polarity fallback exists for — see [Closing the single-sided blind spots](#closing-the-single-sided-blind-spots-no-separate-pass).

A **mutable variable** keeps its extent because nothing strips it. A seed contributes verbatim, so `c := [v for v in xs if 𝑝]` types as the filtered collection it is. That shape then fails downstream: it does not terminate in join planning's `insert_iterate_markers`, while everything before it completes (inference, the post-letrec `typecheck`, group-by recognition, `simplify`). A loop body's write computed from the collection's own value, such as `c := [v + 𝑖 for v in c]`, does not finish compiling either. A constant whole-collection write (`c := [3, 4]`) and a keyed write (`m[𝑘] := 𝑣`) compile (`tests/it/differential_interp.rs`). The non-terminating cases are planning bugs to fix alongside mutable-collection support, not restrictions to encode in the type system.

### An inferred borrow has a separate read type

A borrowed parameter can acquire its place type by forwarding it to another function. Its
ordinary uses must read values before that place type is known. `Typing::prepare_place_read`
records the internal `__PlaceValue(P)` requirement and its associated `Output`. Emission maps
ordinary reads of the parameter's inference variable to that output. Explicit borrows retain `P`.
A scope exit transports a place's read type alongside its place type through the same discharge.
The consuming context chooses which type it needs; internal `Let` results can still name places.

This uses the existing trait obligations, watches, generalization and specialization. A
`StructuralReading::PlaceValue` rule obtains `Output` from `Type::read_value_type` once a place
bound arrives. Mutable and deferred bounds both settle the rule. The collection-element rule
uses the same structural-rule state beside the instance table. No public trait or annotation
syntax names this compiler requirement.

### Delivery: the watch follows the edge

An obligation is attached to each operand variable as a *watch* (`InferVar::watches`). The invariant is **delivery**: a concrete type reaching an operand variable must reach the obligation watching it.

The bound closure does not deliver on its own. Where two variables sit at different polymorphism levels — as a `let` RHS produces, being emitted one level deeper — their edge is recorded by the arm whose closure runs against the *other* side's bounds, so a type already on the lower variable is never re-offered. The graph stays correct but is only *transitively* readable, which coalesce does and emission does not.

A variable's lower bounds are written in exactly four places, and delivery is wired into each:

* `constrain_go`'s concrete arm — delivers the contribution directly.
* `constrain_go`'s var-var arm — propagates the watch *downward*, toward the variables feeding the watched one, and delivers what they already know.
* `constrain_go`'s arm for a barrier variable as the lower bound — propagates the watch to the barrier variable (`link_barrier_watches`) and delivers its lower bounds.
* `extrude`'s proxy seeding, and `freshen_above`'s clone — both seed bounds by direct writes rather than through `constrain_go`.

A barrier variable's lower bounds are not closed against the variable it flows into, so the
barrier variable holds the watches it receives (`InferVar::watches`) and delivers each lower bound
recorded afterwards (`notify_barrier_lower`). Its resolution has the base of a lower bound, so the
base a lower bound offers is the base the watched variable resolves to. `extrude` and
`freshen_above` copy a barrier variable's watches with it.

`link_watches` replays what the lower variable already carries when it links an obligation to it: its
bases, and its type parameters, so an operator on an unbounded parameter is refused whichever edge
arrives first. An obligation that reads collections is also given the variable's structural bounds,
lower and upper ([A collection is answered off the table](#a-collection-is-answered-off-the-table)).

That the list is closed is an argument about today's code, not something the compiler enforces, and a missed delivery is quiet: the obligation never narrows, so a type is left undetermined and surfaces phases later on an interior node. `verify_narrowing_is_complete` checks the argument instead of trusting it — after emission, every watched operand is resolved against the completed graph, and a resolved base must already have narrowed its obligation. `a_concrete_operand_reaches_its_obligation` has a case per mechanism, except the barrier-variable copies, which no case reaches with a watch on them.

The check skips a position whose answer an assumption holds at an application of a bounded family
([Obligations under assumptions](type-parameters.md#obligations-under-assumptions)). Its candidates
are not the answer: the held answer is what the obligation settles on. A use's copy of such an
obligation holds the definition's answer, while its operand reads the variable the use stands the
family at, which resolves to a base.

### Requirements are generalized

Generalization records a trait requirement for each obligation the scheme needs. Calls in
held terms refer to those requirements by index. At a use, `SchemeUse` connects those
references to fresh obligations before instantiating the types that hold them. Each use
then resolves its own obligations as its operand types reach them.

A fixed-result operator checks scalar operands during emission. When their types fix an
unconditional instance of a trait with no functions or associated members, the check discharges
the obligation in place. A retained predicate then carries the checked operator without exporting
its operand proxies or their proof.

An unquantified requirement also proves the same judgment under binders it does not read.
Generalization reuses the unquantified proof even when an unused binder has an empty domain.

### A call reads its obligation's answer

A node a trait answers holds the obligation emission placed for it (`CallObligation`): a trait
function's call (`TraitFn`), an operator (`BinOp`, `UnaryOp`), and a method call whose receiver's
type was unknown where it stands (`Method`). Coalescing rewrites the node by that obligation's
answer (`TraitObligation::answer`). It does not match resolved operand types against the instance
tables: resolving an operand compacts every type its refinements hold, and a comprehension's
source holds the whole chain of comprehensions before it.

The answer is one of these:

- **an instance**, once one is selected
  ([Selecting a declared instance](#selecting-a-declared-instance)), or once contributions have
  narrowed the candidates to one row and no assumption naming a variable or a type parameter still
  answers the obligation. A compiler row over bases states everything at its operands and is never
  selected. An assumption at types naming neither, which a specialization settles, is answered by
  the row its types match;
- **the comparison rule** or **the collection rule**
  ([A product is answered off the table](#a-product-is-answered-off-the-table),
  [A collection is answered off the table](#a-collection-is-answered-off-the-table));
- **an assumption** in scope, which each use of the definition stating it answers in turn;
- **open**, while nothing that has reached the obligation decides between its candidates. The only
  candidate of a trait nothing has narrowed is open: no operand has chosen it.

Coalescing carries out an instance and the collection rule, before anything reads the node:

- `𝑐 ▷ Iterable::elements` that the collection rule answers is `𝑐`.
- A trait function's call or an operator that a declared instance answers becomes a use of the
  instance's function ([Trait functions](#trait-functions),
  [An operator's instance](#an-operators-instance)).
- A trait function's call or an operator that a compiler instance answers runs the instance's
  primitive.
- A method call becomes the candidate its selected row reaches
  ([nominal-types.md, "Method calls"](nominal-types.md#method-calls)).

A surviving trait function with no chosen implementation reports a diagnostic. A walk whose
types are dropped carries out no answer: the
definition's own obligations are answered by its assumptions, and each use's clone carries out its
copies' answers.

A repeated parameter in an instance head constrains several argument positions to the same type.
Once the operands resolve, the solver compares the types at matching occurrences of each head
parameter. Independent deliveries check the base and nominal heads on each path. For example,
`Duo(T, T)` accepts `Duo(Int, Int)` and refuses `Duo(Int, String)`.
`TraitObligation::check_instance_parameters` also checks associated types that other members'
bounds read. For `Item <: Limit`, the slot for `Limit` must agree with the instance's choice at
the resolved operands. Otherwise the solver could widen `Limit` to accommodate an invalid `Item`.

A surviving trait function whose operands leave its instance open reports an undetermined call.
During recovery a missing statement can supply those operands, so this diagnostic is suppressed
with the other undetermined types.

A copy of the node holds the same obligation, so a predicate a resolution copies reads the answers
its original does. A specialization's clone holds the use's copies: `freshen_expr_type_slots` maps
the node's obligation as it maps the node's types, to the copy freshening a watched variable makes
(`freshen_obligation`). An obligation watching no variable above the cutoff was minted by the
enclosing scope and is its own. An operator releases its obligation when coalescing reads its
primitive. The final walk also clears obligations from retained nodes on error paths and from
terms held by types. A successful run leaves each trait function and method replaced by its
implementation.

### Trait functions

A function read from an instance, `summon(Area(_))::area` or `a::area` under
`requires a: Area(S)`, is typed by the trait's signature before any instance is chosen, and the
instance supplies the code once the operand types are known. Its IR node is
`TypedExprNode::TraitFn`, which lowering builds at the types the trait type or the requirement
states: a hole where a summon writes `_`, and the requirement's types, its associated types
included, for a name.

- **Emission** (`emit_trait_fn`) puts the stated operand types in the node's slots and places
  an obligation with a watched position per operand and a variable per associated type. A stated
  operand flows into the watched position; a hole supplies no bound and takes that position
  itself as its type. The node takes the function's signature at those operands: `summon(Area(_))::area` is
  `𝑆 ⇒ Int` under `Area(𝑆)`. An associated type the node states bounds the one the obligation
  settles. A signature (`Signature`) is a type over the trait's operands, its associated types and
  the function's own type parameters; the last are fresh at each call, and the function's
  `requires` clause becomes obligations there, as a generic definition's does at a use. An
  argument no instance accepts fails the obligation where it arrives, as an operator's operand
  does. A `let` binding a name to a function of an instance is generalized (`should_generalize`),
  so each use of the name opens the signature afresh.
- **A signature with borrowed parameters has one product domain.** `function_over` uses the
  single input alone, a tuple for several inputs, and unit for none, matching a `def`'s parameter
  list. An instance function takes each parameter's annotation from the signature. Calls pass
  one argument tuple, and inlining substitutes its components for the instance's named parameters.
- **A requirement's name** chooses no instance. Under `requires a: Area(S)`, `a::area` is the node
  at `Area(S)`, whose obligation the assumption `Area(S)` answers, as it answers
  `summon(Area(_))::area` applied to an `S`. Each use of the definition passes the instance its
  types pick, so specialization chooses the instance either way. When a function takes the
  trait's sole operand directly, its argument can supply that operand if a clause names the
  same rigid type. An exact assumption supplies its associated type to both the call's
  signature and the proof recorded for the call.
- **Coalescing** carries out the answer of the node's obligation
  ([A call reads its obligation's answer](#a-call-reads-its-obligations-answer)). A generalized
  definition's specialization clone holds the use's copy of the obligation, so each clone carries
  out its own. No `TraitFn` survives inference.
  - An instance's functions are `def`s, which lowering binds where the `instance` stands, each
    under a name the instance records. Before anything reads the node, `use_instance_function`
    makes it a use of that name with the node's own type, the signature at the call's types, and
    the use then specializes as any use of a generalized definition does, pinned against that type
    ([Specialization scope and lifecycle](#specialization-scope-and-lifecycle)); a monomorphic
    function's use is an ordinary reference. A name not in the walk's scope is a function declared
    below the call, or the monomorphic function the call is inside, which reaches itself, and
    each is reported.
  - An instance's function may be reached from one of its own specializations at other types:
    `Area(Two(𝑇))`'s `area` calls `Area` at `𝑇`. A clone is coalesced in its definition's scope,
    which leaves out the definition's own frame, so an instance function's frame is kept there
    (`instance_functions`); no source names the binding, so only such a call reaches it. Each
    specialization finishes before the one that calls it, so the splice order stays callees
    first. A use whose key matches a specialization of the same function still being built
    would never end, and is reported (`InstanceCallsItself`). So is a use whose types contain
    those of a specialization of the same function still being built (`InstanceCallContains`):
    the types the use gives the head's variables and the function's own type parameters
    (`InstanceTable::specialization_arguments`), each compared with the one at its place by
    homeomorphic embedding (`solver::containment`). Every infinite sequence of types has an
    earlier one embedded in a later one, so every chain of accepted uses ends. The check
    compares a new specialization with the active ones of its own function, skipping each pair
    where the earlier type is bigger, and memoizes each pair of subterms, so it costs
    `O(𝑑 · |𝑠| · |𝑡|)` for `𝑑` active specializations.

An instance's functions are a `DefGroup`, as a type's own `impl` block's are
([A definition group is emitted in the order its references need](#a-definition-group-is-emitted-in-the-order-its-references-need)).
A call is a reference to one of them once its obligation has selected the instance at the
instance's own types: the head, matched against the operands' bounds so far, binds each of its
variables to the parameter the enclosing function opened for it. The member is then emitted first
(`bind_selected_instance_function`), so each function is bound after the ones of its instance it
calls, and two that call each other at the instance's types are a cycle. An application emits its
argument before its function, so `emit_trait_fn` asks before the argument reaches the operands, and
`emit_apply` asks again once it has (`Typing::bind_instance_function_called`). A call at other
types is answered by another instance or by an assumption, or by this instance at other types,
which the chain rule at coalesce judges, and orders nothing.

#### A trait's requirements

A trait states what every instance requires of its types (`TraitDecl::requires`), over its operands
and associated types. An instance is checked where it is declared: each requirement of its trait at
the instance's types (`Trait::requirements_at`) must hold (`traits::entailed`) by an assumption of the
instance's own clause, a product's components for a structural trait, or an instance declared above
whose head matches and whose conditions hold in turn.

A requirement of the trait states nothing of these: `requires Ranked(T, T)` adds no assumption of
`Same(T, T)`, so a definition under it that uses `Same` at `T` requires it too. The requirements
the trait's clause names (`TraitDecl::named`) are read only by each instance's functions, which
lowering gives the names at the instance's types, beside the names the instance's own clause
binds.

### An operator's instance

`emit_binop` places an operator's trait obligation over its operands, which the node holds, and
types the result by the operator's `OperatorResult`. Coalescing carries out the obligation's answer
([A call reads its obligation's answer](#a-call-reads-its-obligations-answer); `dispatch_operator`,
`run_instance_primitive`):

- **An arithmetic operator a declared instance answers becomes the call its `OperatorCall` makes.**
  `a + b` is rewritten to `let t = (a, b) in t ▷ Addable::add`, a `TraitFn` at the resolved
  operand types and typed by the trait's signature there, whose `Output` is the operator's own
  result. The `TraitFn` holds the operator's obligation, and the walk dispatches it as any trait
  function's ([Trait functions](#trait-functions)), so the call specializes the instance's
  function. Only an operator a declared instance answers has its operand types resolved, since
  resolving copies the refinements' predicates.
- **An operator a compiler instance answers runs the instance's primitive.** The node stays, and
  its operator becomes the row's (`InstanceBody::Binary`): `Concat` for two strings. A temporary `^`
  operator whose row runs the operation it already computes keeps its own kind (`^-` answered by
  `Sub` stays `SubRefined`), and its `unrefined` sibling is the operation its result type names. A
  `TraitFn` a compiler instance answers, `summon(Addable(_, _))::add(1, 2)`, becomes the
  primitive's function (`build_instance_function`).
- **A comparison stays a comparison.** `==` on a nominal type compares the representation, a
  constructor and its argument, which a nominal type's instance of `Equatable` admits
  (`compares_by_value`). An ordering on a type holding a nominal one is compiled to a comparison
  of order keys by operator conversion: each value is read as the tuple of its fields in the order
  its declaration writes them (`OrderKey`, `NominalCtor::orders`), which is a rearrangement of its
  columns, and the tuples compare lexicographically. `max` and `min` over such elements read their
  keys, take the primitive extreme of the tuples, and read the element back.

Every check after inference judges a comparison on a nominal type against the program's
`InstanceTable`: the check at each phase boundary (`typecheck`), and planning's checks of the
terms it builds, which read it from the `PlanningCtx`, since a term such as `converse` states
`Equatable` of its keys.

---

## 4.9 Capabilities

A `Type::Fun` carries what a call reads from its context and what it contributes besides its result,
its `requires` and `causes` clauses ([chl-spec.md, "6.9
Capabilities"](../../../docs/chl-spec.md#69-capabilities)). The `capabilities` slot holds a
`Capabilities` (`src/ccl/capabilities.rs`). A `Clause` states a set and a `Var` collects one during
inference. A `Split` separates the contributions a type accepts from the capabilities it provides.
A data function has the empty set.

A requirement in a capability set is a `TraitRequirement` of one of the compiler's context traits
(`Requirement` in `capabilities.rs`): `Transaction`, `ObserveWorld`, `ReadCell` or `Read`.
`TraitDecl::supplied_by` names where a trait's instance comes from: a `with begin():` block for
`Transaction`, the run for `ObserveWorld` and `ReadCell`, the scope binding the variable for
`Read`, and instance search for every other trait. `Read` and `ReadCell` take a term parameter, the
variable whose history the read stands in (`TraitDecl::term_params`, `TraitRequirement::terms`). A
context trait is over no types.

A top over one run's state, `WriteCell(inv::*)`, is an `Every` whose `owner` is that run. Lowering
writes the owner as the qualifier it is spelled through, or `Owner::Module` for `Module::*` in a
Module type's entry, which instantiating the type for a parameter turns into the parameter's
qualifier. Creating a run of the module (`resolve_owners` in `lower/modules/link.rs`) replaces each
qualifier by the home of the run it reaches, a run the module declares or the argument a
Module-typed parameter takes; one with no argument, a parameter of the module being checked on its
own, stays a qualifier and holds only itself. A run's top holds `ReadCell(𝑥)` and `WriteCell(𝑥)` for
each 𝑥 whose home is the run or a run below it (`RunPath::is_within`). A module's interface writes
its own state, a private variable or one of a run it declares, as `Module::*`
(`own_state_as_module`). The export projection maps the contributions in a type's clauses and
in a scheme's containment premises. Quantified capability identities, bounds, and flow filters
retain their operands.

Generalization propagates fixed contributions through the same graph used to infer clause
parameters. A component with one provided position and fixed sources can become an ordinary
clause. A definition's bound at a terminal output becomes a check on that clause when the output
and allowance have the same contributions in each bounded direction. A fixed allowance subsumes
a clause parameter whose bound, after exclusions, admits only capabilities it lists. Several
provided positions can use ordinary fixed clauses when all incoming flows in each direction
lead back to private sources or written empty bounds. An exposed source or an ungrounded flow
cycle can still relate a use's contributions. A held expression's inferred type can write its
clause directly when its accepted and provided ports have the same fixed contributions.
Internal bounds and filters whose
decisions depend on the use remain in the scheme. Closing the run fixes the sets captured from
surrounding bindings. The same reduction turns their fixed contributions into ordinary clauses.

A closed empty input can use its written clause at every occurrence of the same accepted and
provided pair. A reference to either variable on its own still observes the underlying constraint.
An open position in the result can retain its own `_` when its input contributes only to that
position. A parameter used by two positions requires a direction in which a use supplies it.
A polymorphic annotation uses the variance of its positions to collect clause parameters. The
annotation's result reads each parameter. The initializer's result cannot supply it.

An exact clause can still await argument evidence when its accepting port supplies an inferred
effect parameter. A known empty argument supplies evidence too. When checking whether a catch
can receive a raise from an unresolved input, inference follows the declared set's generating
edges and checks its parameters' fixed bounds and occurrence exclusions. A rigid clause and an
associated effect supplied by trait evidence do not acquire a new open callback input.

### Capability variables

A `CapabilityVar` holds **capabilities**, **edges** and **upper bounds**, and stands in the
telescope of the walk where it is minted, as an `InferVar` does. A capability is one requirement or
effect. A capability also records the node where it entered its variable (`LocatedCapability::at`),
which equality and ordering leave out. An edge from 𝑢 into 𝑣 says that what 𝑢 holds, through the
edge's filter, 𝑣 holds too. An edge standing for a node, a call, a statement or an argument, stamps
that node on each capability crossing it (`Filter::at`). `CapabilityVar::resolved` is the fixpoint
over the edges reaching a variable. A resolution caches its answer for every variable it reached,
each of which it computed whole, and a later one stops at a variable resolved since the last
recorded fact, taking its cached answer as what it passes on; resolving each node of a long
statement spine then walks the spine once. Each capability crosses each edge once: a variable
passes on only the capabilities that reached it since it last passed. The walk takes the edge
activation conditions (`Filter::holds`) as fixed for its duration; debug builds check that their
answers do not change.

Emission keeps a stack of frames, one for the module's top level and one for each function body
under emission (`InferCtx::capability_frames`), each holding the telescope its function stands in,
and gives each node that anything reaches its own capability variable ("Capabilities on every
expression" below). A function's capabilities are its body's, through an edge from the body's
variable into the variable of the function's type. Capabilities are recorded on the node that does
them:

| Node | Capability |
| --- | --- |
| `MutWrite` of 𝑥 | `Write(𝑥)`, or `WriteCell(𝑥)` and the transaction of 𝑥's realm when 𝑥 is transactional |
| `Feed` or `Define` into 𝑓 | `Append(𝑓)`, or `AffectWorld` when a sink binds 𝑓: lowering marks its `Defer` (`lower::SINK_BINDING`), and `InferCtx::declare_feed` records the mark with the binding |
| `Begin` | `RunTransaction`. Its body's frame discharges the transaction of the block's realm |
| `Source` | `ObserveWorld` |
| `Reading` | `ObserveWorld` |
| the declaration of a root cell 𝑥, which a module's top level holds (`InferCtx::bind_capability_name`) | `WriteCell(𝑥)` |
| an exported function appending to the private feed 𝑓 no sink binds | `Append(𝑓)` |
| a value read of a root cell 𝑥 | `ReadCell(𝑥)` and the transaction of 𝑥's realm |
| a value read of an induction variable 𝑥 | `Read(𝑥)` |
| a call borrowing `&𝑎` of a `Mut` 𝑎 | `Read(𝑎)` and `Write(𝑎)`, or `ReadCell(𝑎)` and `WriteCell(𝑎)` when 𝑎 is transactional |
| a call borrowing `&𝑎` of a feed 𝑎 | `Append(𝑎)`, or `AffectWorld` when a sink binds 𝑎 |
| `Raise` of a value of type 𝐸 | `Raise(𝐸)`, identified by the `Raise` node and an instance each use's copy renews (`Raised`) |

A value read is a mention whose place becomes its value, in a position that reads it
(`Typing::subexpr_reading`). A `let` passes the read on to its body, so it reaches the mention at
the tail, which records it while it is under emission. A mention borrowed with `&`, or passed to
`await_final`, stays a place and reads nothing.

**A scope ends the history of each variable it binds.** On every edge, a capability naming a
variable enters the receiving variable only when that variable's telescope binds the variable it
names (`CapabilityVar::in_scope`). A function type's variable is minted outside the function and its
body's variables inside it, so what names a variable the body binds, its parameters included, stays
out of the function's type. A node's variable is minted at the node, so a `MutDecl` or `let` node's
variable does not hold what names its own binder. The root scope binds each run-owned variable, a
public feed or a declared root cell, before emission mints anything
(`InferCtx::enter_run_owned`): it is in every telescope, and no scope ends its history. A copy of a
capability variable stands where a copy of an `InferVar` minted beside it does
(`FreshenCache::copied_telescope`). A borrowed parameter is an ordinary binder of its function: its
function's type does not name it, a function nested in the body does, and the call records the
capability for the place it lends (`emit::borrowed_arguments`). A `MutDecl` binder is declared, not
a parameter (`Typing::declare_mutable`). What a read, a write or a written clause records of a
variable is read off its binding while its binder's code is emitted (`InferCtx::places`).
`InferCtx::record_capability` records `ReadCell(𝑥)` or `WriteCell(𝑥)` for a cell
(`InferCtx::of_family`). A cell belongs to its run, so the capabilities outlive their lexical
scope. A `Mut(V)` parameter records `Read(𝑥)` or `Write(𝑥)`. Lowering
refuses a cell declared in a function body, so every declared transactional binder
is bound at the module's top level. A written `Read(𝑥)` or `Write(𝑥)` naming a root
cell is refused (`InferError::ClauseNamesNoVariable`).

**A capability names the place variable it acts on.** A place never travels: a binding, a
product or a projection of one reads its value, and a function reaches a caller's place only
through a parameter that borrows it. So a capability naming a `Mut` or a feed names its
declaration or a borrowed parameter, and a call lending `&out` to a parameter that appends records
`Append(out)` for the place it lends (`emit::borrowed_arguments`).
Both a loan and a capability read the place's storage class from its binding. When a
specialization captures a root cell, the binding still names its transaction domain.
The loan gets a fresh domain for the content it lends.

A `Begin` node drops the transaction requirement matching its realm from what its body does.
A capability naming no variable passes
every edge's scope. `Read(𝑥)` is scoped as `Write(𝑥)` is: inside the scope binding 𝑥, every call
has a position in its history.

**A call relates the callee's capabilities to the caller's.** A lookup imposes a data kind
and contributes no capabilities. A data function runs where its collection is built.
For a call, `InferCtx::apply` puts a capability variable on the expected function type and an
edge from it into the call's node. An inferred compute function shares its latent capability
variable across its calls at the callee's level and scope. Each call's node has the caller's
scope and its own flow. The
`Fun`/`Fun` arm of `constrain_go` relates capabilities covariantly: an edge from the left side's
provided variable into the right side's accepted variable, stamped with the value's node, or the
left side's known capabilities recorded on the right side's accepted variable. An inferred
function type uses the same variable at both positions. A known set is a type the compiler built or materialized,
and on the right it bounds nothing.

**A collection runs where it is built.** A lambda, a `Compose` chain or a `Cast` whose kind is data
denotes a collection, and its body runs where the collection is built, so its capabilities flow into
its own node as a call's do (`InferCtx::settle_by_kind`). One whose kind is still a variable gets
the edge with a condition, `Filter::when_data`, which holds once the kind resolves to data. A
compute function's capabilities stay in its type. A chain's and a cast's capabilities are the union
of their parts' (`Typing::composed_capabilities`). The kind is the lowering stamp where the node
carries one, as `emit_node` applies it.

### Written clauses

Written and inferred function types carry the items of their clauses in `Repr::Clause`.
Each clause records which directions are open. A function type written without a clause has
an empty set and both directions are exact. Lowering also records the source span
(`lower/clauses.rs`). The span identifies an annotation for checking and locates its
diagnostics. Type equality compares the clause's items and form.
`normalize_annotation` gives a written type an accepted variable and a provided variable
(`Capabilities::split`, `InferCtx::normalize_capabilities`). The provided variable holds the
written declaration; the accepted variable collects what reaches the type from actual values.
Each exact clause checks that the accepted set is a subset of the declaration. Each open clause
has a flow from accepted to provided in its direction. A type with both directions open uses
one variable. The subset check names a fixed set or a capability variable supplying the
declaration (`Upper`).

A subtype comparison also constrains the kinds of its endpoints. Those
identity incidences do not count as independent observations when projecting
a type bound that the use will elaborate again. A copied kind shares its
declaration with the original when both directions compare their ranges
under the same telescope and witness names. A one-way copy keeps its own
declaration. The retained substitution frames keep the local binder domains
they read, including the dependencies of those domains. A private common upper
kind with no independent range or binder observation can take universal witness ranges if the retained boundary already agrees on
kind and arity. This also satisfies framed incoming comparisons. The same
component reduction runs after type and premise reductions remove observations.
An otherwise unobserved kind on an unscoped trait operand is allocated with the
parameter when it is used. A private domain of an arbitrary collection keeps the
written `_ |=> V` form. Elaborating it creates the domain and the collection kind together.
Under a named key it creates a domain family at that key. Generalization checks that
the family is applied at the binders the hole would inherit and has the same
witness scope. A single-read slot with an already default kind uses this same
projection at its exact scoped indices. The plain view of a collection uses its own `Keys` projection,
so an independently inferred result bound can be carried by the collection's
arbitrary data-function shape. The same projection applies to an unscoped associated
type bound and a family's declared bound on each value.
A value-quantified bound can require one shared domain across all its values, so
it keeps the domain parameter. An ordinary trait operand can
likewise use its sole lower type when the discarded parameter has no other
observation. Replaying the requirement creates the watched upper type.
If the lower type also supplies the watched type's kind, generalization can
remove its private kind views together. Those views must have one binder
owner, with no independent type read, pin, witness name, or range.
For two families applied to the same typed indices throughout the comparison,
the two kind bounds may use the corresponding names of their declarations.
An associated type's declared bound supplies the same private type and kind
parameters and capability premises when the requirement is used. Generalization
can omit them when the bound and its premises match the declaration and account
for every read of those parameters.
A retained type-only requirement can also prove the same judgment under additional
value binders. Generalization compares the typed binders and the judgment under their
correspondence, then removes an inferred duplicate with no independent proof reader.
When the trait's operands are independent of a value quantifier, the call can
supply the same associated type at every value in that scope. A family can
take this lower bound if all its other occurrences accept the narrower type.
The same variance proof narrows quantified domains when a parameter can take its
sole lower bound. Every read must have a known variance, including a variable's
typed references in family arguments, predicates and result refinements. The
pointwise definition is applied to the affected argument types and their
instantiated formal domains. A variable checked at a wider type must still
accept its binder's domain after substitution, in each scope that reads its held
term. An inferred private trait operand can use the same lower witness if this
accounts for all of its reads. A fixed trait instance with no remaining proof
reader supplies its associated type as an ordinary bound, including the same
primitive result refinement computed during instance selection. A structural
witness may read its declared value indices when its pointwise bound covers the
whole family.
The witness can come later in the original scheme. Prospective definitions and
existing declarations share one dependency order. A definition cannot read a
declaration in its own cycle.
The member's declared annotation also supplies a comparison with the same
independent holes and function kind.
When checking a written requirement, the compiler gives its member the trait's
bound. In the exported scheme a retained requirement already supplies that
bound. The extra declaration leaves the scheme when both forms reduce to the
same bound and the rest of the scheme reads none of its private parameters.

At a scheme's use, clause declarations allocate a variable per parameter. The call checks
its type with those variables in scope. A callback argument supplies a named parameter in
its clause, and the result clause reads the same parameter. Function types in ordinary
subtype bounds provide clause positions too. A lower endpoint provides a type; an upper
endpoint receives one. The use normalizes their clauses before emitting the subtype check.
An unconditional comparison under a value quantifier exposes the same clause positions
when any extra binders in the capability variables' scope are known to bind values.
A binder that might supply another storage root keeps the comparison in its original scope.
A clause at several positions of the same variance uses one parameter when all its ports'
occurrences belong to those positions. An additional observation keeps the native premise.

Generalization expresses a capability flow component as clauses when each observed set is a
union of the sets admitted at input positions. Each unrestricted input direction supplies one
clause parameter. An exact empty bound supplies the empty set. An input's provided set must
equal its admitted set. A scope on the path must admit every item admitted at the input.
A value can still select an entry. Each contribution carries its arguments through the
same key substitution as an access to that entry. The scheme retains a component with an
additional observation or a premise outside this reduction.

An input checked against an independently determined clause parameter needs its own
parameter. For example, a callback that supplies `E` and a second callback checked against
`E` give `F <: E` for the second callback. Feeding both into `E` would let the second widen
its own limit. The comparison reads the whole set, so `F` has no argument index. Clause
reduction and checking both use `ClauseParam::includes` to follow stated bounds and
check the arguments, exclusions and catches of each occurrence.

A handler around a callback at `x` checks `E(x) <: CatchableBy(Int)`. The escaping effects
on the handled path are `E(x) except Raise(Int)`. Both use the arguments of the contribution
that entered the handler. An unhandled call at the same key contributes all of `E(x)` and
leaves the check in place. A call at a local value whose key cannot be named outside
the function gives `E(_)` in both the bound and the escaping effects.

A stated `Raise(𝑇)` bounds by subtyping, since `Raise` is covariant. A subset check
admits `Raise(𝑆)` where 𝑆 is below a 𝑇 in the allowed set (`Upper::admits`).
What meets a bound stating a known set relates its type operands to the bound's
([Capabilities cross levels by push](#capabilities-cross-levels-by-push)), so a variable in 𝑆 is
bounded by 𝑇 as the exception arrives, and the check reads the types once inference is done.
An exact declared direction is defined by the union of its generating premises
(`CapabilityPremise::Defined`). The actual set of a source variable is not its upper bound.

The typed consequence of a subset check is a subtype relation where the allowed expression
has one possible raised type for an unconditional contribution (`capabilities::admission`).
The admissible alternatives come from the explicit literal sets, defined unions, and upper
bounds on their sources. For example, a parameter bounded by `Effect except Raise(*)` supplies
no exception alternative; the declared `Raise(𝑇)` beside it remains a typed target. An
unbounded parameter, or a parameter with an upper bound admitting arbitrary raised types,
keeps the alternative open. An empty current lower set does not prove that it cannot raise.
A filter that might remove the actual contribution does not entail a subtype edge. When the
allowed expression does not prove a unique target, the subset premise remains. Its final
check does not select an alternative by constraining unresolved exception types.

The scheme's instantiation emits its definitions and subset premises before checking their
typed consequences. `uniquify` resolves the
variables a clause names in the scope the clause is written in, and
`Typing::check_written` refuses one that names no variable of the kind its item takes
(`InferError::ClauseNamesNoVariable`). The Check mode reads no capabilities, and normalizes a
written clause to none.

A `def`'s clauses ride a stamp on the lambda whose body is the `def`'s body, the innermost of its
parameters' chain (`lower/functions.rs`, `stamp_clauses`). `Typing::function_body` records the
items on the body's variable, and a clause under `only` or `nothing` bounds it. The stamp states
nothing as an annotation (`Written::of_def`), so the bound is checked once.

**Declared parameters.** A type parameter bounded by `Effect` or `Context`, `E <: Effect`, stands
for a clause (`LoweringContext::clause_params`), and a clause naming it carries it
(`CapabilitySet::params`). Opening the definition's `Poly` gives it a capability variable holding a
capability that names it rigidly (`Capability::Param`), as an opened type parameter stands for
itself (`InferCtx::open_poly`). A written clause naming the parameter has a flow from the
parameter to its provided variable. At an input position the accepted variable also flows into
the parameter, less the items the written type lists beside it (`Filter::stated`). In
`h: Int => Int causes E, RunTransaction`, `E` stands for the part of what an actual `h` causes
besides `RunTransaction`. An output position reads the parameter but does not infer its
capabilities from the output. A `def`'s declared parameter flows into the body's variable.
An exact clause naming a parameter checks inclusion in its declaration variable rather than
dropping the limit at instantiation. A scheme retains these flows and subset checks as premises;
each use instantiates the premises with its parameter values.


**Tops.** A written clause's `Effect` or `Context`, and a family's top such as `Write(*)`, is an
`Capability::Every`: its direction, its `Family` or none, and what its `except` takes away. A
`CapabilitySet` holds them in `tops`. `CapabilitySet::normalized` drops a top another holds, and
stops taking away from a top what the set holds otherwise, so a union of `Effect except Write(*)`
and `Write(*)` is `Effect`; `Every::meet` and `Every::join` keep intersections and unions exact. A
top is recorded like any other capability. An edge discharging a requirement passes a top less it
(`Filter::pass`), a clause's `except` takes its capabilities out of the edges from its clause
variables (`Filter::except`), and an upper bound holding a top admits what the top holds
(`Every::holds`, `capabilities::taken_away`). A clause variable carries what its clause, or its own
`except` in parentheses, takes from it (`ClauseParam::except`), and an edge's `except` adds to it as
it crosses, so a contract prints `E except X`. A top holds a clause variable only where the
variable's bound and its `except` take away all the top does; a written clause bounds a use's copy
of a variable by the top less its `except` (`bound_written`, `copy_var`). A variable
or a top taking away other than what the rest of its clause shares prints in parentheses
(`capabilities::clauses`). A top holding writes or reads names every mutable variable, and one
holding appends every feed (`Every::names_mutable_variables`, `Every::names_feeds`), so a function
whose type holds one leaves no body that declares what it names (`CapabilityFrame::declares`) and is
no public member of a module whose top level binds one. A top holding writes or exceptions orders a
loop running it, and one holding `Raise(*)` raises every type, so a `try` around it is refused
(`InferError::ExceptAroundEveryRaise`, `Every::raises_anything`). A clause variable's bound, and an
associated effect type's, may take capabilities away (`TypeParam::clause_except`): opening the
parameter, or an instance's variable for the associated type, bounds it by `Effect` or `Context`
less them, which each use's copy keeps (`Blame::Bound`).

An exception exclusion removes the raises it covers. A catch edge also checks each raise on
its input. The first handler that overlaps that exception's type must cover it
(`partly_caught`). A path that bypasses the handler contributes to the result independently
of this check.

`CatchableBy` records that check as a capability premise. The same premise comes from a
written bound and from reducing a handler's input to an effect parameter or an application
of an effect family. The declaration checks each argument against the family's domain.
An assumption covers an application when the effect it names includes that application
(`ClauseParam::includes`). At a call, `instantiate_effect_read` supplies the input to
a catch or ordering check at the actual arguments.

**Upper bounds are checked after type demands have been delivered.** Definite raises constrain
types before the trait requirement sweep. An associated effect with no selected evidence stays
pending until the sweep and deferred operand delivery have run. Then it takes the effect of the
selected evidence, or includes every candidate still possible. Catch and upper-bound checks read
the resulting capabilities. The first capability beyond a bound is reported where it entered:
the statement recording it, or the call or argument an edge carried it through. The clause or the
written type is the secondary label (`InferError::CapabilityBeyondClause`,
`InferError::CapabilityNotStated`). Instantiation emits a scheme's subset premises with its variables, so each use checks what its
own arguments add. A `def` whose `requires` clause is bounded is also
checked against the trait requirements its scheme reaches beyond those it writes
(`InferCtx::requirements_beyond_clauses`).

**Subset checks do not change what propagates.** A written type provides the declared
capabilities rather than what exceeds its declaration. The accepted variable retains the actual
capabilities and is the subject of the subset check. An exact clause passes contributions
through its parameter relations. A top that admits transactions also passes the actual
transaction requirement it covers (`Filter::supplied_through`). For example,
`Transaction(*)` admits a callback requiring `Transaction(Audit)`. Calling it inside
`with begin(Billing)` must still compare `Audit` with `Billing`. The declared top stays
in the type. Generalization can remove the edge when the top recreates it at each use.
A subset check on an inferred variable, such as a `def`'s
`only` clause, does not define a separate provided type; it checks the inferred value. Other
bounds, including clause parameter bounds and transaction bounds, likewise check the variables
they constrain.

**A hole that a bounded clause reaches takes its bound.** A written type whose clause ends in `_`
marks its provided variable and records its accepted variable and open directions
(`CapabilityVar::mark_hole`). Once a `def`'s body is emitted, a marked variable reaching a
bounded clause receives a subset check on its accepted variable for the corresponding open
direction, blamed at the written type. Its provided variable receives the enclosing declaration
together with the requirements every path from it discharges
(`CapabilityVar::bound_holes_reaching`). The edge from accepted to provided holds while the
direction is open. Once the bound supplies the provided set, the accepted set is used only
for the subset check. In `def p(f: (Int => Int causes _), x: Int) causes nothing` a call inside
`p` sees `f`'s empty provided effect set. Passing a function that appends fails the subset
check at the call to `p`.
Each edge restates the bound in its source scope. A projected bound follows a named call argument
back to its formal key when the edge supplies that correspondence. An exact callback clause can
state a projected contract that the reverse correspondence cannot recover.

### Trait calls

A trait's signature carries its clauses as a written function type's (`Signature::capabilities`),
and a call of the trait's function takes them (`emit_trait_fn`). An instance's function is stamped
with its signature's clauses as a `def` under `only` would be (`signature_bound` in
`lower/traits.rs`), with the signature as the secondary label of a body that exceeds them. An
associated type bounded by `Effect` or `Context`, `Writes <: Effect`, is a clause parameter of the
trait (`TraitDecl::effect_assocs`). Each instance has its own parameter for it
(`TraitInstance::effect_assocs`), on whose variable, minted once at the top level, the instance's
functions' bodies collect (`Written::of_instance`). A requirement `t: Take(T)` gives the definition
a member parameter for it, `t::Writes` (`TraitRequirement::effect_assoc`), which opens rigidly as a
declared parameter does. The parameter scope (`ParameterScope`) maps declared type and clause
parameters to their values while their declaration is open. It retains a rigid clause's variable
by its opened parameter identity for use after the declaration closes. Re-emission shares those
identities with the run whose schemes it reads. A call stands a fresh variable for the trait's
parameter, and a use of a
definition requiring the trait links its copy of the member's; each is linked through the obligation
the call or the use mints (`InferCtx::link_effect`): to the variable of the instance the obligation
selects, or to the member of the requirement in scope that answers it. Selection of a concrete
instance with no remaining premises gives a direct flow from that instance's effect variable.
The scheme retains the trait judgment if a term or another effect still reads its proof.
A link the obligation has not
decided is settled when the definition minting it generalizes, before any use copies its variables
(`InferCtx::settle_effect_links_since`). One whose obligation the scheme carries, a requirement
inference adds, is left to the uses instead: its variable is the requirement's member, which the
scheme states as `r::Writes` (`TraitObligation::effects`), and each use links its copy of the
variable through its copy of the obligation, as it links a written requirement's member. The rest
are settled once emission is complete, before the bounds are checked
(`InferCtx::settle_effect_links`): an obligation still undecided then holds what every instance and
requirement still answering it does. A parameter variable with no rigid capability leaves its part
of a bound open: it is what flows there.

### Checks that read a body's capabilities

A `with begin():` body collects on a variable of its own (`Typing::transaction_body`), bounded by an
upper bound that forbids `RunTransaction` (`Upper::forbidden`, `Blame::NestedTransaction`), so a
commit reaching it, directly or through a call, is a nested transaction, reported with the block as
a secondary label. The bound is copied at each instantiation, and the copy notes the use
(`CapabilityVar::note_use`), so a call through a polymorphic definition's parameter is refused at
each use that passes a committing function, with the call inside the definition as a secondary
label. Each function body's result is noted with the value it returns (`Typing::note_result`), and a
function in its type requiring or causing a capability naming a variable outside the telescope the
function stands in is refused at that value, with the function as a secondary label (`InferCtx::escaping_results`,
`InferError::EscapesItsVariable`): it would outlive the variable. Each write or append notes the
target and the value handed to it (`Typing::note_handed_out`). The value's type, read through the
lower bounds of the inference variables in it, may hold no function causing a write or an append,
since no place is inside a place (`InferError::HandsOutAWriter`). It may hold no function with a
capability naming a variable that the telescope inside the target's binder does not hold
(`InferError::HandsOutItsVariable`). The check reads the value's
type, since the target's capability variables are minted outside the scopes the check is about and
so hold nothing naming their variables. That telescope is the root's
for the run's state, which binds only run-owned variables, and the one the function stands in for a
`Mut` or `Feed` parameter. A `Transaction` the top level requires is supplied by nothing, since only a block's
body supplies one, so each read or write of a root cell that no block encloses,
directly or through a call, is refused at the node it entered the top level at
(`InferError::TransactionOutsideBlock`). A top the top level requires is refused there when it
holds a transaction: one holding the default realm's as a requirement of it is, and one holding
only other realms', as `Context except Transaction` does, by naming the top
(`InferError::TopTransactionOutsideBlock`). A block whose body causes nothing does nothing, and is
refused as an inert statement is (`InferCtx::does_nothing`, `InferError::EmptyTransaction`); a
statement inside such a block is not reported again.

**Statements.** An expression statement a program writes before its block's last statement gets a
capability variable of its own around its expression's, which keeps every capability, the enclosing
function's own variables' included, as every node's does (`Typing::statement`; lowering labels each
one `lower::EXPRESSION_STATEMENT`, which `lower::marked_nodes` reads). A parameter's capability is
bound by its function: it reaches the statement's variable and no type of that function. A
statement whose variable causes nothing is inert (`InferError::InertStatement`), unless it reaches
an open input that only each use supplies (`CapabilityVar::supplied_only_by_uses`,
`InferCtx::does_nothing`). An open input (`CapabilityVar::open_input`) is what calling a function
no value of the definition flows into causes, such as a parameter's (`Typing::apply`), and what a
written clause ending in `_` leaves to each use (`InferCtx::normalize_capabilities`). Each use
supplies it only while nothing flows into it, nothing is recorded on it, and no upper bound closes
its effects: a clause bounding a `_` has the hole hold what the bound admits. In
`def p(f: (Int => Int causes _), x: Int)`, a statement `f(x)` is kept, and under `causes nothing`
it is inert. Inference returns the inert statements, and the compile reports them only where
inference reports no error: an argument lent wrongly, which inference refuses, is the more precise
diagnosis. The last statement of a block ending a function body is the function's value, which
lowering builds as a statement: where its type is not `unit`, inference refuses it as not compiled
rather than inert (`values_ending_function_blocks`).

**Public members.** Every function nested in a public member's type is checked, including functions
in products and returned functions. Its capabilities naming an induction variable the top level
binds are an error at its `let` (`InferError::VariablePastItsScope`). An append to a
private feed instead joins the top level's capabilities, since other modules append to the feed
through the function (`InferCtx::exported_capabilities`).

### Ordered loops

A loop records `OrderableIfRequiredBy(𝑃, 𝐸)` in its enclosing function's requirements
([Conditional ordering requirements](../../../docs/chl-spec.md#conditional-ordering-requirements)).
`𝑃` is the source's position type. `𝐸` collects the body's capabilities after excluding writes to
variables declared in the iteration and exceptions caught in the body. The requirement keeps its
own capability variable, independently of the capabilities an enclosing scope discharges. An inner
loop's source evaluates in the outer body, before the inner body's frame opens. A collection
whose domain already has a comparison proof needs no conditional requirement.
A dense range offers its `UInt` base to instance matching, and a keyed collection uses the
order of its key bound.

Emission relates a statement loop's source to a data-function bound whose domain is the loop
position type. Generalization projects that source into the scheme's scope. When the function
has no witnesses, its domain gives the positions directly, under the indices the domain reads.
An unresolved order premise over an abstract source binds a value `c` of the projected type
and reads `Keys(c)`. The family holds the source's witness scope in its binder domain and binds the outer
indices that determine that domain. When the domain is a scoped trait member, the written
ordering condition appears inside the `forall` that supplies the member.

When a structural input and the range of the ordering condition use the same key type and
witness kind, a bounded parameter can name both occurrences. For example, the input `_ ⤇ Int`
becomes `𝐶` with bound `𝐶 <: _ ⤇ Int`. The ordering condition ranges over `𝑐: 𝐶` and names
`Keys(𝑐)`. Two independent holes would let the condition range over a different collection.
The reduction applies only when the ordinary function-hole projection can eliminate the original
key parameter and witness kind from the bound. A result or another premise that reads either
one keeps the shared type explicit.

`capabilities::Requirement` carries the conditional requirement's type and clause operands. Each
instantiation copies both through the same `FreshenCache` as the function type, including its
written upper bounds. The position variables retain their telescopes, and the requirement retains
the trait assumptions available where it is used. A statement's frame passes the requirement
outward even when its writes or exceptions stop at a surrounding scope.

A function accepting `𝐶` can use a function accepting `𝛼` when `𝐶 <: 𝛼`. The latter's
ordering condition ranges over `𝛼`. While bounds arrive, the solver cannot conclude that a
condition on `𝐶` covers that range. A later argument could widen `𝛼`. At the final check of
capability bounds, `Upper::admits_at_solution` reads the chosen domain. If it is `𝐶`, the
condition on `𝐶` covers it, provided the stated effects cover the required effects.

The condition reads provided effects; it cannot supply callback evidence. The same flow
reduction that writes a function's clause can write the condition's fixed effects and reads of
clause parameters. Instantiation restores those reads through ordinary capability edges.
A step that needs the abstract proof's decision remains a solver premise.

A requirement whose capabilities exclude ordering is discharged. Otherwise `check_loop_orders` uses
the ordinary trait solver to require `Orderable(𝑃, 𝑃)`. An orderable position type also discharges a
requirement whose capabilities remain abstract. An abstract condition that cannot be discharged
stays in the inferred contract; a fully written contract must retain it. A keyed collection's
positions are ordered by the key bound of its source's witness, and an index ranging over
`UIntRanges` has `UInt`'s order. A comparison that reads the fields of a product can
wait for their types. A variant already lacks an order whatever its payload types are.
For example, a concatenation supplies variant positions even when both inputs are
abstract. A refusal names the effect and source at the loop or at the call that supplies
those positions.

Generalization can discharge a generated ordering requirement before inventorying its operands.
It checks the sources of causes, including sources on edges whose filters may activate at a use.
A clause that excludes both the write and raise families needs no types to prove this.
An open input, pending trait effect, or source writable through the scheme's types can keep
the requirement in the scheme. The definition's own ordering check still reads its original
requirement.

An ordered loop whose key types cannot yet be proved orderable places the ordinary `Orderable`
obligation during emission unless a bounded `requires` clause already demands an order for those
keys. A fixed condition in that clause supplies the same judgment. Concrete witnesses still
undergo the definition's order check, and callers check the written condition. A write to a
variable local to the function can decide the condition of an inferred ordering premise. That
write supplies the fixed `Write(*)` operand while the function's effects discharge the local
write. Key projection replaces the key family in trait operands as well as in the types of
quantified values. Requirement minimization removes an unused trait proof when a fixed ordering
premise covers the same keys. A condition on every collection of a given type also covers a
trait premise that quantifies additional values alongside that collection.
The body's capabilities determine the loop's ordering flag. An
ordering premise whose positions and effects do not read a quantified value can leave that scope
when its domain has a known inhabitant. A possibly empty domain still guards the premise.

A collection input with an unresolved structural key type projects the collection's witnesses
through the input value. Once equality reduction exposes the exact key projection, the scheme
can share an ordering premise over the input's type with the ordinary trait requirement. The
reducer checks that both premises require order on the same keys before dropping the trait proof.


### Exceptions

An inferred function can handle exceptions raised by its callback. The capability graph
already records each ordered list of catch types on the edge leaving the protected body.
When naming a callback's effect parameter, generalization follows the edges from the function's
result back to its inputs. Between the parameter and the result it retains the handlers in
order and any path bypassing them. A raise introduced in a handler has its own source.
At a use, the parameter and the result are linked through fresh capability variables for
these handlers. The ordinary catch check therefore sees the actual raised type even when
another path also lets it escape. The printed effect clause can exclude a caught type when
every path from the parameter handles it. An intermediate written effect bound, an additional
subtraction or an unresolved function kind on such a path still needs its own scheme constraint.
Generalization declines a catch relation that also depends on one of these guards.
A fixed exception can cross this reduction when its type and the handler types are independent
of a use and the catch decides whether it passes or is covered. A partial match retains the check.

**A `try` catches by type.** A `try` body collects on a frame of its own, and the edge out of it
stops each `Raise(𝑆)` whose 𝑆 resolves to a subtype of a type a clause catches
(`capabilities::Catch`). The first clause whose type does not exclude 𝑆 must cover it
(`capabilities::sent`). Each edge out of a `try` body is registered with the variable collecting the
body's capabilities, a use's copy included, and once the types settle `capabilities::partly_caught`
reports a clause taking part of an 𝑆 (`InferError::ExceptTakesPart`). Every type may be raised; a
type holding a function that is not a collection, which an exception's outcome cannot carry yet, is
refused at the `raise`, in an `except` and in a clause as not compiled yet
(`InferError::ExceptionHoldsAFunction`). The edge reads the type each time it is crossed, so an
exception reaching the body through a function a use of the definition is passed is decided as one
raised in it is. A type still open lets the exception through, and `InferCtx::settle_catches`, once
emission is done, marks the types settled and refuses a clause that catches nothing
(`InferError::ExceptCatchesNothing`). From then on a type still holding a variable, which
generalizes into a type parameter, is decided as one: it overlaps every type, and only itself covers
it (`Raised::decided_type`, `covers`). A `try` whose body reaches a call of a function no value of
the definition flows into, such as an unannotated parameter's, raises what each use passes, so none
of its clauses is refused at the definition: `Typing::apply` marks the variable of a call whose
callee receives no value an open input (`CapabilityVar::open_input`), and the check skips a `try`
reaching an open input that only each use supplies (`CapabilityVar::supplied_only_by_uses`). Each
use of a polymorphic definition copies its `Raise` capabilities at its own instance of the types
(`Raised::instantiated`). The instance is the use's: every copy made for one use, its
instantiation's and its specialization clone's, is one exception, and two uses are two. An
exception carries which copy it is, each use it was copied for in order (`ExceptionInstance`), so
the copies one use makes agree without a table relating them.

### Polymorphism and materialization

**Levels.** A capability variable is minted at the emission level. `type_level` counts it as it
counts every solver variable, including those in known capability payloads, so a definition whose
type holds a capability variable above the binding level generalizes (`should_generalize`), as one
holding a type variable there does. A type
becoming a bound of a variable at a shallower level gives each capability variable above that level
a proxy there (`proxy_of`). A positive proxy holds what flows into the original, a
negative one flows into the original, and an invariant position does both. A negative proxy of an
open input is an open input (`CapabilityVar::open_input`): what each use supplies to the original,
it supplies to the proxy. A monomorphic binding lowers its capability variables with its other
variables (`lower_levels`). Instantiation copies a capability variable above the scheme's cutoff
with its capabilities, its upper bounds and the edges it stores (`copy_var`), so two uses of one
polymorphic function collect their capabilities apart, and a proxy below the cutoff collects both.
`copy_level` counts a function type's capability variable, so a type whose only quantified part
is its capabilities is copied rather than shared. Bound levels exclude held term annotations
and run-global proofs, while copy levels include them. Raised types extrude with their polarity;
requirement arguments, exclusions and catch types are invariant. The types on transaction requirements are
instantiated through the same freshening cache as the function type. Settlement resolves these types
and invalidates cached capability resolutions, including the result of filtering a requirement
against the block that supplies it.

**A clone takes its use's capabilities.** A clone's capability variables are its use's copies, and
uses whose functions resolve to different capabilities get separate clones ([Capabilities on every
expression](#capabilities-on-every-expression)), so a specialization pin relates none
(`ConstrainCache::without_capabilities`). A pin still adds the clone's function type as a bound of
the use's variables, whose capabilities then meet the use's at an input. Nothing after
specialization reads an effect off a materialized type.

**Materialization.** Compaction resolves each function position's capabilities
(`CompactFun::capabilities`). A merge takes the union at a positive position and the intersection at
a negative one, except for the capability variables at a negative one, which it keeps all of: each
is one call's expectation of the function value there. Coalesce writes the set into a compute
function's type as `Known`.

**Rendering a capability variable.** Compaction records which variable belongs to each
function position. At an output it also records the variables flowing into that position.
A variable above the cutoff that occurs at both an input and an output relates their clauses.
Its requirements have a parameter `R <: Context` and its effects have a parameter `E <: Effect`
where no bound closes that direction. The variables standing together at one input share a
name. For example, `def twice(f, x): f(f(x))` calls `f` twice, and both calls cause what `f` does.

A result can depend on several callbacks in the same direction. For two input callbacks with
effects `E` and `F`, invoking both produces `causes E, F`. Each input contributes its effects
to the result. The union cannot determine either input separately. A bound on `E` therefore
checks the first callback, while an upper bound on the result checks the effects of both.

A written function type retains its limits at any depth. The variable at that position supplies
the upper bound of each clause, including a bound inferred for a written `_`. A hole stays open
where no bound or quantified relation determines it. Thus `def ignore(f: (Int => Int causes
nothing)): 7` accepts a pure callback. Changing `nothing` to `_` also admits a raising
callback. The interface prints the distinction and instantiating the scheme enforces it.

#### Capabilities cross levels by push

A negative capability proxy is an input of its original. It inherits the input declaration and
reads later changes to that declaration. Its own incoming capabilities determine whether the
input remains open. A freshening carries the relation only when it copies both variables.


A capability edge is stored as an inference variable's bound is (`relate`), and a variable names no
variable deeper than itself. An edge into a variable at the source's level or a shallower one is
stored on the source (`out`), and what the source holds is pushed along it as it arrives
(`push_into`), as type closure pushes a lower bound to the variable's upper bounds. An edge from a
shallower variable into a deeper one is drawn to the deeper variable's proxy at the source's level,
as a type or a function kind crossing levels is (`proxy_of`), so it pushes too. The proxy's own link
is stored on its original (`incoming`), which reads the proxy where it is resolved. That link
composes with each edge out of the original, so what arrives at the proxy later reaches each
variable downstream.

What crosses into a variable shallower than the one it leaves is extruded at the shallower level
(`Pushed::across`), as a type flowing into a shallower variable is: each type a capability names
stands there as its proxy, and an exception keeps its site and instance (`Extruding`). A guard keeps
the steps it names, as a guarded bound keeps its guard (`extrude_guarded`). An open-input or hole
marker keeps its variable. Each of these names the step or the variable whose state a check reads.

The evidence pushed only grows: each step makes its decision as it is crossed, and what crosses forgets
the path it took (`Pushed`). A decision waiting on a fact still open rides along instead, as the
step making it, in the entry's guard, and is made where the capability is read (`Step::waits`): an
edge waiting on a kind not yet settled, an exception whose type a `try` or a stated-clause
subtraction decides, or an ordering requirement whose answer is open. An exception's current
resolved type can change as a use adds bounds, so a filter deciding it is deferred. A guard on an
individual capability is a
conjunction of tests (`Guard::Tests`). A top or clause parameter can also have items subtracted
from it. Once a step on one is deferred, each subsequent step that subtracts joins the guard, as
does each step after one that subtracts and checks the result. The guard is then an ordered
composition (`Guard::Transformations`). Behind deferred steps that subtract nothing, every check
reads the item the entry holds, so a step that does not wait and subtracts nothing is decided as it
is crossed (`Step::transforms`). So is a step that subtracts nothing and checks nothing a
subtraction changes, wherever it stands (`Step::order_free`). Subset checks are separate premises,
not steps in a propagation guard.

**What meets a bound relates its operands.** A capability arriving at a variable, recorded there or
pushed there with every decision on its way made, relates its type operands to each bound of the
variable that decides its direction (`Upper::relate_operands`). Where the bound states a known set
holding exactly one item of the capability's head, and no top or variable that may hold it, a `Raise(𝑆)` meeting `Raise(𝑇)` constrains
`𝑆 <: 𝑇`, since `Raise` is covariant, and a requirement's type arguments are constrained equal to
the stated ones, since they are invariant. A type variable meeting an upper bound is bounded by it
the same way. Where the relation applies, it is the judgment: a relation that fails is a type
mismatch, reported where the capability entered beside the clause stating the item
(`FailedRelation`), and the check of the bound leaves that capability to it (`exceeded_uppers`). A
bound stating several items of the head admits the capability through any of them, so it stays a
check. A bound recorded later relates what the variable holds then (`CapabilityVar::bound_above`).
The check reads the types without bounding them (`Upper::states_a_wider_raise`). A capability
still waiting on a step's decision relates to nothing, since the step may drop it, so the check
decides it once inference is done.

A variable never receives a push from the proxy it reads. So the proxy carries what the original
demands of what arrives, as a type variable's negative proxy holds the original's upper bounds: each
bound of the original, and each bound the original carries for a deeper variable reading it,
extruded at the proxy's level (`CapabilityVar::carry_bound`). What arrives at the proxy relates to
each bound it carries, and so does what it holds when the bound is carried. A bound recorded on the
original later is carried by each variable it reads. Only the variable a bound is recorded on
checks it (`exceeded_uppers`). A copy carries these bounds, freshened, beside the edges it carries
(`freshen_upper`). The relations they made are bounds of the types the copy freshens.

**A context supplies one transaction.** A requirement over types that a context supplies is
supplied once, so the items of its head that one variable holds name the same types
(`supplied_once`; `Transaction` is the one such trait). An item arriving at a variable is related to
each item of its head held there before it is held (`CapabilityVar::agree_with_held`). The relation
constrains the type arguments equal, as a bound stating one item does. A relation that fails is a
type mismatch, reported where the arriving item entered beside the held one (`Blame::Agrees`). The
item that disagrees is not held, as a failed constraint records no bound, so nothing reading the
variable holds the pair, a copy of its scheme included. Each such item a variable holds or carries
is carried, extruded, by each variable it reads (`CapabilityVar::carry_agreed`), as its bounds are.
What arrives there is related to the carried items as to the held ones. Carried items are not
related to one another: two variables reading one proxy, two copies of one scheme say, need not
agree. A clause's own items are related when its definition records the clause
(`InferCtx::written_realms_agree`).

A block's discharge relates each item of its head that crosses it to the transaction the block
supplies (`Step::relate_discharged`). A relation that fails is a type mismatch reported where the
item entered, inside the block (`Blame::Supply`). The discharge drops an item its transaction
implies and one whose relation failed, so a requirement in another realm stops at the block once
reported (`Filter::admits`). An item held behind a deferred step crosses unrelated, so it passes the
block and is reported where it is unsupplied. A relation failing while a node is emitted fails that
node, as a failed constraint does (`emit_node_reading`), so statement recovery ends what depends on
it. One failing later is reported before the trait requirements are resolved
(`push_relation_failures`).

A written `Transaction(_)` lowers to one shared hole, so each of its occurrences is the same type
variable (`fresh_shared_hole`). The definition's level holds it. `Realm` is required of it as of any
written realm, and a realm nothing in the definition fixes is generalized with the definition's
other type variables, so each block calling the definition fixes it. A contract writes `Realm` among
the requirements of the type parameter (`Reach`).

The checks that read the graph's shape read markers pushed beside the capabilities: an open input
(`Pushed::Open`, with the steps an ordering input waits on) and a hole with what the edges crossed
discharge (`Pushed::Hole`), for `reaches_open_input`, `has_open_ordering_input` and
`holes_reaching`. The alternatives for an open ordering input are a disjunction of test
conjunctions. A test reads only whether its edge holds and the source permits ordering,
not a capability or where it arrived. A weaker conjunction subsumes each one that includes
all its tests (`Pushed::covers`); only the minimal alternatives are retained.
A variable also records each variable with an edge stored on it into this one
(`pushed_from`), since it stores no edge from that variable. `reaching` walks back over these and
over the shallower variables each variable reads, and reports the variables at the reader's level
or shallower, since a type at that level names no deeper variable. `empty` counts them, so a
variable fed only by pushes is not empty.

A copy carries what its original stores, as every sort's copy does ([One solver
variable](#one-solver-variable)): its own capabilities and written bounds, the edges the original
stores, each to the copy of the variable at the far end or to that variable where it stays, the
variables pushing into the original, and what they pushed, freshened. A copied filter reads the
copy's kind, exception types and capability exclusions. Nothing is pushed again: a
variable that stays holds what the original pushed into it, extruded at its level, and each copy
reaches it through the edge the copy carries. Only a variable at the original's level or deeper
pushes into it, so what was pushed came from variables the freshening copies too, and each pushed
capability is freshened as its variable's copy freshens it as its own. A copy is not a written hole,
so no hole reaching the original reaches the copy.

### Capabilities on every expression

Every expression carries what evaluating it requires and causes, `TypedExpr::capabilities`, beside
its type, and what it does of its own besides its children, `TypedExpr::own_capabilities`: a
variable's mention its read, a call what its function does, and a write, a feed, a definition or a
block what it states. Emission gives a node a variable for each the first time anything flows into
it: a capability it records, an edge a call or a collection draws into it, or a child holding a
variable (`NodeCapabilityVars::mint`). Its slots hold them until coalesce resolves them as it
resolves the node's type, so a specialization's clone has its own copies
(`freshen_expr_type_slots`). A node nothing reaches holds the empty set, which is what its
variables would resolve to. Everything that flows into a node does so while it is under emission. A
capability is recorded on the own variable of the node that does it,
which flows into the node's, and a node's variable flows into its parent's, but into a `with
begin():` block's less `Transaction`, which the block supplies, and not into a lambda's: making a
function does nothing. A function body's frame is its body node's variable seen through the frame's
filter, which keeps out what names a variable the body binds, a parameter's included.

A refinement predicate in a written type is part of that type (`Typing::in_type_predicate`), and the
type can be a parameter's, a result's, a `let`'s or a mutable variable's declaration. What the
predicate requires is required where the type is written, and a bound on its root's variable
refuses anything it causes (`Blame::Predicate`). A parameter's predicate is a child of its lambda,
and its variable reaches the function's type beside the body's, since each call supplies what the
parameter types read (`Typing::function_body`). A predicate's read of a root cell
records `Transaction` and no `ReadCell`: the type is one per version, a transaction supplies the
version, and the type grants no access to the variable (`src/ccl/design/mutability-model.md`,
"Types that require a transaction"). A read of an induction variable records `Read(x)`, so the type
stands at a position of the variable's history, as a read in the body does. A comprehension's
filter is not a written type: it runs, so its read is a read.

A capability value occupies one pointer in an expression or type. Known and written sets store
their sets separately from the representation tag. Every empty known set shares the same
allocation. Live values naming one capability variable share one representation. The handle
keeps a weak reference to the value, and the solver holds the variable's facts and revision.
A union allocates its revision-stamped cache only when a solver reads it. It stores up to two
parts in its own allocation when neither carries catch clauses.

A node built over its children while one of them still holds a variable holds their union unread
(`capabilities::Repr::Children`), so building a node reads no variable: a clone takes the copies of
the variables in the union's parts too, and coalesce resolves the union where it resolves the node's
type. A freshening reuses a live copy of a union made entirely of variable references, empty sets
and uncaught unions. Those parts depend only on the variable copies the freshening has already
chosen. A union holding catch clauses or a stated set is transported through those parts.

Once the walk ends, coalesce gives every node's slots the set its variables and unions resolve
to, children first, the nodes of each term a type holds included: a refinement's predicate, a
projection's sum, a family's arguments (`settle_capabilities` in `solve.rs`). A run that fails
before coalesce settles its tree the same way (`run_once` in `infer/mod.rs`), since the passes after
a failed inference still read it.

A clone copies the definition's capability variables as it copies its type variables, and the pin
relates the clone to its use's instantiation for capabilities as for types (`specialize_use`): what
the use's arguments bring where the definition's effect parameters stand reaches the clone's copies
through it. Uses whose arguments bring different capabilities therefore share no clone: the
specialization key holds, at each function position of the use's type, what the function there
requires and causes, resolved (`spec_key`'s `KeyView::capabilities`). The key holds a raised
exception by its site and resolved type, not by which copy it is (`KeyCapabilities`). Each use
raises a copy of its own ([Exceptions](#exceptions)), so a key reading the copy would give every
use of a raising definition a clone of its own, and a clone compiles an exception by its type.

#### Settling capabilities

Settling is one rewrite of what each value holds (`Settler`, through `HoldsSolverState`'s
`rewrite_held`):

- a capability value, a node's slot or a function type's, becomes the set it resolves to, each
  raised exception at its resolved type;
- an ordering requirement the run has not closed becomes a closed one (`Requirement::closed`): the
  run decides whether it is satisfied now, while its capabilities can still say whether an effect
  input is open, and what it holds is settled by the same rewrite. That covers its positions, its
  source's type, its capabilities and its assumptions. The type variables in them resolve, as a
  node's type does, since a closed requirement is read once the run has ended.
  Coalescing decides a node's types. An error retains its variables apart from those
  in a closed requirement or a scheme;
- an ordering requirement met inside its own parts, a loop's body requiring what the loop does, is
  closed to the run's answer with no capabilities;
- a requirement a run closed is entered like any other value.

The schemes in an interface or a diagnostic can share variables with
enclosing bindings. During inference each call reads the same variable.
For example, a function returning a captured array can rely on a bound
that holds of every element even when their common representation is `Int`.
When the run ends, a closed solution replaces each occurrence of the
capture. The ordinary rules for unused binders and redundant comparisons
then apply to the resulting premises. A closed non-function capture can
also discharge function kinds and expose bounds on private families.
The reported scheme then resumes the same reduction loop. A definition
and its aliases share the original level, telescope and set of generated
parameters (`ReductionScope`). They retain no copy of the constraint graph.
For example, a later write of an `Int` to a shared feed determines the
bound on the elements of a collection that a function appends to it.
An unresolved capture stays shared until the run closes it.

Every run, failed or not, also settles the types its errors hold, the schemes it records and the
capabilities of its top level (`close_outputs`). A reported definition supplies the settled
clause of its checked function to constant validation. The check reads whether the clause
requires or causes anything, and writes the clause in the error when a constant calls it.
Nothing of a run's capability variables or open ordering requirements leaves it, which debug
builds check (`assert_settled`), and its type and
funkind variables are closed with the rest of what it hands back ([A run closes what it hands
back](#a-run-closes-what-it-hands-back)).

### Discharging capabilities

Capabilities are never erased. A pass that only moves code keeps them: substitution renames a
variable a capability names to the variable it maps to, drops one whose variable it replaces by a
value, and gives every node it rewrites what a term substituted below it does
(`Subst::apply_capabilities`). A node built or rebuilt over children does what its own capabilities
state and what its children do, and no more (`Expr::absorb_children_capabilities`,
`capabilities::of_children`): what it held of code a pass moved out from under it, it no longer
does. A `try` lets out of its body what its clauses do not catch. Inlining gives the body it puts in
a call's place what the call did of its own beyond what the body does, which a clause can make more
than the body does (`Expr::doing_of_its_own`). The passes that compile a capability away discharge
it from every node and function type at their end (`capabilities::discharge`): exception elimination
every `Raise`, rebuilding each node it keeps with that node's own capabilities
(`Expr::with_own_capabilities`), `transact_phase` every `RunTransaction`, `WriteCell`, `ReadCell`
and `Transaction`, `mut_elim` every `Write` and `Read`, and `channelize` every `Append`. The program
`lambda_elim` receives is pure-functional, requiring at most the input a source opens
(`capabilities::assert_discharged`), and in debug builds each pass's output is checked to state, at
every node, what it does of its own and what its children do, less what a block supplies or a `try`
catches (`capabilities::assert_monotone`). An exception a node raises holds one of a subtype raised
below it.

### Transaction footprints

A transaction's footprint is the union of the regions named by its read requirements and write
effects, including capabilities held by tops. A writer's footprint is the footprint of the
transactions it runs. A concrete region is a root and a path.
`place::Footprint` excludes source occurrences and inference slots so it is stable in an ordered
capability set. `EvaluatedKey` retains a literal or an immutable value reference, including a bound
parameter reference in a function's capability type. ANF names computed index operands, so the
footprint does not carry their expression trees or inference slots. An index whose key is unnameable
ranges over all entries. Steps after a wildcard still name a part of each entry.

A capability edge retains the storage root according to the place's scope rule. Each key value
has its own lexical scope. A positive access whose key leaves that scope widens to a wildcard.
An exclusion mentioning an unavailable key is dropped instead. An opaque retained type fact
does not establish the identity of a value across calls or iterations.

A function's capability variable has its own parameter references in its telescope, so its
keys can name them. Its place parameters stay unbound. A type inferred for a clause operand
such as the realm in `Transaction(_)` uses the lexical binders outside those key slots.
The body's edge replaces a formal's name
by the reference to that parameter at Pi depth zero. A call edge replaces that reference by the
actual argument by position. Even an unnamed parameter of `Int => Int causes _` can supply
the key of a callback's access when the clause receives its effects. These two edges carry
the binder's own correspondence (`capabilities::KeyTransport`). The binder walk opens
and closes parameter references, which no `Subst` binds. An actual not representable by a
literal or immutable name widens the key. A local computed key that cannot be named outside
its binding also widens. Emission follows transparent atom aliases, including a compound
assignment's generated key alias.

A nested function type may capture an enclosing parameter. Projecting a type or a capability
clause closes new references under the same Pi binders. In `(k: Int, f: (Int => Int causes
WriteCell(stock[k])))`, the key crosses the callback binder to reach the first component.
The tuple must keep its component binders until projection exposes that key. Normalization
reads the components under their preceding names before creating live clause variables. Type
correspondences restate captured key names on capability edges, and opening, discharge and
shifting traverse known capability keys with the other dependent type references. A live
capability variable can acquire keys from its telescope, so a later parameter type containing
such a variable is dependent if the telescope includes an earlier parameter. Parameter-list
renames accompany the domain constraint; they apply to its capability edges as to its types.
A constraint builds the same key map from its two substitutions (`KeyTransport::edge`).
It first expresses each source key in their common frame. If the key is the actual
argument of exactly one formal bound at the receiving end, the map sends it to that
formal. Otherwise it keeps the key wherever it still denotes the same value and
widens it elsewhere. This map retains only names and literals. A copy renames both
ends, even when no capability has crossed the edge yet.
The compaction substitution summary includes the key names the capability graph reads, so it
retains discharges on a returning function's type even when no refinement predicate reads
the parameter. Both dependence checks and compaction see keys captured by an ordering
condition in the surrounding function's coordinates. The condition's own quantified
keys stay bound there. A composition that cannot express its component's parameter-relative key
widens that access. The place root's lifetime is unchanged.

Restating a key at a formal reads an edge through a discharge back as a fact about the receiving
variable. For type bounds, "Native bound edges and closure" keeps such a bound a fact about the
instance `𝑉[σ]`, never `𝑉`'s own content. It is sound for capabilities, because a capability
variable holds lower bounds only and a contribution acts only during the call that supplied it.
At that call the restated key reads back as the actual it came from: `stock[k]` at `k = a` is
`stock[a]`. At another call it names an access that does not happen there, which
over-approximates: it can refuse a program but never misses an access. An exclusion restated this
way is one more contribution at another call, so it does not narrow what that call's own
contributions state. When two formals share one actual, the key has no single formal and is read
as itself. A written bound checks the forward image of what reaches it, so a restated key never
decides what a variable admits.

Inference records the written or lent region of a projected write or explicit loan. A value read
records, on its mention, the regions its uses select as emission reaches them: product
projections, lookups and applications at a key, through any `let` copying the value
(`src/ccl/design/mutability.md`, "A read requires the parts its uses select"). Several uses
contribute the union of their regions. An ordinary value operand, a place declared from the value,
a type naming a copy and an unused copy take the region reached there whole. An unknown index
retains a wildcard.

A whole-place clause covers its subregions; two regions overlap if their roots agree and
their paths may reach the same part. `CapabilitySet::states` checks coverage, and
`CapabilitySet::normalized` removes covered read and write regions through the same pruning
operation used for other capabilities. `CapabilitySet::may_include` checks possible overlap,
including tops and clause parameters. `Footprint::overlaps_in` checks direct loans and captured
accesses under the call's `BinderScope`: overlap requires all common exact keys to be equal.
A solver proof that these equalities contradict the facts in scope establishes disjointness.
An unavailable or unsupported key supplies no equality. Coverage without a scope remains
structural; distinct symbolic keys that might coincide have no expressible exact intersection.
A path through a borrowed parameter is prefixed by the argument's path when
`Subst::apply_capabilities` discharges the parameter. Renaming a binder renames its key
references. A function's own key parameters use the same `FunBinder` coordinates as its
dependent result. The body closes them at the edge to its function type, and the call edge
discharges them at the actual arguments.

Written `ReadCell` and `WriteCell` clauses lower to these same capability families.
They accept field paths and literal or immutable named keys. Closing a written clause
uses the function binder, and checking the clause uses the same type checks as a projected
place access in the scope of the signature. The bound checker operates on the resulting
regions, including the regions named by exclusions.

Inlining gives a call's body what the call's clause states beyond it. Flattening a block's body
onto one spine gives the block what it drops (`transact_phase::flatten_begin_bodies`), including
a write a function's clause declares and its body does not perform. A block in a polymorphic
definition has in each clone what that clone's use brings
([Capabilities on every expression](#capabilities-on-every-expression)).

`transact_phase::txn_keys` selects the storage keys whose regions overlap the block's
capabilities. The planner splits a record or tuple cell into its immediate components before
reconstructing projected writes. A deeper projection uses its enclosing component's key.
The same regions identify map entry accesses for commit validation and updates within a storage
key. See [Product cell keys](mutability.md#product-cell-keys) and
[Map entry commits](mutability.md#map-entry-commits).

## 5. CCL-specific inference rules

The rules in `infer/emit.rs` describe each CCL node's structural typing. They run in both
inference and checking contexts; see
[The post-inference check](#the-post-inference-check-shared-rules).
Lowered nodes can already carry annotations or function-kind information. Inference does not
require every input type slot to be `Type::Hole`.

### `groupby`

`groupby` lowers to a key lambda whose result is a collection restricted to that key.
Its type follows from the ordinary Lambda, Cast and dependent-refinement rules, rather
than a dedicated inference node. Planning recognizes it through `convert_groupby_pointful`.
[The exact groupby type](collections.md#groupbys-exact-type) owns the key-image and
per-group domain contracts.

### BinOp type rules

`emit_binop` reads both operands as values, then applies the signature selected by
`OperatorSchemes::binop`. A signature is either a fixed scheme or a trait obligation.

| Op kind | Operand requirement | Result |
| --- | --- | --- |
| Arithmetic | Separate operand positions in `Addable`, `Subtractable`, `Multipliable`, `Divisible` or `Exponentiable` | Associated `Output` |
| Temporary `^+` (`AddRefined`) | `AddableRefined` | Associated `Output`, refined by the sum |
| Any other temporary `^` operator (`SubRefined`, `EqualsRefined`, …) | Its operator's trait | Its operator's result, refined by the operation |
| Equality comparison | `Equatable` | `Bool` |
| Ordering comparison | `Orderable` | `Bool` |
| `Concat` | Both operands flow into `String` | `String` |
| `BoolLogic` | Both operands flow into `Bool` | `Bool` |

The operand variables of an arithmetic obligation are not equated. The trait relation
determines which combinations are accepted; [Traits](#traits) owns resolution and
generalization. Comparison traits have no associated result: the operator fixes `Bool`.

String addition is an `Addable` instance during inference, and coalescing makes it `Concat`, the
instance's primitive ([An operator's instance](#an-operators-instance)).

### UnaryOp type rules

`emit_unary` uses the same scheme/obligation distinction.

| Op kind | Operand requirement | Result |
| --- | --- | --- |
| `Neg` | Unary `Negatable` obligation | Associated `Output` |
| `Not` | Operand flows into `Bool` | `Bool` |

### `Case` inference

A `Case` has at least one branch. `emit_case` reports `InferError::EmptyCase` for an
empty branch list; normal lowering does not produce one.

For every branch, the guard must be a subtype of `Bool`, and the body type flows into
one shared result variable. The result is the arms' join, not a requirement that all
arm types be equal. Common refinements survive the join; incompatible primitive types
produce `IncompatibleBounds` at coalesce. Collection arms must also satisfy the domain
rules in [The domain join needs `box`](#the-domain-join-needs-box).

A structural match additionally carries a scrutinee and patterns:

1. Allocate a payload variable for each named tag and place it in the pattern binding.
2. Constrain the scrutinee as a subtype of the expected variant. Shared tags thereby
   constrain their payload variables.
3. With no default arm, use a closed expected variant: missing coverage is an error.
   With a default arm, use an open expected variant: unnamed tags are permitted, but
   named payload constraints still apply.
4. For a pattern that claims to have no payload, constrain its payload to `Unit`.
   Do this after the scrutinee constraint so a failure is attributed to that arm.
5. Infer each guard and body with its pattern binding in scope.
6. Lift each body's type past its pattern binding before it reaches the result variable, as
   [Pattern-match arm binder referenced by the result type](#pattern-match-arm-binder-referenced-by-the-result-type)
   describes.

[The unified tagged sum](#the-unified-tagged-sum) defines the coverage
relation. Placing the scrutinee and expected variant below a common fresh variable would
not propagate payload types from one into the other.

Branch bodies are value reads. Selecting between mutable variables selects their values,
not a write-through place; this does not relax the restriction on writable argument nodes.

#### Arm facts

An arm of a `match` naming the constructors of a nominal type `N` knows which constructor built
the value it matched. For a scrutinee `𝑠` that is a term (`smt::is_term`), the arm
`case N::c(𝑣):` holds two **arm facts** (`nominal::arm_facts`): `𝑠 ▷ ctor_is(N::c)`, and
`(𝑠 ▷ ctor_payload(N::c)) == 𝑣` when `c` takes an argument. A default arm `case _:` holds
`not (𝑠 ▷ ctor_is(N::c))` for each constructor `c` that an arm before it names
(`nominal::default_arm_facts`). A `match` arm has no guard, so an arm before the default one
rejects exactly the values its constructor did not build. A scrutinee that is no term cannot be
restated without copying a program into a type, and its arms hold none. Passes after inference
read each arm's facts off the typed `Case` (`nominal::typed_case_facts`). The term grammar is
closed under substitution, so a scrutinee that a `let`'s discharge or an inlined call rewrites,
`o` to `Option::some(r)`, keeps its facts.

The facts hold in `Γ` while the arm is typed and checked. Emission and the post-inference checks
add them through `Typing::assuming`, coalescing through `ResolvingScope`, and inlining through
`BinderScope::assuming` ([The scope a query runs in](#the-scope-a-query-runs-in)).

A scrutinee that is a name is also narrowed. Inside the arm, emission types each read of the name
at its type refined by the arm facts, with the name read as `__elem` (`Typing::narrowing`). The
narrowing links a query about the read's value to the facts. In
`match o: case Option::some(v): o!`, the domain refinement of `Option::value`,
`not (__elem ▷ ctor_is(Option::none))`, holds of the read of `o`. A scrutinee read through a
projection, `𝑝.0`, narrows nothing. A refinement of `𝑝`'s type would ride the projection's recorded
domain, and a call inlined later replaces `𝑝` with a term whose type a check derives without the
refinement.

A `match` over a term, of a type whose values state their constructor
(`nominal::states_constructors`, `Option` alone), states what its arms compute. Its result is
refined by the disjunction over
its arms of each arm's facts and `__elem == body`, the pattern's binder read as the payload it
binds (`derived_case_refinement`). `Option::unwrap_or` is
`match 𝑝.0 { Option::some(𝑣) → 𝑣; Option::none → 𝑝.1 }`, and its result is refined by
`(𝑝.0 ▷ ctor_is(Option::some) and __elem == 𝑝.0 ▷ ctor_payload(Option::some)) or
(𝑝.0 ▷ ctor_is(Option::none) and __elem == 𝑝.1)`. A default arm contributes its arm facts, the
negation of each tag an arm before it names. A `match` with an arm whose body is not a term (`smt::is_term`) states nothing
of its result: copying an arbitrary body into a type would copy a program into it. An arm that
writes or feeds is no term, so the refinement stays off the `match`es the mutability phases rewrite
into guards (`tag_case_to_guard_case`), whose re-derived type would lack it. The term grammar is
closed under substituting a term for a name, so inlining does not change whether a `match` states
its result.

#### Unreachable arms

A `match` naming the constructors of `N` may omit a constructor that the scrutinee's refinement
rules out. Lowering checks only that the arms name constructors of one type. Inference checks
coverage. With no default arm, each constructor `c` that no arm names must be refuted
(`Typing::refutes`): `Γ`, with the fact `𝑠 ▷ ctor_is(N::c)` added, entails `false`. A constructor
that is not refuted is `InferError::UnhandledConstructors`. A scrutinee that is no term refutes
nothing, so its `match` names every constructor.

`match o: case Option::some(v): v` is exhaustive for `o : {Option(T) where not _.is_none()}`. It
is rejected for `o : Option({Int where False})`: the payload's refinement holds only under the
`some` tag ([A nominal value is reached through its tag and payloads](#a-nominal-value-is-reached-through-its-tag-and-payloads)),
so nothing rules `none` out.

The omitted arm stays omitted. Lambda elimination's fan-out builds one leg per arm, and the
scrutinee holds no value with the omitted tag, so the legs still cover every value it holds.

Inference records the tag of each refuted constructor in the `Case`'s `refuted` set. Passes after
inference read the set in place of the proof. A `RefinementBlind` check decides no refinement, so
it accepts an omitted constructor only when the set records its tag. Lambda elimination's coverage
assertion requires each tag of the scrutinee to have an arm or to be in the set.

#### An unobservable arm payload is pinned to what its uses require

A pattern payload that no value reaches is a pin site of
[An unobservable variable takes the type of its position](#an-unobservable-variable-takes-the-type-of-its-position).
Upper bounds and trait requirements do not establish that a value reaches it, so `value_reaches`
reads the lower side alone.

`payload_pin` chooses the payload's type:

1. The type of its position, from `position_type`.
2. Otherwise, the first type in instance-table order that every trait obligation on the payload
   accepts at that position.
3. With no obligations, `Unit`. An empty intersection of obligations also gives `Unit`, and the
   contradiction then fails the pin's assertion.

A body consisting of its payload binder constrains that payload through the arms' result type, which
is an upper bound and so the payload's position. Choosing `Unit` before reading it would add `Unit`
to the result join and conflict with the reachable arms.

The pin is recorded on the variable, not only on the binding slot, because the scrutinee's expected
variant holds the same variable. Before the first pin, a debug check records which tags received a
value at the scrutinee. Pinning one of those tags would mean the width-rule edge to the arm was missing. It reads the scrutinee's value side, not its resolved type: a written variant domain carries
every tag it lists, and at a use whose argument carries no value at one of them, that tag's arm is
pinned.

Unreachable arms remain in the tree. Their tag projections select no rows at that use;
pruning the arms would also change the declared input type of an enclosing function.
Selecting a representative satisfying their requirements is an implementation choice,
not bounded universal quantification.

A refined pin must survive merging with bare variables. `CompactType::refinements`
therefore distinguishes no contribution from a value contributing no predicates.
[Refinements on the lattice](#refinements-on-the-lattice) owns that merge rule.

### Record literals and field access

CHL distinguishes record fields, tuple positions and collection keys syntactically:

```python
r = (x=1, y="hello")
r.x
t = (1, "hello")
t.0
```

The parser retains the attribute spelling. Lowering maps an attribute beginning with
a digit to a positional `ProjKey::Index`; an identifier becomes `ProjKey::Field`.
Square brackets denote collection application, not product projection. Symbolically,
`𝑟.x` is `𝑟 ▷ .x`, whereas the proven lookup `𝑐[𝑘]!` is `𝑘 ▷ 𝑐`.

Record inference assigns each field its value-read type, as tuple inference does for
positions. A record node retains a record type. Inside lambda elimination, its fields
become morphisms with a common input; applying `Zip` to that record of morphisms produces
a morphism returning a record.

Operator conversion preserves field names. The record `Zip` path uses
`zip_arms_named_at`, selecting `Zip::new_at` for function tilings or
`MakeRecord::new_named` for scalar inputs. Named projection uses
`FunctionDef::RecordField`; positional projection uses the corresponding tuple operation.
[Compilation](optimization.md#compilation) owns the product compilation cases.

### `Proj` inference — open product domains

A projection demands only enough product structure to reach its field. `proj_requirement`
builds that requirement; `emit_proj` constrains the projection's domain against it and
uses the projected field type as its codomain.

| Key | Requirement |
| --- | --- |
| Position `𝑛` | The open tuple of `𝑛+1` positions, fresh variables before the projected one |
| Field `x` | A single-field record `{x: ?a}`, with result `?a` |

An open tuple accepts every tuple listing at least its positions
([Tuple width](#tuple-width)), and record width subtyping accepts a record with the required
field. A dependent projection opens its recorded codomain before using that type in the domain
requirement.

An open tuple lists every position up to the projected one, so demanding position `𝑛` also
allocates preceding slots. Diagnostics account for this representation:

- An out-of-range projection reports the widest demanded position, not the first absent
  padding position. Thus `t.99` on a three-element tuple reports position 99, not 3.
  `InferError::MissingField` reports that demand against the found width.
- A record/tuple mismatch reports incompatible keying. The padded or single-field
  requirement is not presented as though it were the complete product the user supplied.

A projection's full input type is recovered during coalescing, not by adding a reverse
application edge. See [Apply is one-way](#apply-is-one-way) and
[Closing the single-sided blind spots](#closing-the-single-sided-blind-spots-no-separate-pass).

### `Compose` inference

A composition `𝑓₀ ≫ … ≫ 𝑓ₙ₋₁` requires at least two elements. `compose_chain`
constrains each codomain as a subtype of the next domain. A refined codomain can therefore
feed an unrefined domain without an equality constraint.

Each adjacency carries the witness context from both component functions through
`Typing::require_sub_under`. A named function's codomain is opened before continuing
the chain, and its term binder scopes the recursive comparison. The resulting function
has the first domain and final codomain.

`emit_compose` preserves the final morphism's Pi binder when present and closes its
codomain during construction. It takes the function kind from the composition's recorded
type, not from the first morphism: a projection followed by a collection can still denote
data. A freshly lowered chain receives its kind annotation through `emit_node`.

The coalesce walk recovers underdetermined projection domains from preceding codomains.
No reverse adjacency edge is added during emission. The shared checking rule also applies
to compositions introduced by later transformations.

### Variant type comparison

`CheckCtx` requires the reconstructed node type to subtype its recorded type. It does not
require equality: an annotation can record a wider type. For `Type::Variant`, the relation
compares tags and payloads structurally, including the open/closed demand rules. Syntactic
flattening of a producing expression is not the type-comparison algorithm.

Tagged variants and positional union domains share `Type::Variant`. Dependent sums use
function witness binders instead; see [Dependent sums](#47-dependent-sums).

### Union flattening (construction-time)

`TypedExpr::copair` splices any direct `Copair` operand's list into the new operand list,
preserving order. Repeated use of this constructor therefore flattens syntactically nested
`++` expressions. It does not inline a variable to discover a let-bound `Copair`, nor
recursively repair an arbitrarily malformed nested operand.

Inference builds a positional variant domain from the resulting operand types.
Operator conversion can compile the N-ary node as one `UnionOperator` with N inputs.
[Collection union](ir.md#copair-and-disjointjoin--two-collection-combining-operations-not-one)
owns their distinct collection-combining semantics.

### `check_fully_typed` validation

`check_fully_typed` runs `check_annotated` at `Strictness::Strict`. It returns all collected
errors, not just the first. It checks expression and binding types, compound type children,
witness-kind children and refinement predicates. Shared predicates are visited once by
`PredicateId`.

The strict check rejects holes, shared holes, unresolved bounded annotations and inference
variables, including those nested in other types. It also rejects surviving place types
and nominal channel domains. Failures carry the relevant expression or binding context;
holes and variables use `UnresolvedHole` and `UnresolvedInfer`, while a bounded marker
uses `UnresolvedBoundedHole`.

This is the annotation-completeness phase of `typecheck`, not the structural compatibility
check itself. Before channelization and mutability elimination, `typecheck` can instead use
`Strictness::PreChannelize`, which permits transient inference variables and place types.
Holes and bounded markers remain errors in that mode.
[The post-inference check](#the-post-inference-check-shared-rules) owns the shared structural
rules and their use at compiler boundaries.

---

## 6. Future work

These proposals are not implemented general typing rules.

### General `𝑈 ⇒ 𝑇` cast

The current [Cast contract](ir.md#cast--explicit-refinement-acquisition) acquires
function-domain refinements. A possible extension would provide a general upcast from
`𝑈` to `𝑇` when `𝑈 <: 𝑇`. Alternatively, a narrower node name could make the current
restriction explicit.

Neither choice would justify acquiring an arbitrary scalar refinement. Converting
`Int` to `{𝑥: Int | 𝑝(𝑥)}` is a narrowing requiring proof or a runtime check, not an upcast.

### Pattern-match arm binder referenced by the result type

An arm's type leaves its pattern binder's scope as the join over every value the binder takes.
`Typing::close_pattern_type` lifts the body's type onto a variable minted outside the binder, whose
lower edge carries `Subst::join_arm` of the binder; Check applies the same join to the reconstructed
type. The binder is joined over as a contribution's crossed binders are
([A contribution crosses the binders after its target](#a-contribution-crosses-the-binders-after-its-target)):
a refinement naming the binder is dropped where it states a value, and is
`InferError::NoJoinOverBinder` where it states a collection's keys or a function's parameter.

The join's `Mapping::Join` carries `JoinSite::Arm`, and composition keeps it. A `JoinViolation`
takes the site of the binders it names: `Arm` when every one carries it, and `Contribution`
otherwise. The error reports an arm's violation at a collection's keys as a domain conflict between
the arms, with the advice to wrap each arm in `box`, as `InferError::DomainJoinConflict` reports a
conditional's. A `<<` inside the arm into a feed declared outside it joins over the same binder on
the contribution's edge, which carries `JoinSite::Contribution`, so its error keeps the feed's
message. Relabelling an error by its binder's name after inference cannot tell those two apart.

An arm `case Shape::circle(r): r * r * 3` therefore types as `Int`: the refinement
`__elem == r * r * 3` names `r` and states a value.

A result whose collection keys depend on the binder has no join:

```python
def filter_against(tagged):
    match tagged:
        case `pair(p):
            [x for x in [1, 2, 3] if x > p.1]
        case `single(s):
            [x for x in [1, 2, 3] if x > s]
filter_against(`pair((0, 1)))
```

The first arm's domain is refined by `p`, so inference reports `NoJoinOverBinder` naming `p`.
Wrapping each arm in `box` makes each arm a sum, whose candidate widens to
`SubtypesOf(0..3)`, and the `match` types as `Σ (σ : SubtypesOf(0..3)). σ ⤇ Int`
(`tests/it/type_check.rs`, `boxed_arm_dependent_filter_results_join`). Accepting the plain
collections needs the dependency expressed in terms of values available outside the arm.

One proposed construction is a result predicate that performs the same match. In
pseudocode, a predicate local to each arm,

```text
pair(a, b) -> x > b
single(s) -> x > s
```

would become a predicate on the scrutinee:

```text
x -> match tagged:
    pair(a, b) -> x > b
    single(s) -> x > s
```

The payload names are then bound inside the predicate, whose external dependency is
`tagged`. This needs a transformation that constructs the predicate and validates its
typing, scope and refinement comparisons.

---

## 7. Glossary

These definitions summarize the linked contracts rather than restating their algorithms.

| Term | Definition |
| --- | --- |
| `Type::Infer` / `InferVar` | A type unknown with an ID, level and mutable bounds; the solver's graph node. See [Bounds](#bounds-and-constraint-propagation). |
| Position | A location inside a type, such as a function domain or record field. |
| Polarity | The direction used when reading bounds: domains flip it; codomains and fields preserve it. See [Coalescing](#coalescing-from-bounds-to-types). |
| Lower / upper bound | `𝐿 <: 𝛼` / `𝛼 <: 𝑈`, stored with substitutions. See [Native bound edges](#native-bound-edges-and-closure). |
| Level | Inference-scope depth, used for generalization and escape prevention. See [Levels and schemes](#levels-schemes-and-let-polymorphism). |
| Level mismatch / extrusion | A bound contains variables above the receiving level; extrusion represents them through lower-level proxies. Invariant positions preserve both directions. See [Bounds](#bounds-and-constraint-propagation). |
| `PolyScheme` | A type with a generalization cutoff; use-site instantiation freshens quantified variables. See [Let-polymorphism](#31-let-polymorphism-is-freshening-instantiation). |
| `CompactType` | Per-position contributions used by compaction, simplification and materialization. See [Coalescing](#coalescing-from-bounds-to-types). |
| `CompactGraph` | A compact root with recursive-variable definitions. |
| Coalesce | Materialize compact contributions as a `Type`, reporting unrepresentable conflicts. See [Coalescing](#coalescing-from-bounds-to-types). |
| `FieldKey` | A named or positional product-field/variant-tag key. |
| `Variant` | A tagged or positional sum, with width subtyping dual to records. Not the dependent-sum representation. See [The unified tagged sum](#the-unified-tagged-sum). |
| `ccl::Type` | The AST's type representation, also used by the solver; it can contain inference unknowns during solving. |
| Refinement | A base type restricted by predicate terms. See [Refinements on the lattice](#refinements-on-the-lattice). |
| Let binding resolution | Resolve a binding and its uses, specializing generalized uses independently. See [Let-polymorphism](#31-let-polymorphism-is-freshening-instantiation). |
| `Solver` | Owns what one run records on its variables and beyond them, released when it drops. See [Variable lifetime](#32-the-solver-who-owns-inference-variables). |
| Pi type | A function type binding a term name in its codomain. See [Dependent refinements](#45-dependent-refinements-via-pi-types). |
| Dependent tuple | A tuple whose components read the ones before it. See [Dependent tuples](#48-dependent-tuples). |
| Telescope | The term binders an inference variable may name, in the order entered; also a dependent tuple, whose components bind in order. See [The invariant](#the-invariant). |
| Suspension | A variable standing for an unresolved variable under a substitution. See [A substitution reaching a variable suspends on it](#a-substitution-reaching-a-variable-suspends-on-it). |
| Elimination | Reading a sum through a term, as `unbox` does. See [An elimination reads a sum through a term](#an-elimination-reads-a-sum-through-a-term). |
| Type kind / funkind | What a witness ranges over (`TypeKind`), and a function's data or compute kind carrying its witnesses (`FunKind`). See [Type kinds](#type-kinds) and [Data vs compute functions](#46-data-vs-compute-functions). |
| Dependent sum | A data function binding type witnesses for its domain. See [Dependent sums](#47-dependent-sums). |
| `Subst` / discharge / rename | Substitution over term and witness references; discharge supplies a value/type, while rename aligns binders. See [Substitution](#substitution-and-bound-transport). |
| Correspondence | Binder alignment supplied by the relation's caller or derived at a function edge. See [Substitution](#substitution-and-bound-transport) and [The Σ rule](#the-σ-rule). |

---

[^1]: For example, the identity function has principal type `𝛼 ⇒ 𝛼`. A generic map has
    the schematic type `(𝛼 ⇒ 𝛽) ⇒ Collection(𝛼) ⇒ Collection(𝛽)`; this illustrates
    quantification, not the exact collection-domain contract of a particular builtin.
[^2]: Generalization quantifies variables above the scheme's cutoff. Each use freshens those
    variables, while variables at or below the cutoff remain shared. See
    [Let-polymorphism](#31-let-polymorphism-is-freshening-instantiation).
