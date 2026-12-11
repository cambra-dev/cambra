# Type parameters

How the compiler implements
[chl-spec.md, "6.10 Polymorphic types"](../../../docs/chl-spec.md#610-polymorphic-types).

A written polymorphic type is a `Type`: `Type::Poly` binds type parameters, their kinds, and a
`requires` clause over a body type. A `def` with type parameters is a binding annotated with one.
Inside the body a type parameter is an opaque `Type::Param`. Each use instantiates the parameters as
fresh inference variables and checks the kinds and requirements at its own types, and
specialization substitutes the use's types for the parameters in the cloned body. No `Poly` or
`Param` the program writes survives inference. The compiler's own generic types, after lambda
elimination, are the one `Poly` a later phase holds ([Generalized types](#generalized-types)).

An unannotated generalized binding keeps the implicit polymorphism of
[3.1 Let-Polymorphism is Freshening
(Instantiation)](type-inference.md#31-let-polymorphism-is-freshening-instantiation): its scheme is a `PolyType` holding the residual constraints of its checked type. A diagnostic renders this type
([Printing an inferred polymorphic type](#printing-an-inferred-polymorphic-type)).

---

## Representation

`Type::Param(Rc<TypeParam>)` is a type parameter and `Type::Poly(Rc<PolyType>)` a polymorphic
type, both in `ccl/ty.rs`:

- A `TypeParam` has an id, which equality, ordering and hashing use; the spelling the user wrote,
  for display; and, once opened, a level (`opened_at`) and the bound its kind gives it, normalized
  at that level. A family also has an `arity`, nonzero, whose occurrences are `Type::FamilyApp`s
  applying it to that many terms: a generalized one ([Generalized types](#generalized-types)),
  and a nominal type's family parameter, declared by lowering and opened as any parameter is
  ([nominal-types.md, "Family parameters"](nominal-types.md#family-parameters)).
- A `PolyType` holds its parameters in declaration order, each a `PolyParam` (a declared
  `TypeParam` and its kind); its `requires` clause, each requirement a `TraitRequirement` (a
  trait, its operand types and the types its associated types are, by name); and its body.
- A type parameter's **lower bounds** are the types its `requires` clause states below it,
  `L <: P` (`PolyParam::lower`), and its **upper bounds** the types the clause states above it
  beside its bound, `P <: U` (`PolyParam::upper`). Each names only the parameters before `P`, and
  the opened parameter carries them normalized, as it carries its bound (`TypeParam::lower`,
  `TypeParam::upper`).
- An associated type of a requirement the clause names, `a::Output` under
  `requires a: Addable(T, T)`, is a **member parameter**: a parameter of the `PolyType`, spelled
  `a::Output`, that the requirement's associated type is, and that a bound in the clause,
  `a::Output <: T`, gives its kind. It is defined by the requirement's operands rather than chosen
  by a call ([Instantiation](#instantiation), [Specialization](#specialization)).

A parameter's kind is a `TypeKind`, the kind a `Σ` binder ranges over. Lowering writes `Type` for
an unbounded parameter and `SubtypesOf(𝐵)` for one bounded by `𝐵`, and refuses every other
([chl-spec.md, "Kinds and bounds"](../../../docs/chl-spec.md#kinds-and-bounds)). The parameter's
**bound** is the `𝐵` of a `SubtypesOf(𝐵)` kind (`PolyParam::bound`).

`Poly` is a type, so an alias can name one, and once modules land a `Module{…}` member's type can
be one. Lowering admits one only as a whole `let` annotation or an alias's right-hand side
([Where a polymorphic type may appear](#where-a-polymorphic-type-may-appear)).

A type parameter is **declared** or **opened**.

- **Declared.** Lowering writes one per parameter a `Poly` binds: a `TypeParam` with a name only.
  The `Poly`'s bounds and body, and the annotations of the definition it annotates, name it. Its
  kind is the `PolyParam::kind` beside it, whose bound is a type slot of the `Poly` that `uniquify`
  rewrites as it rewrites any other.
- **Opened.** Emission opens the `Poly` for each binding it annotates, minting an opened
  `TypeParam` per declared one with a level and a normalized bound
  ([Checking a binding against a polymorphic type](#checking-a-binding-against-a-polymorphic-type)).
  The leaf carries both because the solver reads them where no scope is in hand, as in a
  specialization's pin. While the `Poly` is open, normalization replaces each declared occurrence
  with its opened parameter.

Each binding opens its `Poly` for itself, so two bindings annotated with one alias have parameters
of their own. Only an opened parameter reaches the solver: `TypeParam::level` panics on a declared
one, as normalization does on a declared parameter whose `Poly` is not open.

A `Param`'s bound can hold inference variables whose bounds hold the `Param`. Those bounds are the
run's solver's, so the cycle runs through its tables, as the cycles among variables do, and dropping
the solver releases it
([type-inference.md](type-inference.md#32-the-solver-who-owns-inference-variables)).

---

## Lowering

The parser gives `Stmt::FunctionDef` a `type_params` field beside `params`, and a `requires` field.
Type parameters stay out of `params` because the parameter count is the arity: it sizes the argument
tuple (`lower_params`).

`declare_type_params` declares each parameter in order as an alias of a declared `Type::Param`,
after lowering its kind with the parameters before it in scope, and records it in the `Poly`. It
refuses a built-in name and a name declared twice. A family parameter, `V: K => Type`, is a
`TypeParam::declared_family` instead, kept in `LoweringContext::family_params` with its index types
rather than as an alias, so a type written in its scope applies it or passes it on as a type
declaration's family parameter is
([nominal-types.md, "Family parameters"](nominal-types.md#family-parameters)). Its `PolyParam`
records the kind `TypeKind::Family`: the index types, then the bound on its values where the
`requires` clause states one, all as the kind's children. `LoweringContext::end_type_params`
leaves both scopes.

A `forall` requirement, `forall (k: K) R` or a parenthesized group, lowers through
`lower_forall_requirement`. `lower_requirement_binders` builds the typed value telescope: a value
binder is in scope under its written spelling, and a type binder ranging over a family (`G: V`)
introduces fresh value binders at the family's index types. Its type alias `G` is the family applied
to those binders and is restored after the group. The tentative `Codomain(C)` range introduces
one binder for a collection value and one for a key of that value. Its type alias applies the
lookup family to those terms. A known collection projects its witnesses through the value and
discharges its codomain at the key, as an ordinary lookup does. During a call, the instantiated
collection supplies the invariant domain and the result through the ordinary application constraint.
The collection's upper shape establishes that a lookup is possible. Lowering can use a shape
already supplied by an associated type's bound. Instantiation can use a value binder already
ranging over the keys of that same collection value. When the requirement reads the collection and key
only through their lookup, the CHL printer writes the two binders as `G: Codomain(C)` and each
lookup as `G`. Each requirement in the group is one of three forms, and any other is refused:

- **`V(k) <: U` bounds a family parameter's values** (`bound_family_value`). When the application
  renames the family's entire index telescope, the kind records the bound as `\k: K -> U`.
  A narrower domain or an additional quantified binder leaves the comparison in
  `PolyType::subtypes` under its original binders. An additional binder can have an empty domain,
  making the requirement vacuous.
- **A trait requirement is quantified** (`lower_quantified_trait`). It is a `TraitRequirement`
  whose `binders` are the `forall`'s, and its operands read them; one that reads none is refused.
  Each associated type it gives a member parameter is a member **family**, `i::Elements`, a
  `TypeParam::declared_family` over the binders' types whose kind is bounded at each value by the
  trait's bound at the requirement's operands, and the requirement associates it applied to the
  binders, `i::Elements(k)`. A hole in the bound stays a hole.
- **`i::Elements <: U` bounds a member family's values** (`bound_quantified_member`), for an `i`
  the same `forall` names.

A bound reading a binder is refused. A quantified requirement's name is in scope in its `forall`
only: `traits::named_requirement` refuses `i::f` and `i::Elements` elsewhere, since each names
an instance per value. A family parameter's bound is a family itself:

- **`open_poly` opens it at fresh binders**, normalized under them, so a hole in `U` is a variable
  that may read them, and the opened parameter's `bound` is that family.
- **An application `V(t)` meets another type as the bound at its terms**
  (`subst::family_bound_at`, `constrain_go`'s family-bound arm). A meet of the application and a
  type above that applied bound is the application. Otherwise, at a join or a meet with any other
  contribution, including an application of the family at other terms, the application is
  widened to that applied bound (`relate_params_by_bounds`), as a bounded parameter is below.
- **Instantiating the scheme bounds the family's variable** at its own binders
  (`subst::family_at_names`), among the bounds each use checks, and so does each specialization
  clone of the definition (`specialize_use`).

A function's written `V(x)` is checked while `x` is in scope. The ordinary subtype relation
checks its type against the index domain with the declaration's bounds available. A scoped
comparison retains the declared family domain. The solver indexes the comparison by the rigid
family's identity and checks its binders at the actual arguments under the substitution at the
use. Instantiation replays the comparison in its own scope, as for an inferred comparison.

A type-position `forall (T, U <: B) V` lowers through `lower_type_expr_or_poly`, which declares the
parameters in an alias scope of its own and lowers `V` as the body. Only a `let` annotation
(`lower_let_annotation`) and an alias's right-hand side lower through it. A bounded `<:`
polymorphic annotation is refused, as the spec leaves it **[Open]**. Every other type position,
nested ones included, lowers through `lower_type_expr`, which refuses a `Poly` whether written or
reached through an alias.

`lower_def` lowers a `def` with type parameters to a `let` annotated with a `Poly` over a `Hole`
body. The lambda's annotations state the signature, and `emit_let` completes the hole from the
lambda's type. The parameters are aliases over the whole definition, including parameter and
result annotations, so the alias scope opens around `lower_function_body`.
`LoweringContext::type_params_in_scope` lets `pre_declare_type_aliases` refuse a body alias that
would hide a parameter. A parameter that no value parameter's annotation determines is refused
after lowering, by walking the parameters of the definition's lambda (`lower_params`).

A `requires` clause on a `def` or a `Poly` lowers into the `Poly`'s `requires`, as
[Lowering requirements](#lowering-requirements) describes.

### Requirements of a type declaration

`lower_decl_requirements` lowers a nominal declaration's parameters and requirements into a scheme
shared by its constructors and `extract`. Construction checks the requirements at the call's type
arguments.

`application_may_satisfy` rejects an annotation's application when its written arguments cannot
meet the requirements for any choice of its holes. `imply_declaration_requirements` gives a
definition the requirements of a nominal type that it applies directly to its own parameters.
An explicit bound on the definition's family takes precedence over the inherited bound.

## Levels

Emission opens a `Poly` when it checks a right-hand side against it ([Checking a
binding against a polymorphic type](#checking-a-binding-against-a-polymorphic-type)): it mints
each parameter at the level the right-hand side is emitted at, one above the binding, which is where
the right-hand side's own inference variables sit.

`type_level` reports a parameter's level. `ChanDom` reports 0 so that it flows outward through
bounds; a type parameter must not ([chl-spec.md, "Type
parameters"](../../../docs/chl-spec.md#type-parameters)). An edge that carries a parameter to a
variable below its level reaches `constrain_go`'s level-mismatch arms. `levels::placement` determines in one walk whether the edge fits, requires extrusion, or
carries a parameter that escapes. In the last case the edge fails with `TypeParamEscapes`, naming
the parameter. A
call's argument edge and a feed's contribution edge also name what the value reaches, the function
or the channel (`EscapeTarget`). `extrude` never mints a proxy for a parameter. A monomorphic
binding beside the definition sits at the definition's own level
([type-inference.md, "A monomorphic binding's variables sit at its level"](type-inference.md#a-monomorphic-bindings-variables-sit-at-its-level)),
so a parameter reaching it is caught here too.

A refinement in an annotation binds its element at the refined base with each declared parameter
replaced by the opened one (`Typing::refinement_domain`), since only an opened parameter reaches
the solver. A polymorphic annotation's predicates are typed at the right-hand side's
level, where its parameters were opened. The predicate's monomorphic element reads that opened
parameter without instantiating it.

`copy_level` reports the level too, so `freshen_above` does not short-circuit past a type that
mentions a parameter.

---

## Checking a binding against a polymorphic type

An exact polymorphic annotation requires a right-hand side at least as general as the declared
scheme. `emit_let` checks both sides one level inside the binding.

1. `Typing::open_poly` gives each declared parameter a rigid identity. It types the predicates in
   each bound and normalizes the bound under the preceding parameters. The declared requirements
   become assumptions for the right-hand side and the annotation's predicates
   ([Obligations under assumptions](#obligations-under-assumptions)).
2. A reference instantiates the source scheme under those assumptions. Its parameters are
   inference variables. The declared parameters stay rigid. For example, checking an identity
   function at `forall (I <: Int) I => I` gives `𝐼 <: 𝛼` at the input and `𝛼 <: 𝐼` at the
   result, where `𝛼` stands for the identity function's parameter.
3. `bind_poly_annotation` checks the inferred type against the completed declaration by
   subtyping. A `def` states its signature on the lambda itself, so its `Poly` has a hole for
   the body and takes the lambda's type.
4. The binding records the completed body and the declaration with its rigid parameters.
   `Typing::close_poly` leaves the parameter scope on every path. Each use instantiates the
   scheme independently. The coalesce walk assumes the declaration's requirements when checking
   the definition alone ([Specialization](#specialization)).

The declaration determines when to generalize. `Typing::written_scheme` generalizes a complete
declaration before emitting the initializer, so the constraints used to check it remain local
to the definition. Each trait supplies its own member bounds at instantiation. The scheme
retains any bounds the declaration adds.

A hole the initializer must fill delays generalization until after the subtype check. For
example, `forall (A) A => _` on the identity function then has result `A`. A slot already
anonymous in the source scheme supplies no constraint to a corresponding hole. An open
`requires` or `causes` clause always needs the initializer. The subtype check runs in every
case, including when the source and declared types agree up to renaming.

A polymorphic annotation requires a polymorphic right-hand side
([Polymorphic type annotations](../../../docs/chl-spec.md#polymorphic-type-annotations)).
Lowering refuses a call or a collection. Emission refuses a reference to a monomorphic binding
with `MonomorphicPolyBinding` or an annotation mismatch.

---

## Subtyping with a type parameter

`constrain_go` relates a type parameter `𝑃` by these rules:

| Constraint | Holds when |
| --- | --- |
| `𝑃 <: 𝑃` | always (the identity short-circuit) |
| an exact edge stated by `𝑃`'s bounds | always, when both sides are read in the same context |
| `𝑃 <: 𝑈`, `𝑈` not a variable | `𝐵 <: 𝑈` for `𝑃`'s bound or one of its upper bounds `𝐵` |
| `𝑋 <: 𝑃`, `𝑃` with lower bounds | `𝑋 <: 𝐿` for one of `𝑃`'s lower bounds `𝐿`, or `𝑋` is a parameter whose bound chain reaches `𝑃` |
| `𝑄 <: 𝑃`, `𝑄` another parameter | `𝑄`'s bound chain reaches `𝑃` |
| `𝑋 <: 𝑃`, `𝑋` concrete | never, unless `𝑃`'s lower bounds hold `𝑋` |
| a variable against `𝑃` | the existing variable arms |

For an indexed family, the solver first finds the bounds that apply at the actual
arguments. For both families and ordinary parameters, it tests competing bounds
against the existing constraints in separate cycle caches. Each trial follows the
bounds on the opposite side of a variable without adding new edges. A proof that
needs no further type information can discharge the comparison. A single remaining
candidate can constrain the variables. In either case the solver performs the full
comparison, including its kind and capability checks.

Suppose `F <: (0 => Int)` and `F <: (1 => Int)`, writing `0` and `1` for the
two singleton types. The call `apply(f, x)` can require `F <: (X => Int)` before
the argument `x` supplies a lower bound for `X`. Either proof could work, but
committing to one would restrict `X` to a single value.
Emission keeps `F <: (X => Int)` as a
`SubtypeRequirement`, with its substitutions, origins and the evidence needed
to retry it in the same scope.

When the definition closes, the solver retries its outstanding comparisons until
no further bounds propagate. The argument `1` rules out the proof for `0`. If
`X` still depends on a use of the definition, the inferred scheme retains the
comparison. A caller can even supply `2` if its function accepts `2` as well.
An exact annotation or a specialization must establish the comparison itself.
Several proofs can hold of the supplied value. The check can use that value
without adding a constraint to make one of the proofs hold.

A stated edge itself holds without recording it on a variable the bound names: a nested
rigid parameter bounded by an enclosing inference variable does not thereby escape into
that variable. The remaining bound and lower-bound rules are placed after the variable
arms and before the refinement arm,
so `𝑃 <: {Int | 𝑝}` reaches `𝑃`'s bound and `Int@1 <: 𝑃` under `Int <: 𝑃` reaches the
refinement arm through `𝑃`'s lower bound. `𝑃 <: {𝑃 | 𝑝}` stays in the refinement arm, which has no SMT
sort for a parameter and fails.

At a negative position where a single rigid parameter supplies the value, closure
has already checked each direct demand in the same scope against that parameter.
Their meet keeps the parameter. This happens before merging the demands structurally.
A callback can meet both arrow bounds above even when merging their domains and
results separately would fail.

`compact` treats a parameter as an atom (`AtomKey::Param`), so a parameter beside another
contribution at one position would collide as two bases do. `relate_params_by_bounds` orders them
through the bounds, before the position materializes:

- Of two parameters a bound chain or a stated bound relates, the join keeps the higher and the
  meet the lower: under `𝑈 <: 𝑇` the join of `𝑇` and `𝑈` is `𝑇`, whether `𝑈`'s bound, `𝑈`'s upper
  bounds or `𝑇`'s lower bounds state it.
- A join with no other answer is the least parameter stated above every contribution.
  Each parameter contribution must reach it through the declared bounds, whichever end stores
  each edge. The rest must be below one of its lower bounds up to refinements.
  Under `A <: 𝐵, Int <: 𝐵`, the join of `A` and `Int@1` is `𝐵`. The candidates are the
  parameters with stated bounds the run opened or re-minted (`Solver::stated_params`), since the
  join is the least type above the contributions wherever the position flows, and simplification
  may have merged away the variable a parameter bounds. Refinements are set aside because the
  merge keeps only those every contribution carries; each value reaching the position met the
  parameter's lower bounds when its edge was drawn. A meet is dually the greatest parameter stated
  below every demand.
- A meet keeps a parameter whose bound chain reaches a type below the other contributions: the meet
  of `𝑇 <: {at: Int, sku: String}` and `{at: Int}` is `𝑇`.
- Otherwise a bounded parameter is widened to its bound and the position merges without it, since a
  value of `𝑇`'s type is a value of its bound's: the join of `𝑇 <: {at: Int}` and `{at: Int@1}` is
  `{at: Int}`, and of `𝑇 <: Int` and `𝑈 <: Int` is `Int`.

An unbounded parameter has nothing to widen to and still collides, which is the error
[chl-spec.md, "Type parameters"](../../../docs/chl-spec.md#type-parameters) gives two parameters
with no common type. Widening at a meet never hides an error the program has: a position holding a
parameter lies in a definition checked alone, whose types are dropped, and every value reaching a
parameter's position was related to it through its bound when its edge was drawn.

An unbounded parameter also collides with a variable of a lower level, which stands for a type
chosen outside the parameter's definition: in `def outer(x)`, the join `y if c else x` inside
`def inner(T, y: T)`. Checking `inner` alone sees `x`'s variable flexible, and simplification
removes a variable that occurs at one polarity only, so the check reads the compacted term before
simplifying it (`refuse_param_joined_with_outer_variable`).

---

## Obligations under assumptions

An obligation's candidates are its trait's **instances**, the trait's **comparison rule** if it has
one ([type-inference.md, "A product is answered off the table"](type-inference.md#a-product-is-answered-off-the-table)),
and its **assumptions**: the requirements of the `requires` clauses in scope where it is minted
(`TraitObligation::assumptions`). `emit_let` puts a `Poly`'s requirements in scope over its
right-hand side (`Typing::with_assumptions`), and `require_trait` gives each obligation those about
its trait. A contribution matches the assumptions stating it at that position. Product
comparison uses canonical record field order (`Type::canonical`).

A declared bound can also put the operand at a parameter named by an assumption. Under
`Int <: T` and `p: Addable(T, A)`, a value `y: A` makes `0 + y` use the same proof as
`x + y` with `x: T = 0`. A bound on a refinement alone only covers that refinement.

An exact proof has priority once **all** operands match. For example, the `Int` in `0 + y`
also fits `Addable(Int, Int)`, which `y: A` rules out. Narrowing retains both possibilities
until the other operand arrives. When the definition closes, a surviving exact proof wins.
If the only proofs left need widening and disagree on a requested associated type, the
definition needs a more precise operand annotation.

A stated requirement can use the same type parameter at several positions, as in
`Addable(T, T)`. An unquantified assumption over two rigid parameters answers those positions only when
the declared subtype bounds prove that the parameters denote the same type. This comparison
uses the shared type slot before the positions receive their lower bounds.

A nested generic definition inside a specialization may state a requirement on an enclosing
parameter's inference variable. When the requirement enters the body's assumptions,
`ParameterScope::read_assumptions` reads any settled ordinary parameters at their resolved
types, with outer refinements removed. The read also reaches those variables inside structural
operands. The requirement stored in the nested definition's scheme keeps the live parameters.

A product of a generic use's variables, `{?𝑡, ?𝑢}` for a call of a definition requiring
`Equatable({𝑇, 𝑈}, 𝑉)`, arrives when the use is instantiated, before its components have bounds,
so it states no assumption by equality. Where exactly one assumption states a product of its
shape whose components it can become, each variable component is related both ways to that
assumption's component, and the product matches it
(`TraitObligation::sole_assumption_it_can_become`). With more than one, nothing is committed.

A contribution arriving at a position narrows every kind of candidate:

| Contribution | Instances | Comparison rule | Assumptions |
| --- | --- | --- | --- |
| a base | keep the rows with that base there | ruled out | keep the rows stating the base or a declared supertype there |
| a type parameter with a matching assumption (`narrow_param`) | all dropped | ruled out | keep the rows naming it or a declared supertype there |
| any other type parameter | its bound is offered in its place; with no bound, `MissingRequirement` | as for the bound | as for the bound |
| a product | all dropped | applied, or pending while an assumption states the product | keep the rows stating that product there |

A family result can reach a parameter chosen outside its indices at a declared upper bound.
For instance, a loop updates an accumulator of type `T` with `p::Output` at each key.
The clause `p::Output <: T` places every result below the same type. The solver applies the
bound at the actual indices and checks that the bound itself fits the outer scope. An invariant
collection domain still needs the reverse comparison too.

A **family application** `V(t)` an assumption names answers as a parameter does, through a
quantified assumption (`narrow_family`): matching an application determines the binders its
operand reads. Other binders remain quantified until contributions at other operands determine
them. `forall (a: A, b: B) Addable(V(a), W(b))` is read at `V(x)` and `W(y)` collectively.
Matching also reaches applications inside nominal arguments. Repeated occurrences of a binder
must name the same term. Associated types are deposited once every binder is determined.
The terms are read where the operand stands: a watch carried down a variable-to-variable edge
records the edge's substitution (`TraitObligation::frames`), and an application arriving at the
variable below is renamed through it before it is offered (`deliver_in_frame`), as a reset copy's
redelivery renames what it reads.
A variable standing for another with the same binders in scope, an extrusion proxy
(`constrain::copy_watches`) or a specialization's copy (`scheme::freshen_watches`), is read in the
original's frame (`TraitObligation::copy_frame`). A loop's group reached through a dependent
application, `(__arg: K) ⇒ V(__arg)` discharged to the key, so arrives as `V(key)`.

Every later application then arrives at the same terms or holds another value. Two applications at
different terms have no join but the bound on the family's values, as two type parameters have
none but their bounds. With no bound, one arriving at other terms is `ConstrainError::NoJoin`,
reported as the incompatible lower bounds coalesce would find. With a bound, the operand is the
bound, which the assumption does not describe, so an obligation reached by an application of a
bounded family holds the answer read at its terms, per operand (`traits::Held`), rather than
depositing it. An application at other terms offers the bound in its place, and the answer at one
set of terms is deposited once every application has arrived (`settle_held_answers`): when the
definition declaring the family closes, after its right-hand side and before its deferred method
calls are closed (`Typing::close_poly`), and after a specialization's copies are
redelivered. A definition with an emission error discards the answers for the families it
declares. Its constraint graph can still name a binding whose definition failed.

So a requirement covering an operator on a bounded parameter answers it before the bound does. The
obligation fails when no candidate is left. A failure that leaves only assumptions reports what
they accept: `operand 2 is Int, but the only type accepted there is T`.

The comparison rule waits while an assumption states the product (`ComparisonRule::Pending`), and
applies once none does. Applied, it would bound every operand by a product, which an assumption
relating the product to a type parameter does not state: under `requires Equatable({T, U}, V)`,
`a == b` with `b: V` is answered by the assumption, and the rule's bound would demand that `V` be
a pair. The conditions the rule mints start from the same assumptions as the obligation, so
`Equatable({T, U}, {V, W})`, lowered to `Equatable(T, V)` and `Equatable(U, W)`, answers each
field's condition.

Instances and assumptions contribute the associated type on which the surviving rows agree. A
refining operator also requires agreement on its value predicate. The associated type can be a
parameter, so `x + y` under `requires a: Addable(T, T)` gives the
member parameter `a::Output`, below `T` where the clause bounds it `a::Output <: T`. An assumption
of an unnamed requirement leaves the position open in the body.

The sweep of [Requirements are read together, once](type-inference.md#requirements-are-read-together-once)
skips an obligation that still holds assumptions: its operand is a parameter, which the sweep's base
intersection cannot read.

### Lowering requirements

`lower_named_requirements` resolves each requirement against the trait table
(`lower_trait_type`): the name (a trait the module declares, or one a `use` name reaches, the
prelude's included), the operand count, and each associated type by name (`Trait::assoc_named`).
Refinements are stripped
from every operand, since an instance matches a base whatever its refinements. A requirement states
nothing of what its trait requires of every instance, so a definition under
`requires Ranked(T, T)` that uses `Same(T, T)` states it too. A named requirement, `a: Area(S)`, is
also returned with its name at the types the clause writes, for `a::f` in the body. Where the clause
belongs to a definition with parameters (a `def`, a `forall`, an instance's head, a trait
function's signature), a named requirement mints a member parameter for each associated type its
trait declares, and a bound item `a::Output <: 𝐵` gives that parameter the kind `SubtypesOf(𝐵)`; a
trait function's signature takes no bound yet. A bound with no parameter in it that no instance
accepting the operands meets is refused (`check_bounds_satisfiable`). An instance's member
parameters join its head's variables (`TraitInstance::params`), with their bounds in
`TraitInstance::bounds`, which selection checks against the condition's settled associated types.
`lower_requirements` lowers a clause that names none, an instance function's restated one.

The trait premises of a function scheme share the binder of its codomain. A premise's type
operands read the function's formal parameters at the same positions as the result does. A
member produced by the premise is represented as an application of a type family at those
positions. The source writes `j::Output` because the requirement supplies the arguments in
that scope. The function body checks under its formals. At a call, the premises use the actual
argument through the same substitution as the result type.

A subtype item outside `forall` bounds a type parameter of the definition (`bound_type_param`):
`L <: P` adds `L` to `P`'s lower bounds, and `P <: U` gives an unbounded `P` the kind
`SubtypesOf(U)` and adds `U` to a bounded `P`'s upper bounds. Between two parameters the later one
is `P`. Either side naming a parameter declared at or after `P`, a hole, and an item bounding no
type parameter are refused. A function type's clause parses the item too,
and `split_forall_clause` moves it to the `forall` it belongs to.

- **Products of one shape** are read through the comparison rule, the one instance a product
  satisfies the trait by: the requirement states the trait of each field's components, paired by
  field name. `Equatable({T, U}, {V, W})` lowers to `Equatable(T, V)` and `Equatable(U, W)`.
- **A product against a type parameter** is kept as written, since a use can instantiate the
  parameter at a product of that shape. One where the parameter occurs inside the product is
  refused: no finite type satisfies it.
- **Otherwise** every operand must be a type parameter or a base type, and the requirement must fit
  some instance: each base where the row has it, associated types included, and each parameter
  standing for one base throughout. A requirement on bases only is checked and dropped, unless it
  names associated types, which each use then reads off the instance.

Any other requirement is refused at the requirement, since no use could satisfy it. `Transaction`
is refused until
[chl-spec.md, "8.7 Transactions as contextual parameters"](../../../docs/chl-spec.md#87-transactions-as-contextual-parameters)
is implemented. For the check that every parameter is determined, a member parameter of a
requirement whose operands are determined counts as determined, and so does a parameter a hole in
a member's bound became, and a parameter whose lower bounds name only determined parameters.

A wildcard clause retains its family and exclusions. In `Effect except Raise(T)`, each call
substitutes its own `T` in the excluded type. An inferred trait requirement's associated
effect takes its value from the instance selected at that call, including when a method call
waits for the type of its receiver. A handler on the path from the requirement to the
result filters the selected effect just as it filters an effect supplied by a callback. A bound
excluding transaction commits still allows the instance to raise an integer. A bound excluding
`Raise(Int)` makes an otherwise unreachable `except Int` an error at the definition.

### Bounded associated types

A trait's associated type may carry a bound (`TraitDecl::assoc_bounds`), `Size <: Int`.
`Iterable`'s `Elements` is bounded `<: _ |=> _`. A bound may name the trait's operands and its
other associated types, and a bound naming the type it bounds is refused where the trait is
declared. The bound holds in three places:

- **An instance.** An `instance`'s choice of the type must be below the bound, with the
  instance's operands and other choices substituted into it, as far as their forms decide
  (`may_be_below` in `lower/traits.rs`): a function where the bound is one, its domain compared by
  its kind's variance (a compute domain contravariantly, a data domain both ways), the base or
  nominal type the bound is. A refined bound has no instance yet, since a choice carries no
  refinement.
- **An obligation.** `prepare_trait_obligation` allocates positions for the associated types the
  call requests and those the declaration's bounds constrain or read. `emit_trait_obligation`
  installs the bounds at the obligation's own operand and associated variables. Positions used
  only to check those bounds are absent from the obligation's exported requirement. The bound's copy
  declares its own term binders, including a new binder for each unnamed function layer. An
  index under the bound then ranges over the domain of this obligation. Substitution preserves
  the binders of the types supplied for the trait's operands and members.
- **A requirement.** A member parameter the clause does not bound takes the trait's bound at the
  requirement's operands and member parameters (`bound_members_by_their_trait`), and an unnamed
  requirement gets a member parameter, spelled `_::Name`, for each associated type its trait
  bounds and each one such a bound names. A collection with an anonymous domain keeps its holes
  beneath its own binders. Other holes become parameters of the definition, spelled `_𝑛 of 𝑚`
  after the member `𝑚` they bound, and precede that member in declaration order.

Scheme generalization omits a member that has only the trait's bound and that the rest of the
checked type never reads. A call still checks the trait's bound on the selected instance.
When re-emitting a requirement, its operands provide types and its associated bounds receive
types. They elaborate function kinds and capability clauses in these positions just as the two
ends of a subtype premise do.

The collection rule is a candidate beside the rows when a requirement is checked for
satisfiability (`Trait::structural_rule_admits`), as it is at inference: a requirement of
`Iterable` on a type parameter is satisfiable by a structural collection whatever instances the
module declares.

---

## Instantiation

A variable that reads a generalized binding instantiates its `PolyType`. The binding shares
that type across uses. Each use substitutes its own parameters and binders throughout the
body and premises (`SchemeUse`). The solver receives each subtype premise in turn, with
its guard and substitutions. A variable that reads a monomorphic binding has the
binding's type.

An unannotated alias of a generalized name shares its scheme if the reference has no
ascription or narrowing. An annotated binding exports its own declaration. It can promise
less than the initializer provides, for example by allowing an additional effect.

1. Each type parameter above the scheme's cutoff maps to a fresh variable `𝛼` at the use's level,
   in the use's telescope, through `FreshenCache::params`, and the body freshens through it. A
   family parameter's replacement is a `Type::Family` over the index domains in the scheme's
   declaration. A fresh variable stands under the family's binders. An ordinary parameter's
   replacement is that variable alone. Applying the family substitutes its binders by the
   application's terms. A rename suspends on the variable, and the bounds the suspension receives
   reach it through the rename. Freshening a codomain that holds a family application opens it at
   the function's binder so the application's terms can name that binder.
2. For each parameter with bound `𝐵`, the arm records `𝛼 <: 𝐵[𝛼/𝑃]`, the bound freshened through
   the same cache, `𝛼 <: 𝑈[𝛼/𝑃]` for each of its upper bounds `𝑈`, and `𝐿[𝛼/𝑃] <: 𝛼` for each of
   its lower bounds `𝐿`. A family's bounds relate family types pointwise, over the same index
   domains. Both forms are subtype premises. Instantiation produces them through
   `FreshenCache::parameter_bounds`.
3. For each requirement of the scheme's `requires` clause, the arm calls `require_trait` over the
   substituted operands, then records `𝑜 <: 𝛼ₒ` from the obligation's associated variable `𝑜` to
   the substituted associated type. A quantified requirement is renamed to binders of the use's
   own, including references to earlier binders in their index types
   (`TraitRequirement::with_binders_named`). The use checks the requirement with those names
   bound at their index types (`require_stated`), so its refinements can read those types and
   nothing the use passes constrains the indices.

A failure in 2 or 3 is blamed on the use, with a secondary label at the bound or the
requirement as written
([diagnostics.md, "Secondary labels"](diagnostics.md#secondary-labels)), the error shape
[chl-spec.md, "A use that checks compiles"](../../../docs/chl-spec.md#a-use-that-checks-compiles)
states.

---

## Specialization

Graph specialization and re-emission allocate their own parameter values
([Instantiation](#instantiation)). Re-emission retains the written parameter declarations and types each
parameter's bound under the preceding parameter values, as the generic check does
(`InferCtx::written_parameter_bounds`). Its bound edges constrain the parameter value at its
own index binders (`ParameterValue::bound_edges`). A written application of an inferred family
is substituted after emission of its arguments, before the annotation's binders close.
Neither the bound variables nor their recorded constraints from the generic check are required
for this form of specialization.

A specialization clone using graph freshening is freshened with `FreshenLevel::Preserve`, and the
level of a parameter says whose it is, relative to the cutoff:

| Parameter | Freshened to |
| --- | --- |
| at the cutoff's next level: the specialized binding's own | a fresh variable at that level |
| deeper: a definition's nested in the clone | a new `TypeParam`, at the same level and with its bound and stated bounds freshened |
| at or below the cutoff: an enclosing definition's | itself |

The clone's pin against the use's instantiation type ties each fresh variable to the use's types
where the parameter stands in the signature. When the body names a requirement's members,
specialization emits the requirement over those same fresh variables. As at a call, the
requirement's proof defines its associated types by equality and supplies its associated
effects. For example, the instance that answers `t: Take(T)` supplies the allowance
`t::Writes` in the specialized body. Once the pin supplies the argument types,
the solver matches the selected instance head against the concrete operands.
For `Carries(Pair(A, B))` with `Limit = A` and `Item = B`, this gives `Item <: Limit`
the meaning `B <: A` at the supplied types. An open operand keeps its inference
variable and the obligation watches it.

A `Poly` with a body binds at its annotation. The clone must be below the instance
of that annotation at the use ([type-inference.md, "Specialization scope and
lifecycle"](type-inference.md#specialization-scope-and-lifecycle), step 5). Where a type
parameter occurs only in a bound, as for `x <: T`, its variable takes the types flowing in through the pinned
parameter. No per-use table is kept: cloning re-mints node identities, so a table keyed by a use's
`NodeId` would miss the uses inside a clone.

Each of the binding's own parameters with a bound is below it in the clone, `𝛼 <: 𝐵[𝛼/𝑃]`, below
each of its upper bounds, and above each of its lower bounds, `𝐿[𝛼/𝑃] <: 𝛼`, as at an
instantiation. The definition checked alone discharges an edge through a parameter's bound without
naming the parameter: `a.at` on `a: T` with `T <: {at: B}` relates `B` to the projection and not
`T`. A parameter that stands only in another's bound, `B` there, reaches the use's types through
this edge and no other. It is decided under `NoScope`, as the outward pin is.

Each use substitutes its own types, so an error that only the opaque parameters expose, such as
two unrelated parameters meeting at one position, never shows in a clone.
`coalesce_generalized_let` checks every definition alone once its last use is specialized, with
its parameters opaque
([type-inference.md, "Checking a definition alone"](type-inference.md#checking-a-definition-alone)),
and that check is what reports such an error.

A call checked inside a generic definition uses its instantiated scheme. The caller's
parameters stay opaque while checking that definition. When a concrete use needs a
specialization, its body is emitted at the definition's level with fresh parameters.

An obligation copy holding an assumption about the specialized binding's own parameters alone is
reset to its trait's instances and the assumptions it still needs
(`TraitObligation::reset_for_specialization`), and is redelivered its operands' lower bounds once
the clone is pinned (`redeliver`). That assumption is dropped. One that also names a nested
definition's parameter is the only row answering that parameter, so it is kept: its own
parameters freshen to the clone's variables, which the pin ties to the use's types, and before
redelivery each is replaced by the base it resolves to (`settle_assumptions`), since an
assumption is matched by equality. A copy whose rows are all kept is not reset: they answer it as
they answer the definition's own obligation, and redelivering one would deposit the nested
definition's associated types into the clone's variables, which sit below that definition's
level. Freshening writes bounds directly and so does not deliver; the redelivery, which reads the
bounds transitively, replaces it. That a reset obligation resolves
follows from the use having satisfied every requirement at the same types; one that did not would
be an error the definition alone does not raise, which is reported at the use.

Instantiation allocates an obligation for each scheme requirement in the caller's assumptions.
It does not copy the definition's narrowed assumptions or candidates. Specialization clones
that copy solver state still use the reset and redelivery described above.

The binding's own parameters are known by identity, the ids of its annotation's parameters
(`SpecializeFrame::own_params`, carried to freshening as `FreshenScope::Specialization::own_params`), not by level:
a sibling definition's parameters can sit at the same level, and an obligation copied from its body
must keep its rows. The rows a copy keeps can name a definition nested in the clone, whose
parameters the clone re-mints, so they are freshened through the same cache
(`TraitObligation::map_assumptions`).

---

## Where a polymorphic type may appear

A `Poly` reaches the solver only as a binding's annotation: emission opens it and the `Var` arm
instantiates it. Lowering refuses one inside another type, which the spec leaves **[Open]**, so
`constrain_go` never meets a `Poly`, and `compact`, `extrude` and `spec_key` treat one as
unreachable.

A Module-type member check, once modules land, is the same check as a binding's annotation: the
argument member's contract, written or inferred, is checked against the parameter's member type
as a right-hand side is checked against its `Poly`
([Checking a binding against a polymorphic type](#checking-a-binding-against-a-polymorphic-type)).
Members resolve statically to their binders, so no Module type flows through inference variables,
and no subtyping rule between two `Poly`s is needed.

After inference, a generalized type can sit inside another type: an applied `const`'s domain is its
argument's type, generic or not, and a product of morphisms holds each component's own type
([Generalized types](#generalized-types)).

---

## Generalized types

Lambda elimination is lambda lifting: one point-free morphism serves every value of a parameter it
eliminated. A use's type written under that parameter can name it, as
`sum : ({0..4 | key(__elem) == 𝑘} ⤇ Int) ⇒ Int` names `𝑘` once no binder of `𝑘` encloses `sum`.
`generalize::generalize_out_of_scope` rewrites each type that names a binder out of its scope, after
lambda elimination, after loop recognition, and after planning:

- A part of the morphism's input that names the binder becomes a **generalized parameter**, bounded
  by the part's base: the part without the refinements that name it, where a refinement that is a
  conjunction keeps its conjuncts that do not. `∀ (𝐷 <: 0..4). (𝐷 ⤇ Int) ⇒ Int`. A generalized
  parameter is a `TypeParam` with `generalized` set, at level 0. A `Poly` is generalized when it has
  parameters and all of them are (`PolyType::is_generalized`).
- A sum's candidates are parts of its type like any other, so a candidate naming the binder is
  generalized: `box` of a filter reading `𝑘` is `∀ (𝐷 <: 0..3). (𝐷 ⤇ Int) ⇒ Σ (σ : [𝐷]). (σ ⤇
  Int)`.
- A witness projection read through a term out of scope ranges over the witness's kind, bounded
  only where the kind is `SubtypesOf`. A candidate of the kind that names the binder is bounded by
  its base, as a part is. A parameter with no bound is below nothing but itself, which
  is all a body generic in the choice of a sum's domain needs: instantiation replaces the parameter
  before operator conversion reads an extent off it, and conversion reports one that reaches it as
  unsupported. A part whose base still names the binder does not generalize, and the program is
  reported as unsupported.
- The output's part spelled as an input part takes that part's parameter. A value fact the output
  states about the binder is dropped. A refinement naming the binder on a collection's domain that
  no input part determines does not generalize: the morphism depends on a value its input does not
  carry, which the pass that built it has to pass in, and the program is reported as unsupported.
- A collection, a data function, is not generalized: its domain is its data.
- A variant constructor and `map_domain` state their output, so their types are generalized over
  the output's parts as well, which a use fixes from the type it is stated at.
- An applied `const` or `map` is stamped at its instance, the argument's type to the
  application's, each generalized on its own.
- A quantifier over a curried function's codomain, or over a product's components there, moves
  outside the function where its bounds do not read the function's binder.
- A `let` or `letrec` binder's type is the morphism its definition is, and is generalized as that
  type is: an inner loop's history over rows whose domains read the outer loop's position.

A part that also reads binders of the type's own, positions of the collection the morphism
receives or earlier components of a dependent tuple, is a type per value of those binders. Its
parameter is a **family**: it takes one argument per such binder (`TypeParam::arity`), and each
occurrence is a `Type::FamilyApp` applying it to them, rendered `𝐷₁(𝑘)`. `uncurry` over rows whose
inner domains differ is stamped
`∀ (𝐷, 𝐷₁(_)). ((𝑘 : 𝐷) ⤇ (𝐷₁(𝑘) ⤇ Int)) ⇒ ((𝑘 : 𝐷) × 𝐷₁(𝑘) ⤇ Int)`. The type is generalized
with its binders read by name, function binders and tuple components alike, so a part stated under
two binders spelled alike is one part. A refinement reading the type's own binders and nothing out
of scope stays outside the parameter, around its occurrence. A binder spelled like a name the type
also reads free is renamed apart first, so the two stay distinct.

Matching and alignment walk the two types together through `pairing::paired_parts`, which states
the positions two types share for every shape of type, a function's Σ candidates among them, and
the binders each side puts around a position. A shape the walk does not pair is a leaf, a
refinement or a generic type, which the walk handles itself.

Constructor generalization uses the same handling of type binders, including data functions
nested in variant payloads. Abstraction updates ordinary held type slots as their binders'
types change. A held `Cast` transports its value and the annotations in its filter predicates.
Its target retains the filter, and both stored types are reconstructed from the transported
value by the same rule as cast canonicalization. Replacing the computed domain with a parameter
would remove the filter. A domain that still names an escaping binder through that computation
becomes a parameter or family whole.

Check instantiates a generalized type where it is used: at a chain edge from the codomain before it,
at a chain's head from the chain's input, and at an application from the argument
(`generalize::instantiate`). It matches the type's domain against what it receives, with every
binder of both read by name, and closes the result again. Each binder of the generalized type is
paired with the binder of the received type at the same position, and so is each candidate of a sum.
A sum over one candidate is the instance whose every candidate is that one, `Σ (σ : [𝑋]). σ ⤇ 𝑉`
being `Σ (σ : [𝑋, 𝑋]). σ ⤇ 𝑉`: a planned conditional that kept one arm hands a consumer stated over
every arm that arm's sum. Planning keeps every arm of a conditional or exactly one, and a received
sum over any other number of candidates fails the match loudly, since its candidates' positions are
unknown. A family applied to binders of the generalized type is bound to the type received there,
over the binders they pair with, and an application in the generalized type is that type with those
binders discharged to its arguments. Two
applications of one family are one type where they apply it at the same values, and an application
is below what the family's bound is below. A parameter bound to a type is matched through its bound
too, against that type's structure, or against its bound where the type is itself a generalized
parameter: in `∀ (𝐷 <: 0..8, 𝑃 <: ((𝐷 ⤇ Int), 𝐷)). 𝑃 ⇒ (𝐷 ⤇ Int)` the input fixes `𝐷` only through
`𝑃`'s bound. A bound that is a bare parameter fixes nothing. A parameter the input does not fix
stays generic: the morphism is read at its body, and the result is generalized over it again. A
generic node is checked at its body, and so are its other type slots: a nested `Transact`'s
parameter is read at its body, and its source is instantiated at the parameter's enclosing
component. Subtyping aligns a generic side with the other first (`generalize::align`), its
parameters renamed apart from those the other side reads, and aligns the instance's own generic
components in turn, as a pair of generic morphisms has. A builtin's type is trusted whole, except
that `unbox`'s own rule reads a generic type at its body. Op-conversion bounds a sum's keys by its
candidates' key types, and a generic candidate's by its bound's. After
loop recognition and after planning, `close_free_params` wraps each type slot a rebuild left reading
a generalized parameter that nothing binds. Loop recognition reads a generic history at its body and
builds the `Transact` from its parts, reading the writer's parameter, which the source slot's own
type states, in the history's parameters (`generalize::renamed_by_match`).

---

## After inference

A `Poly` or `Param` the program wrote that survives inference is a compiler defect.
`collect_type_errors` reports one at every strictness, as it reports `Hole`, and admits a
generalized parameter and a `Poly` over generalized parameters alone. A specialized binding
is rebuilt as monomorphic `let`s, so its `Poly` annotation leaves with it. `Display for Type`
renders a `Poly` in the spec's notation and a parameter by its spelling. `hash_type_in` hashes a
parameter by its spelling, as it hashes a channel domain, since an identity is per-compilation; no
hashed tree holds one after inference.

---

## Printing an inferred polymorphic type

A generalized binding has one `PolyScheme` over its checked type and the residual constraints
it reaches. The module interface retains that type as `Type::Poly`, including the native
premises. The printer assigns names to declarations in their lexical
quantifiers. It reads neither the solver that checked the definition nor a solver that
instantiates it.

Scheme reduction composes ordinary bounds on associated types. With
`r::Output <: T` and `T <: B`, the requirement can state `r::Output <: B` when
these are the only uses of `T` and the replacement preserves its kind constraints.
A covariant result that receives only `r::Output` uses the associated member
when it has no independent kind constraint. The trait's declared bound can
discharge an upper bound on that result. A projected associated demand likewise
leaves the scheme when the declared bound proves it. When elaborating a bound
introduces type or function-kind parameters, the reducer can remove their
declarations together with the bound if their kind constraints still match
the declaration and all of their uses are in the part being removed.
When the only use of a written member parameter is its associated position,
the scheme can carry its written upper bound directly at that position.
When the member alone supplies a parameter constrained by several upper
bounds, the reducer can discharge the bounds proved by the declaration
while retaining the others.

The bound reducer checks scope and independent reads before substituting a
parameter. It follows a chain at the use that triggered the replacement.
Then it reconsiders the retained constraints. A successful round removes a
parameter or names a previously unnamed associated member.

A generated parameter with an unquantified bound follows the parameters named by
that bound, including any context or effect families. This lets the same declarations
serve as a written annotation. A comparison of two parameters can belong to the later
one in either order.

CHL does not express every native premise. Where a type retains native kind or capability
relations, the diagnostic notation writes those declarations and relations explicitly, with
accepted and provided capabilities named at their type positions. This notation is not a CHL
annotation. The absence of a constraint from the source grammar does not permit omitting it
from a displayed contract. Minimization of the scheme also reduces what its presentation
must state.

For a reference to a generalized binding, an annotation mismatch shows that same
`PolyType` (`InferCtx::referenced_scheme`). The reference must still have the binding's
type. A match arm that narrows it, for example, can give the reference a different type.
Checking the annotation can fail while proving a premise at the annotated inputs,
before the result types meet. The diagnostic includes the failed premise and points
to the annotation.

An annotation mismatch can occur before a type has been generalized. The live diagnostic
projection (`poly_for_display`) compacts that type for a message; it does not produce the
scheme a call instantiates. The following rules describe that projection.

For a partially annotated type, the diagnostic projection starts with the written parameters
in declaration order. Each inferred type or capability parameter follows them. In `def apply(A, f, x: A) => Int: f(x)`, the callback accepts the same `A` as `x`, and its
effects vary at each call. Written requirements occupy the first slots so that a proof in the
body refers to the same requirement when the scheme also infers one.

- **One term.** The type is compacted together with the operands and associated types of every
  obligation watching a variable it reaches, and the positions of each conditional ordering
  requirement, so a variable is one identity across the body and the requirements. An operand
  stands at a positive position: values flow into it, and the operator's own operand variable is
  reached only through what flows in. An associated type stands at a negative one, the domain of a
  function: `r::Output <: T` states what the body demands of the instance's type, and a demand is
  read from above. An ordering requirement's positions are a collection's domain and stand at
  both polarities.
- **Polarity-correct.** Compaction does not fall back to a variable's upper bound at a positive
  position, so a demand is never shown as a value.
- **Both ends of an edge.** Inference records an edge between two variables at one level on both
  of them, the receiving end as incoming variable adjacency. A parameter is named by which
  variables stand together, so the rendering reads the variables below a variable at a positive
  position and above it at a negative one. Without them an `Orderable`
  obligation's operands, which the loop's positions are below, print as parameters of their own.
  An edge across levels stands on the deeper variable alone: a shallower variable's bounds name
  no variable that generalization may quantify.
- **Invariant positions.** A data function's domain is one type at either polarity, so compaction
  reads every variable on either side there, and simplification merges the variables standing at
  one such position. A group standing at one invariant position and nowhere else relates nothing
  and goes as a polar-only variable does.
- **Associated types.** Where an associated type's slot holds one variable alone, the variable
  stands nowhere else among the requirements, and every position holding it holds nothing else,
  it is the associated type, and the type writes `r::Output` in its place, a member parameter with
  no clause of its own: `def add(a, b): a + b` prints as
  `forall (A, B) {A, B} => r::Output requires r: Addable(A, B)`. A variable joined with another
  type stays a parameter, even where what is joined is a deposit every instance the definition
  sees agrees on, which is no fact of an abstract `r`
  ([type-inference.md](type-inference.md), "What an obligation determines").
- **Unboxed elements.** The rendering can name an element demand on an open collection
  when the demand holds over its whole domain and reads no chosen witness. The domain is
  printed as `_`. A demand on a particular selected value remains a constraint on that view.
- **Settled requirements.** An obligation the body has answered at operands no use gives a value
  is no requirement (`settled_obligations`). A use gives values to the variables at the type's
  argument positions and to the enclosing scope's. A value given to a variable reaches the
  variables above it, the positions a structural bound of it receives into, and, once it reaches
  an operand, the obligation's associated types. `def count(xs): n := 0; for x in xs: n := n + 1;
  n` answers `Addable` from `0` and `1` alone, so it prints as
  `forall (A, B, C) A => Int requires r: Iterable(A), r::Elements <: B |=> C, Orderable(B, B)`
  rather than with `r1: Addable(C, Int)` and `n`'s type a parameter.
- **Parameters.** Each variable above the cutoff that survives simplification becomes a parameter,
  named `A`, `B`, … in order, skipping a spelling a type parameter in the type already has. The
  order puts each parameter after the parameters its bound names, as a written `forall` must
  ([chl-spec.md, "Kinds and bounds"](../../../docs/chl-spec.md#kinds-and-bounds)), and is
  otherwise the order of first appearance, so a printed type can be written back as an annotation.
  A position no variable and no type reached is a parameter of its own.
- **The enclosing scope's variables.** A variable at or below the cutoff is one type of the
  enclosing scope, so it is pinned against polar-only elimination and stays a variable, which
  `chl_print` writes as `‹?𝑛›`. Under `def outer(y)`, `pick: forall (T) T => T = \x -> y` reports
  `\x -> y` as `forall (A) A => ‹?𝑛›`.
- **Predicates.** The types inside the result's refinement predicates are resolved when the error
  is raised, as `coalesce_for_error` resolves them, so `chl_print` can tell a read of a collection
  (`ys[_]!`) from a call. A refinement remains on its position when the base of that position
  becomes a type parameter. The position also keeps the definitions the predicate reads.
- **Bounds.** The type beside a parameter at a negative position is its bound. A parameter that
  occurs once was eliminated by simplification, so its bound is written inline:
  `def at(a): a.at` prints as `forall (A) {at: A} => A`, and `def both(a): (a.at, a)` as
  `forall (A, B <: {at: A}) B => {A, B}`. An open tuple is the exception: it is written only as a
  bound ([chl-spec.md, "Tuple width"](../../../docs/chl-spec.md#tuple-width)), so a position
  holding one is a parameter of its own bounded by it, and `def first(t): t.0` prints as
  `forall (A, B <: {A, ..}) B => A`.
- **Requirements.** Each obligation becomes a requirement unless the definition answered it:
  every operand is concrete, or it is a settled requirement (above). Refinements are dropped,
  since an instance row matches a base whatever its refinements. An obligation a product answered
  is stated by its components.
- **Joins.** A join at a positive position is a parameter its operands are stated below, after
  the parameters they name: `def f(c, a): a if c else 1` prints as
  `forall (A, B) (Bool, A) => B requires A <: B, {Int where _ == 1} <: B`. Each join of one set of
  variables and one type is one parameter, wherever it stands.
- **Meets.** A meet at a negative position is dually a parameter its operands are stated above:
  where two variables meet, `C` under `C <: A, C <: B`.

An obligation's requirement names every operand, including an operand the body type does not
reach directly. The diagnostic projection reads those positions; generalization records the
actual requirement's operands as premise types.

### Instantiating an inferred contract

The type of a checked definition is a root of the solver's constraint graph. The binding
quantifies the variables above its level. Generalization eliminates internal variables
whose constraints admit a type in the remaining graph; a use instantiates the residual
constraints into its own graph. Captured variables remain shared where they stand.

An internal variable occurring only in identity-frame subtype relations and with one
lower bound can take that bound as its type. In
`A <: v <: B₁, ... , v <: Bₙ` there is such a `v` exactly when
`A <: B₁, ... , A <: Bₙ`. Dually a single upper bound can supply the variable.
The variable and its representative must have the same level, telescope and witness
scope, and the representative must continue to reach the variable's kind constraints.
Every occurrence other than an ordinary identity-frame edge keeps the variable in that
graph reduction. The elimination rewrites the endpoints of the remaining edges and conjoins
their records.

The remaining type variables become parameters. A variable under value binders becomes a
family over their index types. The residual subtype graph reduces to a basis with the same
reachability within each context. Trait requirements state the actual operand and associated
types, not the candidates that were narrowed to answer them. Kinding premises state a type and
its required kind. Generalization reads the checked graph, not the definition's expressions.

A generated type parameter that occurs once in a contravariant position in the scheme's body
and has only an unconditional upper bound can be replaced there by that bound. Every argument
admitted by some instantiation of the parameter is admitted by the upper bound, and the upper
bound itself is a valid instantiation. A covariant position uses a sole lower bound by the dual
rule. The replacement covers the parameter's function kind and reads only names in the
definition's scope. A kind constraint or witness placement that needs the original parameter
keeps it in the scheme.

A parameter's declaration can already state a comparison that survives projection.
For example, if the argument type `X` in `F <: (X => Int)` becomes the singleton
type `1`, the declared bound `F <: (1 => Int)` proves the comparison. This uses
the whole type, including its capabilities. Two occurrences of a hole or an open
capability clause can receive different solutions, so their spelling cannot
establish that equality.

Generalization reduces the scheme to a fixed point. Substituting a bound can remove the last
use of another parameter. Discharging a trait requirement can expose a sole bound. Each round
uses the current comparisons, kind constraints and requirements. A substitution takes effect
before the next choice of bounds. Generalization keeps the evidence for a default function
kind until the remaining bounds have been checked against it.

In `L <: A <: B <: U`, suppose that the private parameters `A` and `B` have no other uses
and both bounds of each parameter can supply its kind. Generalization considers both bounds
when ordering the declarations. A definition can use only earlier parameters in that order.
For closed `L` and `U`, the substitutions `A = L` and `B = U` leave `L <: U` in every
ordering of the three premises. Mutually recursive equations under local definitions stay
as comparisons.

A binding's scheme holds a `PolyType`. Each subtype premise holds a lower and an upper `Type`.
A pointwise premise binds its indices once over both endpoints. The comparison can use facts
from the index types. An index type may read earlier binders in the premise's telescope.
A lexical name supplies one index. A result barrier's private-name list scopes its result check.
A private name indexes a family where a retained constraint or index type reads its value.

A quantified requirement can hold vacuously. Dropping an unread binder generally needs
evidence that its domain has a value. For example, two unused binders of the same unknown
type can share one value, but dropping both would assert the requirement even when the type
is empty. Generalization works backwards through the binders of a trait or ordering
requirement. It retains the binders that supply each value and those their domains read.
A collection and one of its keys can supply a value of the lookup result type.

A trait's bound on a collection member supplies its data shape in the scope of the
requirement. A comparison can use that shape when it binds the same values at the same
types. A requirement over an extra empty domain gives no such guarantee. To put a lookup
result bound on the declaration of a member family, the comparison must cover every index
of the family. A bound at `r::Elements(false)` alone says nothing about `r::Elements(true)`.

A subtype premise may carry a mapping from each endpoint's context into the comparison
context. The mappings carry discharges, joins, and witness eliminations. The premise includes
the types of its local comparison binders, and a guarded premise checks under its predicate
in the comparison context. Generalization retains these comparisons as distinct edges when
their mappings or guards differ.

A generated family with reciprocal bounds over its full typed index scope can take the
projected type given by those bounds. The projection must cover the source's witness scope,
and the family's kind must have no independent constraint. An identity mapping covers two types
with the same witness scope. Generalization reads the reciprocal bounds before computing the
subtype basis. If another part of the scheme reads the family, generalization stores one defining
equality with the original projection mapping. The subtype basis treats its endpoints as one
vertex in that comparison scope. The definition reads earlier parameters. Instantiation applies
the mapping to the source type and uses the result at each family application. The same
substitution suspends when the source's witnesses are still unresolved at the call.

Trait requirements hold their operand types. Instantiation replaces each quantified parameter
with the same instance throughout the body, the premises, and their mappings. A term in any
of these positions can refer to a trait premise's proof. A use allocates its obligations before
instantiating its types, so every term refers to the caller's obligation even when a family
application records the term in a solver edge. A trait operand that reads a function
argument takes the actual value before the family application creates that edge.
The value brings its own solver handles and type binders. For example, forwarding a
callback into a loop can supply an arrow with a named parameter in a trait operand.
That parameter belongs to the caller. `SchemeUse::prepare_call` uses the binder inventory
on the argument and stops at its handles, since the call keeps their records.
The caller records each subtype premise through
ordinary subtyping in the comparison context. Written parameter bounds use the same entry point.

A lookup supplies its result type to a trait operand or to the lower endpoint of a subtype
premise. Both positions use the same application constraint. In `Element(xs, k) <: T` and
`Multipliable(T, Int)`, the collection can become known after the comparison. Its element
type then reaches the multiplication through `T`.

An ordinary type parameter introduces a fresh function kind at each use. Generalization
expresses a private unconstrained kind of such a parameter through the parameter declaration
alone, as an annotation does. A kind shared with another type position or carrying a constraint
has its own declaration.

The instantiation records the premises in the caller's ordinary solver. A capture is an
endpoint of a premise, not a source of copied watches. A written annotation supplies its
stated requirements alongside the body. No call instantiates a type rendered for a diagnostic.

**Planned:** Generalization of barrier relations, scoped proof applications, and typed
lexical facts in the checked graph.
