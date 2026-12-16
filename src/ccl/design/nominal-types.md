# Nominal types

How the compiler implements
[chl-spec.md, "6.8 Nominal types and methods"](../../../docs/chl-spec.md#68-nominal-types-and-methods).

A `type` declaration lowers to a `NominalDecl` (`ccl/nominal.rs`), and an application of it is
`Type::Nominal(decl, args)`. Inference relates two applications of one declaration argument by
argument and relates a nominal type to no other type. The type keeps its name to operator
conversion. A pass that reads a value's shape, rather than relating its type, reads the
representation through `Type::structure`.

---

## Representation

`Type::Nominal` holds the declaration by `Rc` and its type arguments as children. A walk over a
type's children visits the arguments and does not enter the declaration, which is an identity.
Equality and hashing on `NominalDecl` are by the path of the module that declares it, its name,
and its implicit arguments
([chl-spec.md, "Nominal type identity"](../../../docs/chl-spec.md#nominal-type-identity)), so one
source declares the same types in every compilation. A compilation holds at most one declaration of
a path, since lowering refuses a second. Two compilations may each hold one with different
constructors, and these compare equal, so a comparison of one version's types with the next
version's compares the declarations' bodies itself. The root module's declarations sit at its path,
which is empty, and another module's at that module's path. A declaration has no order, since its
implicit arguments are types, which have none, so the solver keys its nominal contributions by
declaration in a `DeclMap`, which finds a key by equality and keeps its entries in insertion order.

The implicit parameters are the type parameters and the `const` parameters of the declaring module
that the type reaches, recorded once the module lowers (`NominalDecl::implicit` and
`NominalDecl::implicit_consts`). The module's own code names the declaration with each standing for
itself. The arguments an import or a run passes make an instance whose implicit arguments are
theirs, sharing the declaration's body, so two imports or runs given different arguments hold two
types ([modules.md, "Nominal types across
modules"](../../../docs/modules.md#nominal-types-across-modules)). A type argument is a `Type`
(`NominalDecl::substituted`). A `const` argument is a `ConstTerm`, a term over the `const`
parameters of the module that wrote the `import` or `run`, kept in normal form, so it is a value
once linking has given those parameters theirs (`NominalDecl::substituted_consts`,
`src/ccl/constant.rs`).

A `NominalDecl` holds its name, its type parameters, and its body, set once by `define`:

- One `NominalCtor` per constructor, in declaration order. A constructor has a name and its
  declared parameters, each a documenting name and a type. The type parameters appear in those
  types as declared `Type::Param`s, which `NominalDecl::instantiate` replaces with an
  application's arguments.
- Each parameter's `WrittenOrder`: the order of its type as the declaration writes it, each
  record the declaration writes by its fields as written and a tuple by position. A
  `Type::Record` keeps no order, so this is where a nominal type's order comes from
  ([chl-spec.md, "Equality and order"](../../../docs/chl-spec.md#equality-and-order)).
- One `Variance` per type parameter.

A constructor's **payload** is the one argument it takes: `Unit` for no parameters, the
parameter's type for one, and the tuple of them for several (`NominalCtor::payload`).

### Variance

`define` reads each parameter's variance off the constructors' parameter types (`occurrences` in
`ccl/nominal.rs`). A position is covariant at the top of a parameter type, flips in a compute
function's domain, and composes through another nominal type's parameter by that parameter's
variance. A data function's domain, a history's children and a listed kind candidate are
**equality** positions, and a `SubtypesOf` bound keeps the variance of the function that carries
it. A parameter seen at none makes `define` fail, and lowering reports it at the declaration.

An invariant parameter is one of two `Variance`s, which a join treats differently:

- **`Invariant`**: seen at an equality position. Both sides of a relation are one type there, so
  two applications whose arguments differ have no join.
- **`Bipolar`**: seen at both polarities and at no equality position, as `T` in
  `cell(T, T => T)`. Its argument has an **input** side, which the parameter's negative
  occurrences read, and an **output** side, which its positive ones read. An argument that any
  program writes or any constructor builds is both sides at once; a join makes them differ, and
  `Type::Split` holds the two then. `instantiate` replaces a bipolar parameter by the side its
  occurrence reads (`nominal::sides`).

This is the polar treatment of an invariant constructor in subtyping inference with lazy joins: a
join of `Transform(Int@1)` and `Transform(Int@2)` is the application whose output side is their
join, `Int`, and whose input side is their meet, which both arms are subtypes of. Equating the two
arms' arguments instead would need a join computed when the bounds are recorded, which the solver
does not do.

### Family parameters

A family parameter, `V: K => Type`
([chl-spec.md, "Family parameters"](../../../docs/chl-spec.md#family-parameters)), is a
`TypeParam` with an `arity`, the number of values it is indexed by (`TypeParam::declared_family`):
one for `K => Type`, and one per component of a tuple domain, `{K₁, K₂} => Type`. Lowering reads
the index types off the kind's domain (`family_indices`), and a domain naming its value,
`(k: K) => Type`, as `K`. The declaration holds each one's index
types, which read its other parameters (`NominalDecl::family_domains`). They are lowered before any
constructor of the module, since a constructor's type may apply another declaration's family
parameter.

- **The declaration applies a family parameter as `Type::FamilyApp`**, the parameter and one
  term per index. Each term is a variable naming a binder of a function type around it, `(k: K)`,
  so the application is closed with that function's codomain.
- **Its argument is a `Type::Family`**: binders, each with its domain, and a body stored under
  them, as a codomain is stored under its function's binder. A reference from the body to binder
  `𝑗` of `𝑛` is `PiBound(𝑛 − 1 − 𝑗)`. Lowering builds one for each argument form: written as a
  lambda, `\k: K -> T`, a family parameter passed on as `\k -> V(k)`, `_` as the family over
  fresh binders whose body is a hole, and any other type `T` as the constant family, whose binders
  are unnamed. `applied_to_params` passes each family parameter as its own `\k -> V(k)`.
- **A constant family's body is normalized outside its binders.** A hole in it mints a variable
  whose telescope holds none of them, so a value whose type differs with the binder reaches a
  variable that cannot name it.
- **A family's domains are the declaration's index types at the other arguments**
  (`NominalDecl::family_domains_at`). Lowering asserts it. An index argument written `_` takes the
  domain a written family states, and annotation normalization gives the domains the index
  arguments' variables.
- **Instantiating applies the argument.** At `V(t)`, `instantiate` opens the argument's body at
  its binders' names and maps each to the matching term (`subst::discharge_binders`). A term that
  is a binder renames, which every application lowering builds is; any other term discharges.
  `instantiate` reads a declaration with a family parameter opened (`generalize::opened_deep`),
  so the terms name their binders, and closes the result.
- **Variance counts each application as an occurrence of its parameter.** A family's domains are
  equality positions, and its body stands where the family does.
- **A `requires` clause on the declaration states what every application requires of its
  arguments**, a family's values included
  ([type-parameters.md, "Requirements of a type declaration"](type-parameters.md#requirements-of-a-type-declaration)).

---

## Lowering

`lower/nominal.rs` lowers a module's declarations in two steps around its type aliases, because an
alias may name a nominal type and a constructor's parameter type may name an alias:

1. `declare_nominal_types` creates each declaration's head, before `pre_declare_type_aliases`.
2. `define_nominal_types` lowers the constructors, after the aliases. It refuses a declaration
   that reaches itself through its constructors' parameter types before defining any declaration,
   so the `Rc` graph of declarations stays acyclic. It then defines each declaration after every
   declaration it names, which `define` needs to read their variances.

An error in either step leaves the module unlowered, as a module-syntax refusal does. Every use
of a declaration that failed would otherwise report a second error.

After the module's traits are declared, `declare_nominal_requirements` lowers each nominal type's
`requires` clause over its parameters. The clause can name the module's traits. Associated functions
and constructor bindings are lowered after the requirements are recorded.
Nominal applications in earlier constructor payloads, aliases and trait signatures are retained
in `pending_nominal_applications` and checked after the module's instances are declared.

A declaration stands only at a module's top level, so the table of declarations
(`LoweringContext::nominal_types`) is never snapshotted. A `type` statement in any other block is
refused where `lower_middle_stmt` meets it. At the top level it binds no value and lowers to
nothing.

A type name resolves after the base types and the aliases in scope. `N` and `N(𝐴…)` lower to
`Type::Nominal`, and their written arguments match the declaration's written parameters.

### Anonymous parameters

An omitted argument of a nominal application in a constructor type introduces an ordinary
anonymous type parameter of the containing declaration. `type Holder = Ref(Int)` introduces
one parameter for the address type. Each occurrence of an omission binds
a different parameter, even when the occurrence comes through a type alias. Neither inference
nor variance has a separate rule for anonymous parameters.

`NominalDecl::declared_params` holds the parameters from the declaration head. `NominalDecl::params`
adds the anonymous suffix. It settles no later than the declaration's definition
(`NominalDecl::define_in`), and reading it earlier panics. Lowering reads the declared parameters
before that: the written arity (`written_params`), the arguments a written application supplies, and
family index types, which name only declared parameters. `written_params` omits anonymous parameters
from the written arity. The compiler's `Ref` (`NominalDecl::reference`) declares its address
parameter anonymous, and an application of it may also leave out its realm, which is then the
default realm (`nominal_application`), as `Cell(V)`'s is. No module declares
`Ref`, so no constructor reads its content and realm, and it states its variances: invariant in
both, and covariant in the address. A module's interface writes a nominal type's anonymous arguments
after its written ones, past a `;`, and a declaration's head its anonymous parameters the same way
(`chl_print::chl_type_in`, `NominalMember::written`).

An application lowered while the declarations are being defined carries only its supplied
arguments. After the dependencies of a declaration are defined, `complete_omitted_arguments`
fills the missing arguments in its constructors with fresh `TypeParam::anonymous` parameters,
then `define` computes their variances. This also handles an application of a nominal declaration
that itself gained anonymous parameters. Type aliases retain the omitted suffix for use at
another declaration. In ordinary type annotations the missing arguments become inference holes.
The declaration does not generalize explicit holes. Family index types have no omitted nominal
arguments; an index type can instead be a named parameter of the declaration.

An instance head fills omitted nominal arguments with anonymous instance variables. A comparison
head names one type twice and shares its variables between the two operands. The comparison
checker collects the conditions on these variables as it checks constructor payloads
(`compares_by_value_given`). Named variables require written conditions.

### Constructors

A constructor that declares parameters is a function. `bind_constructors` binds each one around
the whole module, under the name `N::c`, or, for a declaration whose refinements read a `const`
parameter, below that parameter's `let` (`below_last_let`), where the name is in scope:

```
let N::c : forall (𝑃…) _ = λ __ctor_arg : payload → N::c(__ctor_arg) in …
```

The lambda's parameter carries the payload as an annotation. A call therefore checks its argument
against the declared parameter type, refinements included, by the rule every annotated parameter
follows.

A refinement in a constructor's parameter type names only `_` and constants ([chl-spec.md, "9.19
Constants"](../../../docs/chl-spec.md#919-constants)). `lower_parameter_type` replaces each constant
binding it names, and each constant of another module, by its term (`predicate_term`), so the
parameter type reads only the module's `const` parameters, and refuses any other name. In a copy of
the module, linking replaces each of those by the term its import or run gives it
(`settle_const_params`, [modules.md, "Linking"](../../../docs/modules.md#linking)), so
`type Capped = {Int where _ <= limit}` under `limit = max_rate * 2` checks `Capped::new(3)` against
`{Int | __elem <= 10}` in a run given `max_rate=5`. A parameterised declaration's constructor is
polymorphic through the `Poly` annotation, whose parameters are the declaration's own. `N::c` in
an expression is a reference to the binding, and `N::c(𝑎…)` applies it as a call to a `def` is
applied (`exprs::apply_named`).

A constructor that declares no parameters is a value. `N::c` lowers to the nominal constructor
over `unit` where it is named, and needs no binding.

The constructor node is `TypedExprNode::NominalCtor`, holding the declaration, the constructor's
name and the payload. It is its own node rather than a `VariantCtor` because it has its own typing
rule: a `VariantCtor` builds a one-tag structural variant that width-subtypes into wider ones, and
a `NominalCtor` builds a value related only to its declaration. Every pass that matches one has an
arm for the other. A runtime value of either is the union row its tag names, so `lambda_elim` and
operator conversion lower both the same way. The constructor's name is the tag, which is how a
value identifies its constructor
([chl-spec.md, "A nominal type is opaque"](../../../docs/chl-spec.md#a-nominal-type-is-opaque)).

### Taking a value apart

A `match` arm names a constructor, `case Shape::rect(w, h):`. `constructor_arms_type` checks the
arms before anything lowers: they name constructors of one declaration, each binds one name or `_`
per declared parameter, and without a `case _:` every constructor has an arm. A `match` that mixes
tag arms and constructor arms is refused.

Each arm lowers to a `Pattern` whose head is `PatternHead::Constructor`, naming the declaration and
the constructor, where a tag arm's head is `PatternHead::Tag`. Both match a runtime row by the same
tag, which is all a pass that only dispatches reads (`Pattern::tag`). The pattern binds the
constructor's payload: under the parameter's own name for a constructor of one parameter, and under
a minted name for several. Each named parameter of several is then substituted by its projection of
the payload tuple (`bind_parameters`), as a multi-parameter function's parameters are, so an arm
whose body is a feed keeps the bare feed the loop fan-out reads.

An assignment `N::c(𝑎…) = 𝑣` is accepted only for a declaration with one constructor, where the
match cannot fail. It lowers to the plain bindings it means (`ConstructorAssignment`), each
lowered as `𝑥 = 𝑒` is at that statement's position. The payload binds to the one-arm `Case`
`match 𝑣 { N::c(𝑝) → 𝑝 }`, under the parameter's own name for a constructor of one parameter and a
minted name `𝑝` otherwise. Each named parameter of several then binds to its projection `𝑝.𝑖`.
The rest of the block is the body of those bindings and not of the `Case`, so a loop body keeps
the statement sequence the mutability-elimination phases read.

The single-constructor form also binds `N::extract`, the function
`λ 𝑛 : N(𝑃…) → match 𝑛 { N::new(𝑟) → 𝑟 }`, around the module beside its constructor
(`bind_extract`).

### Associated functions

`associated_defs` reads the associated functions a statement declares, `def N::f(…)` or each
`def f(…)` of `impl N(𝑃…):`, a `pub def` as its `def`. `lower_associated_def` lowers each as a
`def` named `N::f`, bound where the statement stands, as a module function is. A block's `def`s take
its type parameters before their own. For an unannotated `self`, `ParameterList` carries the
nominal receiver's value type, `N(𝑃…)`. The ordinary parameter lowering chooses value or
borrow mode from the body, then uses that type as the value or the content type of the place.
An explicit `Mut(N(𝑃…))` annotation states a borrowed receiver. Outside a block a parameterised
type's method annotates its `self`. `N::f` in an expression names the binding, and `N::f(𝑎…)`
applies it.

A block's functions reach each other in any order, so the block lowers to one
`TypedExprNode::DefGroup` of them, in source order, whose binders scope over every definition and
over the rest of the module. Which function a method call names is known only once inference has
typed its receiver, so inference decides the order of the `let`s the group means, from the calls
the functions make (`type-inference.md`, "A definition group is emitted in the order its
references need"). A function that reaches itself through those calls is an error naming the
functions.

`declare_associated_functions` records every associated function before anything lowers, so a
method call anywhere in the module names every type declaring its method. It checks each against
its type: the type is declared in the module, the name is free in the type's namespace, which the
constructors and `extract` share (`member`), and the function declares a value parameter. A
repeated name is reported with its first declaration labelled. `self` is the first parameter, and
its annotation is checked (`check_self_annotation`) against the declaring type. Inside a block
the receiver's value type has the block's parameters; outside a block it has the function's
own type parameters, each named once. A `Mut` annotation is checked at its content type.
An associated function stands at a module's top level.

`associated_reach` refuses an associated function that reaches the module's state, a source, a value
parameter without `const`, a member of a Module-typed parameter, or a member of a run the module
declares other than its types' functions and constructors, through the module's bindings and
functions: the copies of the module whose arguments the
type does not tell apart share the type, so their copies of the function must be one function. A
type parameter or a `const` parameter it reaches the same way joins the type's identity instead
(`settle_implicit`).

### Method calls

A method call `𝑥.m(𝑎…)` is the call `N::m(𝑥, 𝑎…)` for the `N` that `𝑥`'s type names, which
lowering does not know. The parser keeps the call apart from a call of a field, `(𝑟.f)(𝑎…)`, as
`Expr::MethodCall`. Lowering builds the application with a placeholder for the function:

```
(𝑥, 𝑎…) ▷ method(m; N₁::m, N₂::m, …)
```

`𝑥.replacing(𝑠)` and `𝑥.appending(𝑠)` are not method calls. Lowering builds the call of `std`'s
trait function, `args(𝑥, 𝑠) ▷ Replaces::replacing` or `args(𝑥, 𝑠) ▷ Appends::appending`, whatever
`𝑥`'s type (`lower_record_copy`), and refuses an associated function of either name
([type-inference.md, "A record copy is answered off the table"](type-inference.md#a-record-copy-is-answered-off-the-table)).

The placeholder, `TypedExprNode::Method`, holds the method's name, whether the call passes arguments
after the receiver, and, as its children, the candidates. Lowering adds a reference to each `N::m`
the module declares and to each public `q::N::m` of a public type a qualifier `q` of the module
reaches (`foreign_methods`), which `uniquify` resolves as it resolves any reference. Linking adds a
reference to each run's and shared import's copy of each public method of that name
(`add_method_copies`), which reaches a type whose module the calling module neither imports nor
runs. ANF treats the placeholder as an atom, so it stays the application's function. A method that
no type the module declares or its qualifiers reach declares, and that no module lowered before it
declares in public (`LoweringContext::reached_methods`), is a lowering error.

Inference resolves the placeholder where it emits the application (`resolve_method`, called from
`emit_apply`), once the argument is emitted, as for every application. The receiver is the
argument, or the first component of its tuple type when the call passes arguments. Where that type
already names a nominal head, directly or through the bounds its variable has gathered, the call is
resolved where it stands. The constraints emission has drawn by then come from the receiver's own
expression, the definitions of the bindings it names, parameters' annotations, the declared results
of the functions it calls, a comprehension's source, and an earlier call of a chain, whose function
is resolved and emitted first. A lambda applied where it stands has its parameter related to the
argument before its body is emitted, as a `let` binds its value, and a comprehension's generator is
one: its element reads each binder's type from the source.
`what_states_a_receivers_type_before_its_call` names each case. The first candidate of the head's
declaration whose binding is in scope at the call replaces the placeholder (`Typing::binds`), and
the application is emitted as any call of a `def`. A marked receiver or argument lowers to
the same `Borrow` as an ordinary call. Dispatch uses the receiver's content type, while the
application retains the place type for a marked receiver. The selected function retains the
method call's site so inlining attributes each effect to its call.
Every copy of a type's method is one function,
since an associated function reaches nothing a run gives its module, so a run's copy and a shared
import's are interchangeable. With none in scope, the first candidate lowering found is chosen, and
it is unbound there, as a module function called above its `def` is. A copy linking added is never
chosen out of scope. The other candidates are dropped without being emitted, so one whose `def`
stands later in the module than the call reports nothing. Each candidate records the parameters its
method declares after `self`, and a call passing another number of arguments is an error naming the
method and both counts. A head with no candidate is an error naming the type and the method, and a
type that is not nominal is an error saying it has no methods.

Where nothing names the receiver's type yet, the call waits for it (`defer_method`), as a trait
function's call waits for its instance
([type-inference.md, "Trait functions"](type-inference.md#trait-functions)). A waiting call is an
obligation of the method's trait, `m(Self ⇝ method)` (`Trait::method`), placed on the receiver as
an operator's is placed on its operands. Its rows are the types declaring the method, each with the
candidate the call reaches for it by the rule above (`MethodRow`). A row's target (`MethodTarget`)
is one of three:

- the method's scheme, where its binding is bound at the call;
- a function of the block under emission that is not emitted yet, which emission emits only once
  the row is selected, since emitting it may reach the function the call stands in;
- the error a call resolved there would raise: a binding not in scope, another number of
  parameters, or the function under emission, which calling would make a cycle.

The placeholder keeps the reached candidates and the obligation, and is typed by a fresh variable,
the obligation's associated position, which the application relates to the argument and the
result.

The receiver's type reaches the obligation as an operand's does, from below, and a nominal type
bounding the receiver from above reaches it too (`traits::notify_upper`), since only that type is
below it. The first nominal head selects its row (`TraitObligation::select_method`). A scheme is
instantiated there (`TraitObligation::instantiate_method`), at the call's level and telescope, as
the `Var` rule instantiates a use. Each bound it opens is checked, each requirement becomes a
condition answered by the assumptions in scope at the call, and its type flows into the
placeholder's variable. A function of a block is left to emission, which emits it and instantiates
it as the rule that selected it ends (`instantiate_selected_methods`, from `emit_node`), and before
a definition is generalized. A rule that fails drops the calls it selected, which report nothing,
as a failed statement's waiting calls do.

A type with no row, a type that is not nominal and a type parameter fail the obligation where they
arrive, with the error the call would raise where it stands. A row's error is raised as the row is
selected (`ConstrainError::MethodCall`). A second nominal head after the one that selected a row
fails it with the error a join of the two where the call stands raises, `AmbiguousReceiver`,
whether or not the second declares the method, and so does one reaching a use's copy of a selected
call its scheme keeps. A failed call waits no longer (`TraitObligation::is_waiting`), so nothing
refuses it again for want of a receiver's type. The requirement sweep skips the obligation, whose
rows name no base, and no inferred type states it.

A waiting call resolves within the definition whose scheme carries it (`docs/chl-spec.md`,
"Associated functions and methods"). Each `let`'s right-hand side, `:=` initializer and expression
statement collects the calls it defers (`Typing::open_method_calls`). At a `let`'s end
(`Typing::close_method_calls`), a generalized definition refuses each call still waiting that its
scheme carries (`display::scheme_obligations`), asking for an annotation on the receiver. A
variable the scheme quantifies watches such a call's obligation, so each use would copy it and
select its own method, making the definition polymorphic over every type declaring the method,
which a trait states instead. So does a call whose receiver reaches, through variable bounds, no
variable of the enclosing scope (`DeferredMethod::receiver_reaches_below`): only the definition's
uses settle it, though no type of the scheme names it, as an element of `i::Elements` under
`forall (k: K) (i: Iterable(V(k)))`, whose holes stand in the member family's bound. Any other call
the scheme does not carry waits with the enclosing definition's calls, at that definition's level
and telescope, and its function's variable gets a variable of that level below it
(`TraitObligation::pass_method_call`). The selected method's type
flows into that variable, which no use of the definition copies, so it reaches every use's copy. A
monomorphic definition's waiting calls wait with the enclosing one's, a failed statement's report
nothing, and the program's own are refused once emission ends.

Coalescing replaces a waiting call's placeholder with the candidate its selected row reaches, before
anything reads the node ([type-inference.md, "A call reads its obligation's
answer"](type-inference.md#a-call-reads-its-obligations-answer)), and the use specializes as any use
of a generalized definition does. No `Method` node survives inference. A method no type declares is
a lowering error pointing at `(r.f)(…)`, the call of a field's function, and a position, `t.0(…)`,
names no method.

### `Option` in `std`

`Option(T)` is the `type` that `stdlib/src/std.cambra` declares, with the constructors `none`
and `some(T)`, the methods `is_none`, `value` and `unwrap_or`, and a conditional instance of
`Equatable`. The prelude imports it, so every module outside the
std root names it bare, and `NominalDecl::spelled` writes it bare. A message spells a member the
prelude reaches the same way, `Option::some`, not `std::Option::some` (`chl_print`'s `spelling`).

The compiler recognizes the declaration by its module path and name (`NominalDecl::is_option`).
When `std` lowers, lowering records the declaration (`LoweringContext::std_option`) and
asserts that its constructors are `none` and `some(T)`, the tags the runtime builds when it answers
a checked lookup (`V_NONE`, `V_SOME`). The `lookup?` that `lower_subscript` builds for `c[k]`
carries `(_ ⇒ Option(_))` as its type, and `emit_lookup_checked` reads the declaration from it. A
module that declares its own `Option` shadows the prelude's name, and its lookups still answer
`std`'s.

The methods are CHL:

- `value` takes `{Option(T) where not _.is_none()}`, a refined `self`
  (`docs/chl-spec.md`, "Associated functions and methods"). Its `match` has the arm
  `case Option::none: unreachable`, which the refinement proves (`type-inference.md`,
  [Unreachable arms](type-inference.md#unreachable-arms)).
- `x!` calls no method. `lower_unwrap` writes the same `match` in place,
  `match x: case Option::some(𝑣): 𝑣; case Option::none: unreachable`, and its `unreachable` arm
  requires of `x`'s type that `none` did not build it. In place, the `match` lets a read through
  `x` select the entry that a checked lookup found ([A read requires the parts its uses
  select](mutability.md#a-read-requires-the-parts-its-uses-select)). Its arm names `std`'s `Option`,
  reached through the qualifier that reaches it as a method call reaches a foreign candidate
  (`std_option_decl`), so a module that shadows `Option` still unwraps `std`'s.
- `unwrap_or` is `def Option::unwrap_or(R, T <: R, self: Option(T), fallback: R)`. The payload and
  the default each have their own parameter, so a call does not equate their types. Only the
  result's parameter lies above both.

The refinements of `value`'s and `unwrap_or`'s results are the ones their `match` derives
(`type-inference.md`, [Arm facts](type-inference.md#arm-facts)): neither states a result type.

Linking drops each binding of a std module's shared import that nothing in the program reads
(`drop_unread_std_imports`), so a program that names no member of `Option` holds none of
`std`'s chain, and its tree is the one it would have without the prelude. Functions bound
together, as an `impl` block's are, drop only when nothing reads any of them.

### A constructed value states its constructor and payload

Two builtins observe a value of any nominal type `N` in a refinement predicate:
`ctor_is(N::c) : N(𝑃…) ⇒ Bool`, whether `c` built the value, and `ctor_payload(N::c) : N(𝑃…) ⇒ 𝑃ᶜ`,
the argument `c` took. Neither is executed. The solver reads them as the value's constructor tag
and as the path to its payload (`type-inference.md`,
[A nominal value is reached through its tag and payloads](type-inference.md#a-nominal-value-is-reached-through-its-tag-and-payloads)).
`ctor_payload` states nothing of a value another constructor built.

`emit_nominal_ctor` refines each value it builds of a type that states its constructors
(`nominal::states_constructors`) by `__elem ▷ ctor_is(N::c)` and, for a constructor that takes an
argument, `(__elem ▷ ctor_payload(N::c)) ≡ 𝑎` (`nominal::ctor_refinements`). `std`'s `Option`
alone states its constructors (`NominalDecl::is_option`). The encoding, the arm facts and the
coverage proof of a `match` hold for every nominal type (`type-inference.md`,
[Arm facts](type-inference.md#arm-facts)). Trait
selection and the passes after inlining do not yet read a refined value of any other type. The
argument `𝑎` is stated only when a type may state it (`smt::type_may_state`), as the arm facts
and a `match`'s derived refinement state only what a type may state: any other argument would copy
a program into the type. A type may state `box` of what it may state. Inlining moves a definiens
into the list elements that read its binder and discharges the binder in every type in the
binder's scope (`inline::discharge_in_types`), so the element `Option::some(box([1]))` and its
list's element type both state `box([1])`. Where a type may not state the definiens, as for the
aggregate in `[Option::some(sum([1, 2]))]`, inlining first drops each refinement of a value that
reads the binder outside a list literal (`inline::forget_in_types`), so neither type states the
payload, as the check after inlining derives. A type's copy of the list moves with the list.
The solver drops what it cannot read of `𝑎`, as it drops any antecedent outside its fragment.

The same-value judgment `≡` is `CompareKind::SameValue`, a compiler-generated proposition.
The constructor's argument and the stored payload denote one value, so the typing rule adds no
trait requirement. Arm facts and the result refinement of a value `match` use the same judgment.
Predicate equality and the SMT encoding read it as logical equality; neither authorizes a
runtime comparison. `Option(T)` requires no instance of its payload, including when a checked
lookup constructs it. The conditional `Equatable` instance requires equality only when an
operation compares Options.

A predicate that planning lifts into an executable term compares at run time.
`realize_same_values` realizes the judgment there as `==`, and asserts that the program's
`Equatable` instances accept the two operand types: the program compares those values, so
inference has required the instance. A judgment that remains in a type slot requires no such
realization.

In a refinement predicate, `Option`'s methods `is_none` and `value` read as `ctor_is(Option::none)`
and `ctor_payload(Option::some)` (`predicate_reading`). The reading takes the place of the method's
candidate in the call's `Method` node, so the call resolves by its receiver's type as any method
call does, and another type's method of the same name changes nothing. A path to either function,
`Option::is_none(_)`, reads the same (`predicate_reference`). `ctor_payload` has no domain
refinement, so `_.value() == 3` is a predicate about any `Option`, where a call of `value` outside a
predicate demands a `some`.

---

## Inference

### The constructor rule

`emit_nominal_ctor` types a constructor `N::c(𝑒)` as `N(𝛼…)`, one fresh variable per type
parameter, and constrains `𝑒` below the constructor's payload at `𝛼…`. A family parameter's
argument is the family over fresh binders whose body is a variable minted under them
(`fresh_nominal_args`), as a function's codomain variable is minted inside its binder, so it may
read them; an application of the parameter in the payload renames them to its binders, and the
variable resolves to the family a value's type determines. The payload is compared
with its refinements stripped. The node is only ever the body of the constructor's function, whose
parameter annotation already discharged them, or a constructor without parameters, whose payload
is `unit`; the declaration's own predicates were never typed.

### The constructor-pattern rule

`emit_case` hands a `Case` whose heads are constructors to `emit_nominal_scrutinee`. The
scrutinee is constrained below the declaration at fresh arguments, and each arm's binder takes its
constructor's payload at those arguments. The payload keeps the declaration's refinements, typed
as an annotation's predicates are: every value of the type was built by a constructor, whose
function discharged them. So `Price::new(c) = p` gives `c` the type `{Int where _ >= 0}` for
`type Price = {Int where _ >= 0}`. A refinement that reads a `const` parameter is left out
(`NominalCtor::destructured`): the declaration's copy of it names the parameter as the module
spells it, which only the constructor's function, bound where the name is in scope, resolves.

### Subtyping

`constrain_go` relates `N(𝑎…) <: N(𝑏…)` by relating each pair of arguments as its parameter's
variance requires. A contravariant pair is related in the flipped direction with the two sides'
morphisms swapped, as a function's domain is, and an invariant pair in both directions. A bipolar
pair relates its output sides as a covariant pair and its input sides as a contravariant one, so
two arguments that are not split relate both ways. A nominal
type paired with any other type, including another nominal type, falls to the catch-all mismatch.

Two families relate their bodies under the two sides' binders aligned, as two functions relate
their codomains. Their domains do not relate: they are the index types at the other arguments,
which relate as arguments. A side whose body reads its binders by index opens at its names where
the other side holds a variable, as a dependent tuple's components do.

`extrude` carries each argument across a level boundary at the polarity its variance gives it,
and an invariant argument, or a bipolar one that is not split, through the two-way proxies a
history's payload uses. A split argument extrudes each side at its own polarity.

### Compaction and coalescing

`CompactType::nominal` maps each declaration at a position to its arguments' **sides**: one per
argument, and two for a bipolar one, its input then its output (`NominalDecl::sided_variances`).
Two contributions of one declaration merge side by side, a contravariant side at the flipped
polarity, so a join meets the input sides and joins the output sides. An invariant argument is
compacted as a data domain is, both sides merged however the walk reaches it, and two that differ
are recorded on the inputs of the merge (`CompactType::nominal_conflict`), which coalescing
reports as incompatible bounds. Two declarations at one position are two shapes, so coalescing
reports the join of two nominal types as a conflict. `coalesce_compact_go` materializes the entry
as `Type::Nominal`, each side at its own polarity and a bipolar argument's two sides as one type
where they agree (`nominal::split`). The specialization key (`spec_key`) and the simplification
and display walks follow the same layout and polarities.

A family compacts into `CompactType::family`: its domains as data domains are, and its body under
its binders, which the scope enters as a function's binder. An application of an opened family
parameter is an atom (`AtomKey::Family`), its terms closed against the binders the walk is inside
of, and the names it consults are its terms' (`consulted_in`).

### Traits

A nominal type offers its declaration as its head (`traits::offered`), which only a declared
instance accepts ([type-inference.md, "What the tables hold"](type-inference.md#what-the-tables-hold)).
Arithmetic on a nominal value calls its instance's function, and a comparison compares by value
([type-inference.md, "An operator's instance"](type-inference.md#an-operators-instance)); without
an instance, the operator is rejected where it is applied.

An instance of `Equatable` or `Orderable` has no block. Lowering checks that it names one nominal
type twice and that every constructor's argument compares by value under its `requires` clause
(`compares_by_value`), and, for `Orderable`, that the type has one constructor whose argument has
a written order. The instance goes in the program's `InstanceTable` with the others, which every
check after inference reads.

Lowering defines a module's nominal types before declaring its traits, whose signatures may name
those types. `declare_nominal_requirements` then lowers the nominal declarations' requirements,
which may name those traits. Associated functions follow, and instances are declared after them
(`lower::traits`). An instance's `def`s lower where its `instance` statement
stands, each completed from the trait's signature at the instance's types: a missing annotation
becomes the trait's type there, and one the `def` writes is compared with it. Each body reads the
requirements the trait's clause names, at the instance's types, and those the block's clause names
(`lower_instance_def`). The block's functions are a `DefGroup`, bound so that each follows the ones
of its instance it calls
([type-inference.md, "Trait functions"](type-inference.md#trait-functions)).

---

## After inference

A nominal type is concrete, and stays in every type slot to operator conversion. A nominal value is
opaque to the passes after inference: it has no fields, and no operator trait accepts it, so it is
never a key, a domain, or an operator's operand, and those passes move it without reading its shape. The
shape is read where a value is built or taken apart, through `Type::structure`, which answers a
nominal type's **representation** and every other type itself:

- `lambda_elim`, where a constructor becomes `variant_wrap` and a `Case` becomes
  `variant_project`. A nominal scrutinee's projections take the nominal type itself as their
  domain (`arms_variant`), since the arms name constructors of that type.
- Operator conversion, where `extent_of` builds a value's extent and the `NominalCtor` and
  `variant_wrap` arms build a union column.

Planning treats a constructor's payload as a product's component: a collection-valued payload is
an iteration site (`planning::iterate`'s `mark_component_source`). A `box` entering the described
sum `type Bag(T) = List(T)` declares stays, as every `box` does.

The representation of `N(𝑎…)` is the closed variant tagged by constructor name, each tag carrying
its payload at `𝑎…`, with the tags in name order (`NominalDecl::representation`). It carries no
refinement of the declaration's. Each construction discharged them during inference, and the
copies the declaration holds are untyped. A refinement inside an argument `𝑎` stays, since the use
that wrote it typed it.

A runtime value is held in that representation, as the union value its constructor's tag names. A
declared type's tag carries the order its constructor's payload compares in (`NominalDecl::tag`,
`Label::payload_order`): a record the declaration writes by its fields as listed, a tuple by
position. Equality, hashing and the tag's own order leave the payload order out. `Value`'s
comparison of a union reads it, so every ordering of a nominal value, a store's positions and the
release predicates over them included, is the declaration's (`docs/chl-spec.md`, "Equality and
order"). A value carries the order of the definition it was built under. A compiler-provided type,
such as `Option`, which the runtime builds values of too, keeps plain tags.
The reload guard compares extents, which leave out the type's name and its declaration's
refinements, so it refuses every variable whose type mentions a nominal type
([program-evolution.md, "Six refusals"](program-evolution.md#six-refusals)).

---

## Declarations lowering refuses

- A recursive declaration, one whose constructors' parameter types reach the declaration itself.
  Its representation would be an infinite type. Lowering refuses it at the declaration.
- A refinement in a constructor's parameter type that names a binding other than a constant, or a
  constant whose value is a tuple, a record or a list, which a predicate does not hold yet. Lowering
  refuses it at the parameter type. A `const` parameter's value is known only once an import or a
  run gives it, so linking refuses a run that gives a tuple, a record or a list to one such a
  refinement reads
  ([modules.md, "Linking"](../../../docs/modules.md#linking)).
