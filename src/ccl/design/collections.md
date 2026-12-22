# Collections

CCL represents a collection as a data function `D ⤇ V`: the domain identifies its data positions,
and the codomain describes the value at each position. This reference owns the representation,
constructor lowering and checked-lookup implementation. The
[CHL collection reference](../../../docs/chl-spec.md#63-direction-collection-types-decided)
owns the source-language interface and its planned changes.

The current representation does not distinguish every planned surface collection type.
In particular, `Set(K)` and `Map(K, unit)` lower to the same type, and iteration currently
binds values for both. Proposed nominal distinctions and per-type operations are marked below.

A witness is a binder whose candidate domains are classified by a `TypeKind`. The general
rules are owned by [Subtyping for sums](type-inference.md#subtyping-for-sums); this document
specifies how the collection constructors use them.

## Index range notation

`Type::UIntRange(n)` renders as `0..n`: the integers from zero up to, but not including, `n`. The
empty domain is `0..0`, and the domain holding only zero is `0..1`. The rendering has no brackets,
so a range domain never reads as a list literal: `0..3 ⤇ Int` is a collection of three
integers, and `[0, 3]` is a two-element list. These are rendered types, not CHL expressions; a
source annotation writes `Array(n, T)` for a collection over `0..n`.

A runtime `Extent::UIntRange` renders in the same notation. Released indices can leave several
intervals, rendered as `1..3 ∪ 5..8`. An interval holding `u64::MAX` renders with an inclusive
endpoint, `start..=end`, because its exclusive endpoint does not fit in `u64`. Interval
predicates (`src/interpreter/tiling/predicate.rs`) keep their bracket notation.

## The six collection types

The annotation forms lower through `lower_type_application` in `lower/stmts.rs`:

| Annotation | CCL representation | Domain information |
|---|---|---|
| `Array(n, T)` | `UIntRange(n) ⤇ T` | A statically written length. `n` must be a non-negative integer literal representable as `usize`. |
| `List(T)` | `Σ (D : UIntRanges). D ⤇ T` | Some index range; the annotation does not name its length. |
| `Set(K)` | `Σ (D : LosslessSubtypesOf(K)). D ⤇ unit` | A refinement of key type `K`, with unit values. |
| `Map(K, V)` | `Σ (D : LosslessSubtypesOf(K)). D ⤇ V` | A refinement of key type `K` with values of type `V`. |
| `FullMap(K, V)` | `K ⤇ V` | The domain is `K` itself, not a sum witness. |
| `Collection(T)` | `Σ (D : Type). D ⤇ T` | An abstract domain without a narrower kind restriction. |

A map's domain is below its key type by a lossless edge, one with no step that drops a record field
or a tuple position, so keys distinct in the domain stay distinct in the key type
([Lossless edges](type-inference.md#lossless-edges)). The domain can have fewer variant arms, a
range `0..𝑛` where the key type has `Int`, and refinement predicates the key type lacks. A
comparison of keys still requires an `Equatable` instance.

`Array` and `FullMap` have explicit domains. The other four are sums. Introducing a sum
requires a term such as `box`; a subtype constraint does not insert one. For example,
`box([1, 2])` can satisfy `List(Int)`, whereas the bare literal has a concrete range domain.
Widening an existing sum follows the kind/body relation, not a collection-specific coercion.

The abstract domain remains part of a collection value even when a consumer cannot name it
statically. `Collection`'s `Type` kind admits every domain kind, but does not supply a runtime
witness implementation; see
[Compiling a conditional collection](#compiling-a-conditional-collection).

`FullMap(_, V)` lets inference recover a producer's domain. A list literal can satisfy that
annotation; this does not give it an unrefined `Int` domain. Likewise, a group-by retains its
present-key domain. `full_map_annotations_are_satisfiable` and
`a_groupby_is_a_full_map_at_either_strength` cover annotation cases.
A `FullMap(Int, Int)` parameter can be type-checked with a proven integer lookup `m[1]!` without
establishing that a tested concrete collection can inhabit the parameter type.

A data-function type `𝐷 |=> 𝑉` lowers to `(k: 𝐷) ⤇ 𝑉` under a fresh binder, as
`FullMap(𝐾, 𝑉)` does (`Type::full_map_of`), and its funkind follows its domain:

- A bare `_` domain gets a funkind hole (`FunKind::data_hole`), which normalization replaces with
  a fresh data funkind at each occurrence, plain or a sum. A lowered annotation is cloned by every
  use of an alias, so the hole is a marker rather than a variable the uses would share.
- Any written domain, a type parameter included, gets a plain collection's funkind.
- An instance's associated type closes its funkind holes to a plain collection's
  (`close_kind_holes` in `lower/traits.rs`).

The table does not promise that every declared lookup or iteration interface is implemented.
Those boundaries are specified under [Lookup](#lookup-membership-discharge) and
[Operations](#operations-how-the-trait-layer-dispatches-planned).

## The empty literal names no element type

`[]` has an empty `UIntRange(0)` domain and an initially unresolved element type. An annotation,
an operator using an element or a join with a typed collection can constrain that element type.
With no requirements, it becomes `unit`. No element can be read from the empty domain, and the
type language has no uninhabited type; see
[The empty product is unit](../../../docs/chl-spec.md#66-the-empty-product-is-unit).

An empty literal whose element no value reaches is a pin site of
[An unobservable variable takes the type of its position](type-inference.md#an-unobservable-variable-takes-the-type-of-its-position).
The element takes the type of its position, so in `box([1]) if c else box([])` it takes the other
branch's element type, `{Int where _ == 1}`. With no answer from the position, it takes the arm
payload's fallback
([An unobservable arm payload is pinned to what its uses require](type-inference.md#an-unobservable-arm-payload-is-pinned-to-what-its-uses-require)).
The choice is constrained in both directions against the element variable, so bindings and
iteration targets that share it see the same choice. Choosing `unit` during emission would
instead conflict with later requirements for another element type.

Each walk pins the literals in its own tree, so a literal inside a generalized definition is
pinned once per use. `def f(x: Int): []` called as `xs: List(Int) = box(f(1))` gives that use's
element `Int`.

An empty literal can have incompatible use sites. Failure to satisfy all recorded bounds is
returned as a type error, not asserted as an internal invariant. The regression
`an_empty_literal_read_at_two_types_is_a_type_error` in
[the collection pipeline tests](../../../tests/it/compilation_pipeline/scalars_collections.rs)
covers conflicting `List(Int)` and `List(String)` annotations.

The pass selects syntactically empty `List` nodes, not every unresolved collection element type.
Emptiness is what makes the choice unobservable. A nonempty comprehension such as
`\x -> [x for z in [1, 2]]` leaves its element type ambiguous, and pinning it would accept a
program that has no type. The pinning pass walks expression children, not copies stored in
refinement predicate type slots.

### The empty collection's key type comes from its uses

`map([])` and `set([])` derive their key type from
[the key morphism's image](#the-key-domain-is-the-key-morphisms-image), and an empty source
supplies no key value, so the literal's element type is pinned as any empty literal's is. Three
things carry its uses to the pin:

- **One literal.** The group-by's expansion copies its collection into the key domain's predicate
  and the groups' refinement, and a copy in a predicate keeps its own variables, which the pin,
  walking terms only, never reaches. Lowering binds the literal once
  ([A group-by's collection is bound once](#a-group-bys-collection-is-bound-once)), and every
  copy reads the one binding the pin decides.
- **The annotation's key type.** A `Set(𝐾)` or `Map(𝐾, 𝑉)` annotation meets the boxed key domain as
  a membership in `LosslessSubtypesOf(𝐾)`, recorded on the key variable without a bound. The type of a
  position reads that membership as a demand
  ([The type of a position](type-inference.md#the-type-of-a-position)), so the element takes `𝐾`.
  A mutable variable's annotation reaches it the same way.
- **A joined collection's key type.** `box(set(["a"])) if c else box(set([]))` joins two sums,
  each listing its own key domain as a candidate. The other candidate's base is the key type the
  empty one takes, as a joined value is a use of an empty list's element.

A `def` returning an empty re-keyed literal leaves its key type to no use: the key is a candidate
of the sum the `def` returns, which instantiation does not generalize, so the `def`'s calls do not
reach it (`a_def_returning_an_empty_set_takes_no_key_from_its_calls_yet`).

`map`'s entry is declared a pair, so its element is the pair `(𝐾, 𝑉)`, and the pin decides each
component that no value reaches the same way. With no use, the element is unit, and a map's is
`(unit, unit)`.

### `empty_map()` [Interim]

`empty_map()` constructs a keyed sum without deriving a type from entries:
`Σ (σ : LosslessSubtypesOf(𝐾)). σ ⤇ 𝑉`. A `Map(𝐾, 𝑉)` annotation fixes its parameters. A `Set(𝐾)`
annotation also works because `Set(𝐾)` is represented as `Map(𝐾, unit)`.

```python
cart: Cell(Map(String, Int)) := empty_map()
```

The builtin introduces the sum directly, without `box`. Boxing an empty list retains its
`UIntRanges` candidate domain rather than introducing a keyed `LosslessSubtypesOf(𝐾)` domain; see
[Only a term builds a sum](type-inference.md#only-a-term-builds-a-sum). Bare and let-bound
unannotated `empty_map()` calls leave unresolved parameters and are rejected.
Keyed writes check the key and value against the collection's existing types; they do not
replace the annotation that determines this empty constructor's parameters.

Operator conversion constructs an empty function value at the extent obtained from the
inferred type. No entry is available from which to recover its key or value types.
`an_empty_map_is_a_typed_empty_tile` checks the resulting empty tile.

`TypeKind` has no inference-variable form. Generalizing the empty constructor across kinds
would require a representation and inference rules for an unknown kind; this remains a proposal,
not an implemented replacement for `empty_map()`.

### A map's entry is declared a pair by lowering [Interim]

`map(kvs)` keys each entry by `λ __map_kv → __map_kv.0`, and lowering declares that λ's parameter
a pair, `{_, _}` (`lower/exprs.rs`). The projection alone constrains an entry only to an open
tuple, which a wider entry fits, so `map([(1, 10, 100)])` would key by the first component and
drop the third. `a_map_entry_is_a_pair` pins the refusal of widths 1 and 3.

The requirement belongs to `map`'s own type, as the parameter annotation
`entries: _ |=> {K, V}`. A `def` states it today: `def mk(kvs: _ |=> {_, _}): map(kvs)` refuses a
3-wide entry at the call. `map` cannot be declared that way yet: its result type has no CHL
spelling. The key domain is a membership predicate over `entries ≫ .0`. CHL's `in` does not
spell one: it lowers to a count of equal items
([Membership and `len`](lowering.md#membership-and-len)), and a refinement
predicate that uses it is refused.

Once it has one, `map` is a `@Builtin def` in `std` with that signature
([9.16 The std root](../../../docs/chl-spec.md#916-the-std-root), the builtins in the prelude), and
lowering declares nothing.

## The collection type is declared, not read off the shape

The planned operation interface selects an iteration element by collection type: values for
arrays/lists/collections, keys for sets, and entries for maps. A function shape alone cannot
identify that intent. A set and a map with unit values have the same representation, and a
positional and a keyed collection can expose overlapping domain shapes.

Current loops bind the codomain unconditionally. The type-directed choice below is proposed
work, not a dispatch mechanism already implemented by the compiler. `Set` is a nominal builtin with
no edge to `Collection` ([Telling `Set` and `Map` apart](#telling-set-and-map-apart-decided)), so
its keys are reached through `keys` rather than through a structural reading of its values.

## Telling `Set` and `Map` apart [Decided]

`Type` has no nominal collection constructor distinguishing `Set(K)` from `Map(K, unit)` today.
The decision is that `Set`, `Map` and `FullMap` become **nominal builtins**: type constructors the
compiler declares, opaque as a `type` declaration is
([chl-spec, 6.8 Nominal types and methods](../../../docs/chl-spec.md#68-nominal-types-and-methods)),
with no constructors or `extract` a program can reach. `Array`, `List` and `Collection` stay
structural: the kind already tells a bare range `Fun`, `UIntRanges` and `Type` apart. `FullMap` is nominal
because it iterates entries as `Map` does, which a structural `(𝑘: 𝐾) ⤇ 𝑉` does not.

The three questions the decision answers:

- **The nominal constructor remains around the sum.** `Map(𝐾, 𝑉)` wraps
  `Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉`, `Set(𝐾)` wraps `Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ unit`, and
  `FullMap(𝐾, 𝑉)` wraps `(𝑘: 𝐾) ⤇ 𝑉`. Inference resolves the builtin's operations on the
  name, and the first implementation erases it once they are resolved. Erasure is
  [open in the spec](../../../docs/chl-spec.md#a-nominal-type-is-opaque).
- **`Map(𝐾, 𝑉) <: Collection(𝑉)` does not hold**, and no edge leads from `Set` or `FullMap` to a
  structural type. A nominal type is related only to itself, so reaching a `Collection` takes
  `keys(m)`, `values(m)` or the method `items`, and `sum(m)` is rejected at the missing edge.
- **Variance is read off the wrapped representation**, as a declared type's is read off its
  constructors' parameter types.

`FullMap(𝐾, 𝑉)`'s second parameter is a family over the key, since `𝑉` may depend on `𝑘` for a
group-by. A nominal builtin's parameter therefore accepts a type family where a declared type's
parameter takes a type.

None of this is implemented. Current codomain iteration makes `for g in groupby(xs, key)` bind
groups. Uniform entry iteration is a possible interim design: a set entry would be `(K, unit)`
rather than `K`. That would change source-visible behavior and is not implemented here.

## `groupby`'s exact type

For `c: I ⤇ A` and `key: A ⇒ K`, lowering constructs:

```text
groupby(c, key) :
  (k: {K | k ▷ ((c ≫ key) ▷ collection_contains)})
    ⤇ ({i: I | key(c(i)) == k} ⤇ A)
```

The outer domain is this key morphism's image, not all inhabitants of `K`. Each output group
retains the source positions whose values have that key. The codomain depends on the outer key
binder. Both the outer function and the inner group are data functions.

This is an explicit-domain function, the `FullMap` representation, rather than a uniform
`Map(K, V)` abbreviation. A `FullMap(_, _)` annotation, exact or bounded, can preserve and consume
the group-by's type. A `Map(_, _)` annotation holds it boxed, a sum over the key domain, and a
consumer iterates the groups through the sum (`a_keyed_annotation_compiles_and_runs`).

A checked lookup substitutes its key into the dependent group type. The partial application of
lookup binds the query key in its result type, where the group's domain reads it. See
[The checked lookup](#the-checked-lookup-𝑐𝑘).

### A group-by's collection is bound once

Lowering binds a group-by's collection to an A-normalization temp and expands the group-by over
that variable: `let __anf = 𝑐 in λ __gb_k : 𝐷 → cast(…, λ __gb_i → __gb_i ▷ (__anf ▷ unbox))`
(`lower/exprs.rs`, `bind_grouped`). The expansion places the collection in the key domain, in the
groups' refinement and in the groups. Each place reads it through `unbox`, as a comprehension
reads its source. A group's positions are the collection's, and for a sum they are its witness,
which `unbox` names through the bound variable. A read of the sum itself leaves that witness free
in the group's type. Each copy is the variable, which every pass keeps as it
stands, so the copies stay one term. A-normalization floats the binding ahead of the statement,
as it floats its own temps, so the binding scopes over every use of the group-by's value.

A group-by's domain belongs to its site. Two group-bys over equal collections with equal keys
have key domains whose predicates hold two different binders, so their domains differ, and the
two combine as any two collections over different domains do: through `box`
(`a_family_applied_at_two_sites_over_two_domains_is_refused`).
Whether two sites agreed would otherwise depend on how the collections are spelled
(`[1, 2] ++ [3]` against `[1, 2, 3]`) and on which subterms A-normalization names.

Two group-bys are written out with their collection in place instead:

- **A collection that is a variable** is one term in every copy already, so it is not bound
  again. Two group-bys over one variable state one domain when their keys are one term too:
  `groupby(xs, \x -> x > 1)` and `groupby(xs, \x -> 1 < x)` have two domains, since keys are
  compared by structure. Binding the key function to a name as well makes the two keys one term.
- **A group-by inside a term copied into a type**, a group-by's key function, a comprehension's
  guard or a refinement predicate, keeps its collection inline. A binding there would stand
  inside a refinement predicate, which A-normalization never reaches, and every copy of the
  enclosing term holds the group-by written out alike.

### The key domain is the key morphism's image

`present_key_domain` in `lower/exprs.rs` constructs
`{K | __elem ▷ ((c ≫ key) ▷ collection_contains)}`, where `c` is the temp the group-by's
collection is bound to, or the collection where it stays in place.
`comprehension::run` rewrites `c ≫ key` as it rewrites a loop, to
`λ __iter_record → __iter_record ▷ c ▷ key`, the key at each of `c`'s positions. The predicate
retains the producer morphism rather than an opaque key-set identifier. Its structural identity
therefore depends on the named term and its free references, not merely on the keys that term
happens to produce.

The helper shares one `SharedHole` between the refinement base and the morphism's codomain.
Using only the builtin scheme would leave a one-way bound instead of establishing that identity.
`lower_groupby` returns the domain so re-keying consumers reuse both its key type and its
predicate allocation. Independently constructing a similar domain would create separately
inferred predicate copies.

The key domain is stamped during lowering. Delaying it until coalescing can leave a keyed-sum
entry constraint with an unresolved candidate rather than the concrete membership-bearing domain
it needs. An unresolved candidate's membership is decided where it materializes
([Membership is decided at materialization](type-inference.md#membership-is-decided-at-materialization)).

Key types must support equality. Products compare componentwise, and runtime lookup pivots
a computed product key into one value for comparison with stored product keys.
There is no requirement that keys be scalar base types.

`Converse` separates two domains during planning: the extraction morphism produces keys of
base type `K`, while its resulting partition is typed over the present-key domain. Using one
domain for both would impose membership on extraction or lose the partition's restriction.

The membership predicate can remain embedded in a type without becoming an executed membership
test. `fn_of_bare_predicate` returns `f` directly for a bare `__elem ▷ f` predicate.
An occurrence that remains in a type is not thereby a compiled runtime `CollectionContains`
operator. The surface `in` expression does not produce one: `e in c` lowers to a count of the
items equal to `e` ([Membership and `len`](lowering.md#membership-and-len)).

An iteration site over a present-key domain enumerates the keys instead of testing membership:
its source is `𝑚 ▷ converse ▷ map_domain`, the image of the membership's collection `𝑚`, and the
domain's other refinements restrict it (`membership_keys` in `planning/iterate.rs`). A
comprehension whose element ignores the group reaches this, `[1 for g in groupby(xs, key)]` over
a list `xs`, or `[1 for v in ages]` over a map `ages`, since nothing applies the partition.

The source enumerates the domain level by level (`domain_keys` in `planning/iterate.rs`). A level
takes its keys from its membership when it has one and from its base otherwise, and its other
refinements restrict those keys. A product with a refined or projected component takes each
component's keys this way, broadcasts each later component's keys over the earlier ones with
`const`, and `uncurry`s them to the one level of tuple keys the domain states. A component reads
no other component, since a dependence is a dependent tuple, so the broadcast is exact. Over a map
`ages` with two entries, `[1 for v in ages for w in [1, 2]]` enumerates the two keys of `ages`
under each of two positions. A hash join's leaf iterates its arm's extent rather than its keys,
so a join with such a component is refused as an internal error (`extent_iteration` in
`planning/join.rs`).

Take `ages = map([("a", 1), ("b", 2)])`. The membership's collection `𝑚` is `ages ≫ key`, the
entries' key column `[0 ↦ "a", 1 ↦ "b"]`, and its image is `{"a", "b"}`, so `[1 for v in ages]`
iterates the two keys. The map `ages` itself is `["a" ↦ 1, "b" ↦ 2]`, whose image is the values
`{1, 2}`.

Producer-bearing domains expose two limitations:

- A producer term is embedded in the type, so its structure can appear at many type sites.
- Different spellings, such as a bound source and its inlined literal, need not reconcile.
  The [SMT fallback](type-inference.md#semantic-entailment-as-a-fallback) does not supply
  collection-membership axioms or a general producer-identity proof.

The producer's input position supplies the witness for
[membership from a source position](#membership-from-a-source-position).

### Constructor lowering: runtime `groupby` now, constant-folding later

The implemented re-keying constructors return concrete data functions:

| Constructor | Key morphism | Group collapse | Result |
|---|---|---|---|
| `set(xs)` | Identity on an element | `Drain` | Present-key domain to `unit`. |
| `map(entries)` | First projection of a pair | `Sole`, then second projection | Present-key domain to the entry value. |

`lower_rekeyed` builds both, over the collection's one binding. It retains the domain returned by
`lower_groupby` and eta-expands the application as `λ __iter_record → __iter_record ▷ keyed ▷ collapse`.
A bare composition would expose the dependent key binder in the collapse parameter's type.
The iteration lambda carries both the present-key domain and a data-function annotation;
the refinement and function-kind stamps serve different constraints.

The collapse must consume its group. For a set, replacing `Drain` with a function that ignores
the group would leave the source without the consumer through which planning assigns an iteration
site. Duplicate set elements are absorbed by the drain; duplicate map keys reach `Sole`.

Neither constructor inserts `box`. A sum annotation requires explicit boxing, for example
`m: Map(Int, Int) = box(map([1: 10, 2: 20]))`.
`list(...)` is not a surface builtin; use `box` to introduce a list sum.
Annotation-driven insertion of these constructors remains planned.

Planning's constant fold does not evaluate an entire re-keying collection. Its scalar folding
can prepare literal elements, but the group-by remains a runtime operation. A collection fold
could construct constant keyed values and diagnose duplicate literal keys earlier; that is a
proposal, not the current error stage.

#### A duplicate key is a process fault today

`AggregateKind::accumulate` asserts that a `Sole` group has at most one element.
`map([(1, 10), (1, 20)])` therefore compiles and panics while executing the duplicate group,
in both debug and no-assertions builds. The assertion is not a returned compile diagnostic or
an Option-valued lookup result.

The runtime has no query-data fault channel for this operation. The CLI host does not catch this
panic in its scheduler loop, so a duplicate key terminates the process and fails every request it
is serving. Replacing the assertion with an arbitrary winner would change map construction
semantics.
A query-local fault channel and compile-time checking of constant collections are separate work.

`set([1, 1])` instead consumes the repeated group with `Drain` and produces one key.
Explicit `map([k: v for ...])` uses the same constructor path. Implicit re-keying selected
only by an annotation or lookup remains planned.
Literals are not the fault boundary: a map comprehension built from request data inherits this
process fault. The appropriate failure behavior for that case remains an open decision.

## Operations: how the trait layer dispatches [Planned]

The intended source interfaces are owned by
[collection types](../../../docs/chl-spec.md#63-direction-collection-types-decided),
[subscripts](../../../docs/chl-spec.md#39-subscript-and-attribute-access), and
[iteration](../../../docs/chl-spec.md#46-for--iteration).
This section records the proposed implementation strategy, not today's dispatch.

The proposal assigns per-type `Iterable`, `Index`, `Membership` and `Ordering` operations.
These collection interfaces are distinct from the solver's implemented arithmetic/comparison
trait tables. General contextual-parameter/typeclass resolution remains future work.

- `for x in c` iterates `Iterable::elements(c)`, which places the requirement
  `Iterable(𝐶)` on `c`'s type, and binds `x` to each value of its `Elements`
  ([chl-spec, 4.6 `for` — iteration](../../../docs/chl-spec.md#46-for--iteration)). A structural
  collection, including every comprehension result, is its own `Elements`
  ([type-inference.md, "A collection is answered off the table"](type-inference.md#a-collection-is-answered-off-the-table)),
  and a polymorphic `def` generalizes over the requirement. The instances for the nominal
  collections are built in: keys for `Set`, entries for `Map` and `FullMap`. A nominal type is
  related only to itself, so every producer of a value names the same head and the instance does
  not depend on where the value flows.
- Optional lookup would decide membership at runtime; proven access would require a key
  refinement. The surface spellings are governed by the CHL reference, not duplicated here.
- Membership would test map/set domains and list/collection values. A key-membership guard
  would introduce the evidence required for proven lookup.
- Ordering would come from positional domains or an explicit ordering instance, rather than
  the incidental storage order of keyed data. Loop-carried dependencies and collection order
  remain distinct questions.
- `keys(c)` and `values(c)` ([The `Indexable` trait](#the-indexable-trait)) and the method
  `items` of `Map` and `FullMap` would expose lazy views without copying collection data. The
  nominal `Map` has no edge to `Collection(V)`
  ([Telling `Set` and `Map` apart](#telling-set-and-map-apart-decided)), so these views are the
  only route to one, and `sum(m)` is an error where `sum(values(m))` is not.
  Current value iteration permits `sum(m)` when the values support summation.

The suggested re-pairing of an existing keyed domain is a representation plan, not an implemented
runtime-free conversion API. No surface view constructor should be inferred from these names.

### The `Indexable` trait

`Indexable(C)` associates the key-to-value function of a collection as `Values`.
`summon(Indexable(_))::values(c)` returns a structural collection unchanged or reads the
function supplied by a declared instance. The result is a structural collection.
[The collection rule](type-inference.md#a-collection-is-answered-off-the-table) relates the
operand to the associated type without resolving it during emission.

Both subscript forms first read the collection's `Values`. The checked result's
refinement names the actual keys, not just their comparison type.

`std` reaches the trait through two prelude functions. `values(c)` calls
`summon(Indexable(_))::values(c)`. `keys(c)` is `@Builtin`, and lowering gives it the body
`c ▷ Indexable::values ▷ unbox ▷ map_domain` (`keys_body` in `lower/stmts.rs`). `unbox` reads a
boxed collection's witness as a loop reads its source. `map_domain` keeps a collection's domain and
maps each key to itself, with the scheme `∀𝑑 𝑣. ((𝑘: 𝑑) ⤇ 𝑣) ⇒ (𝑑 ⤇ 𝑑)`. A data domain is
invariant, so the scheme gives the result the collection's own domain, and a key drawn from
iterating `keys(c)` is a key of `c`.

## Lookup: membership discharge

The proven lookup `c[k]!` lowers as a checked lookup followed by ordinary Option extraction.
It requires a proof that the key is a member. `c[k]` requires a compatible key type and decides
membership at runtime, returning `Option`. The
[CHL reference](../../../docs/chl-spec.md#39-subscript-and-attribute-access) owns the spellings.

A `FullMap(K, V)` parameter with a key of type `K` supplies that proof.
That typing rule does not construct a value at such a domain. A concrete keyed domain requires
its own membership evidence; a known source element does not currently acquire it automatically.
A list's proven lookup accepts an `Int` key whose refinement entails the range bound, such as
`xs[1]!` over `0..3` (see
[Semantic entailment as a fallback](type-inference.md#semantic-entailment-as-a-fallback)).

### The checked lookup `𝑐[𝑘]`

Lowering emits `(c, k) ▷ lookup?`. `emit_apply` intercepts that builtin application and uses
`emit_lookup_checked` rather than the ordinary collection-application rule:

1. Read the `Values` type through the values term. A sum's witnesses are projected through
   that term; the actual domain is not replaced with a kind bound. The term is the one the
   operand's discharges leave (`Typing::lookup_operand_term`), so a projection names the
   collection the program wrote rather than an A-normalization temporary inside the lookup. A
   key of `keys(𝑚)` projects the same sum through `values(𝑚)`, and the two projections are one.
2. `Typing::as_data_function_at` states a data-function shape even when the values' type is
   still unresolved. `Typing::keyed_value_at` substitutes the key term into the dependent
   codomain.
3. The compiler's structural key comparison requirement, `__LookupKey`, waits on the values
   type. Each arriving data function supplies the comparison types of its positions.
   A `UIntRanges` witness supplies `Int`, so a list's checked lookup at a key outside the
   range, negative or past the end, types and answers `none`; a `LosslessSubtypesOf(K)`
   witness supplies the
   comparison type of `K`. An enumerated kind supplies each distinct comparison type
   separately. The requirement states `Equatable(K, P)` of the key at its own type `K` and each
   such position comparison type `P`. It neither joins them nor bounds the key by a particular
   set of present positions.
4. The rule returns `Option(V)` refined by the membership judgment below and stamps the
   builtin with its full function type. It imposes no equality requirement on the payload.

A structural bound may deliver the values type after emission, including for an unannotated
parameter or a bounded parameter. The comparison rule must not read or pin a variable's
current lower bounds. The key's comparison type removes refinements without removing record
fields; comparing keys of different widths therefore does not silently project them to their
common fields. A tuple is a product, not a collection lookup target.

Emission computes the dependent result once. Later type checks recover the answer from the
stamped operator type rather than substituting again into its predicates. A second discharge
could produce a different embedded term.

#### The checked lookup's refinement

For the actual, projected domain `D` of `c` and the lookup key `k`, inference states

```
{Option(V) | (k : D) == not __elem.is_none()}
```

Here `k : D` is a proof-only `Member` term. Its domain is a type slot: the demand for the
values' function shape supplies that slot through the graph. It does not read the current
lower bounds of the collection. The key term is transported through the recorded discharges
of A-normalization temporaries, so a result can leave the operand's scope or become the
element type of a larger collection.

When a consumer demands that the answer excludes `none`, the refinement deficit rule can
use an already available proof, such as a matching constructor arm. Otherwise it checks
whether the key is in `D` under the lexical facts at the demand site, including an enclosing
arm's guard. It can also prove membership through `type(k) <: D`, which can infer a parameter's
key bound.

A deferred requirement keeps the key and the demand site's proof scope. It watches the
collection's domain equations and checks each actual domain they supply, in either arrival
order. Only the key can receive inferred bounds from this check. If a delivered domain refines
an open base, the predicate can constrain the key immediately. Settlement then checks
membership over the joined base and key types, as later passes will read them.
A delivered domain with any other open component remains unsupported.

Membership in a domain that is a key morphism's image is proven by two rules,
[Membership from a source position](#membership-from-a-source-position) and
[Membership in an enumerated image](#membership-in-an-enumerated-image).

A demand that the answer is `none` states that every actual position differs from the
queried key: `D <: {K | __elem != k}`, where `K` is the domain's comparison shape.
Absence still records an upper edge with the lexical facts at the demand site. The SMT
encoder decides encodable disjointness, not arbitrary membership predicates.

Coalescing reads the actual eliminated values type to stamp the member's domain, rather
than materializing the upper or lower proof demands as the collection's keys. Where a
parameter is still opaque, the demand shape supplies its input position. In particular,
a positive proof cannot replace a range by the queried key's singleton, and a negative
proof does not stamp an extra exclusion onto that range.

`Option::value` is an ordinary method call, including after binding the result of a lookup to
a name. Inlining checks the same membership precondition. Both checked and proven lookup use the
same option tile at runtime.

#### Which guards supply a fact

A guard supplies a fact to its own arm's body when a type may state it and it reads no mutable
variable (`smt::guard_facts`). A type may state names, literals, tuples, lists, records,
constructor applications, operators, projections, and applications of `ctor_is`, `ctor_payload`,
`box`, `insert` and the checked lookup (`smt::type_may_state`). A `match` arm supplies its arm facts
instead ([Arm facts](type-inference.md#arm-facts)).

A tag test or a payload projection of an `Option` is read as `ctor_is` or `ctor_payload`
(`smt::ctor_tests`). After inference a `match` becomes a guard over its scrutinee's tag, and the
transaction phase reads a pattern's payload as a projection, so these are the spellings an arm's
fact and the lookup it proves take in a later check. A guard `{ 𝑐 → 𝑏; true → false }`, which the
transaction phase builds for an arm nested in another, supplies `𝑐` and `𝑏` as two facts. A read
after a write in the same transaction reads the written map as `(𝑐, 𝑘, 𝑣) ▷ insert`, which is why
a type may state `insert`: a fact about that map's entry and the `!` it proves name one lookup.

These prove `c[k]!` in the arm they guard:

- a comparison bounding the key, alone or in a conjunction: `xs[k]! if 0 <= k and k < 3 else 0`,
  `m[k]! if k == 2 else 0`;
- a name bound to such a comparison: `ok = 0 <= k and k < 3` then `xs[k]! if ok else 0`;
- a `match` on the lookup's result: `case Option::some(_): r!`, including a write path through
  the entry, `case Option::some(_): c[k]![x] := v`, and a key read out of an enclosing arm's
  payload, `case Option::some(p): match c[p]: case Option::some(_): c[p]! += 1`.

These supply no fact:

- An earlier guard's negation. An `elif` or `else` arm holds only its own guard, so
  `0 if k < 0 or k >= 3 else xs[k]!` proves nothing.
- A method call. In a guard, `r.is_none()` is a call to the method's function, so
  `r! if not r.is_none() else 0` and `xs[k]! if not xs[k].is_none() else 0` prove nothing. A
  refinement predicate reads the same call as `ctor_is(Option::none)`
  ([A constructed value states its constructor and payload](nominal-types.md#a-constructed-value-states-its-constructor-and-payload)).
- A guard that reads a mutable variable.

#### Runtime readiness and answer shape

`CheckedLookup` searches the domain for each key. A present key supplies `some` with the
selected codomain tile. A missing key supplies `none` once the domain states that position
complete. An undecided key contributes no answer.

A list's keys are the `Int`s from 0 (`src/interpreter/design-operators.md`, "List indices as
keys and as values"). A list holds no negative key, so a negative key answers `none` at once,
whatever the collection has delivered.

The `some` arm keeps the layout of the value it reads. A collection payload supplies a
function tile, a record supplies a tile per field, and a variant supplies a tile per arm.
The tag can arrive while the payload is still growing. A boxed input supplies its selected
binding in the layout of the binding's value type.

A checked lookup compiles in one of two shapes:

- A shared collection independent of the key iteration. `simplify` turns
  `⟨const(c), g⟩ ≫ lookup?` into `g ≫ (c ▷ curry(lookup?))` so the collection is read
  as a separate source.
- Paired collection/key rows. A row can supply its own collection as a tiled run or a
  boxed map. Answers keep the input rows' domain positions.

[Checked lookup](../../interpreter/design-operators.md#checked-lookup) states the runtime operator
and its releases.
The collection docs do not promise query completion from an Option result type alone.

### Membership from a source position

A position in the input domain of a key morphism witnesses membership of the key it produces. The
key domain is the image `𝐼` of a source read through the key morphism, over the source's domain
`𝐷`. A key `𝑘` is a member of `𝐼` when all three hold (`smt::image_contains_at_a_read`):

- the scope holds a fact `𝑥 ≡ 𝑝 ▷ 𝑠` for a name `𝑥` that `𝑘` reads;
- the domain of `𝑠` is `𝐷`;
- `𝑘`, with `𝑝 ▷ 𝑠` in place of `𝑥`, equals `𝑝 ▷ 𝐼`.

Inference and inlining record the fact `𝑥 ≡ 𝑝 ▷ 𝑠` between an immediately applied lambda's value
parameter and its argument. In a comprehension, that argument is the collection read at the
iteration position.

The two sides of the equality are equal when their normal forms are the same term modulo type
slots, with A-normalization temporaries and literal bindings replaced by their definitions. With
`g = groupby(c, \v -> v * 2)` and `x` drawn from `c`, `g[x * 2]!` is proven and `g[2 * x]!` is
not. They are also equal when both enumerate
([Membership in an enumerated image](#membership-in-an-enumerated-image)) to the same literal at
every position.

A key morphism can call a generalized function binding, as `groupby(c, k)` calls `k`. The group's
payload type then holds a predicate that calls `k`, and a specialization placed under a binder keeps
`k`'s specialization frame in scope
([A specialization stands where its types are in scope](type-inference.md#a-specialization-stands-where-its-types-are-in-scope)).

A key whose type names a sum's witness through the sum's value is a member by its type; see
[Projecting a sum's witness](#projecting-a-sums-witness).

### Membership in an enumerated image

An image enumerates when it is a literal list, a literal list composed with projections
(`ps ≫ .a`), or a one-parameter lambda that reads a literal list at its parameter and projects the
element (`smt::literal_image`). A projected list must keep its own domain `0..𝑛`. The enumeration
is the projected elements in position order.

When an image enumerates to integer, Boolean or string literals, inference stores them as a literal
list in the membership predicate (`smt::materialize_literal_image`). The SMT encoder states
membership in that list as a disjunction of equalities. Membership in the key domain of
`map([1:10, 2:20])` is equality to `1` or `2`. The domain carries the evidence through a function
argument, and each specialization checks the membership demand against the domain of its own
argument.

No other image enumerates. A literal key is not proven a member of the image of a comprehension
that builds its elements (`map([(k, 1) for k in [1, 2, 3]])`), of a filtered comprehension, or of a
key morphism that computes rather than projects (`groupby(ps, \p -> p.a + 0)`). Such an image
proves membership only from a source position. Two images that do not enumerate can still be
compared by structural predicate equality.

## Removing an entry

`(𝑐, 𝑘) ▷ remove` is the collection `𝑐` without the entry at `𝑘`, and `𝑐` itself where `𝑘` is
absent. It is what the statement `c.remove(k)` denotes on a `Map` or a `Set`
([mutability.md](mutability.md#surface-marker-nodes-for-mutwrite-begin-feed)). Its type is
`Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉` in and out: the result's key domain is the argument's
without `𝑘`, another member of the same kind, as `insert`'s result is the argument's with `𝑘`.

An `Array` or a `FullMap` has no removal. Its domain is its type, so a collection without one of
its keys is not a value of that type, and inference refuses `c.remove(k)` on one.

## Projecting a sum's witness

A sum `𝑐 : Σ (σ : 𝐾). 𝐷[σ] ⤇ 𝑉` is a pair of a witness and a collection over it, and it has the
pair's two projections:

- `σᵢ(𝑐)` is the `i`th witness, as a type, counting the sum's binders outermost first
  (`Type::WitnessProjection`). It is how a type outside the sum names `σ`, which no reference to
  `σ` can do outside the sum's own type.
- `unbox(𝑐)` is the collection, at the type `(𝐷 ⤇ 𝑉)[σ ↦ σ₁(𝑐)]` (`Builtin::Unbox`), every
  binder of the sum read as its projection.

`unbox` inverts `box`: `box` pairs a collection with the one candidate its domain is, and
`unbox(box(𝑥))` is `𝑥` over `σ₁(box(𝑥))`, which erasure rewrites to that candidate.

A projection is a candidate like any other: the domain of `𝑐` outside its type is `𝐷[σ ↦ σ₁(𝑐)]`,
built by the substitution realization and erasure already perform (`instantiate_witness`). So a
sum over `σ` has domain `σ₁(𝑐)`, a filtered one `{σ₁(𝑐) | 𝑞}`, and one over a product of two
binders `(σ₁(𝑐), σ₂(𝑐))`. A plain collection binds no witness and has no projection.

The subscript counts the sum's binders, not its candidates, the term selects which value's witness
is meant, and nesting adds no positions. Two examples:

- **One binder, per row.** The jagged rows `box([box([1]), box([2, 3]), box([4, 5, 6])])` have
  type `Σ (τ : [0..3]). τ ⤇ Σ (σ : [0..1, 0..2, 0..3]). σ ⤇ Int`. Every row is a sum of its own,
  and its domain is `σ₁` of that row: `σ₁(box([1]))`, `σ₁(box([2, 3]))` and
  `σ₁(box([4, 5, 6]))`, which are `0..1`, `0..2` and `0..3` at runtime. A loop over the row
  `𝑡(𝑥)` at outer position `𝑥` ranges over `σ₁(𝑡(𝑥))`, whose keys are that row's own. The outer
  list is a separate sum with a `σ₁` of its own, whose one candidate is `0..3`.
- **Three binders, one value.** With `c : Bool`, the comprehension

  ```
  [x + y + z for x in (box([1]) if c else box([1, 2]))
             for y in (box([3]) if c else box([3, 4]))
             for z in (box([5]) if c else box([5, 6, 7]))]
  ```

  has type `Σ (σ : [0..1, 0..2]). Σ (τ : [0..1, 0..2]). Σ (υ : [0..1, 0..3]). (σ, τ, υ) ⤇ Int`:
  one collection over a tuple domain, with three witnesses. `Display` prints all three binders as
  `σ`; `CCL_SHOW_BINDERS=1` tells them apart. Outside its type the domain is
  `(σ₁(𝑐), σ₂(𝑐), σ₃(𝑐))`, and `σ₃(𝑐)` is the third generator's range: `0..1` when `c` holds and
  `0..3` otherwise.

`σᵢ(𝑐)` holds the term `𝑐` as a refinement holds its predicate: shared by `Rc` and compared by
normal form. `𝑐`'s type carries the sum's binders, so the projection reads a witness's kind and
bound off its own term. It holds the binder's position rather than its id: inference renames a
sum's binders into each consumer's scope, and the term and the position stay the same. A type that
mentions `σᵢ(𝑥)` and leaves the binding of `𝑥` substitutes `𝑥`'s definition, as any type naming a
`let` binder does ([`let` binders and scope exit](type-inference.md#let-binders-and-scope-exit)).
Realization rewrites `σᵢ(𝑐)` in a leg to the candidate the leg chose. It reads the witness off the
term the projection holds, under the id that term was typed with.

### Typing

`unbox` has no scheme: its result type is the sum's body as a function of the witness, which a
scheme cannot quantify over. Inference types each use as an elimination
([An elimination reads a sum through a term](type-inference.md#an-elimination-reads-a-sum-through-a-term)),
and once every argument is settled the pipeline removes each `unbox` of a plain collection
(`drop_plain_unboxes` in `src/ccl/context.rs`). The post-inference check, which knows the
argument's sum, stamps `(𝑐 : Σ (σ : 𝐾). 𝐷[σ] ⤇ 𝑉) ⇒ 𝐷[σ ↦ σ₁(𝑐)] ⤇ 𝑉` (`ty::unbox_type`) and
holds it to that rule (`check_unbox`), as it does `strength_over`'s. Applying either type
discharges `𝑐` to the argument. A determined witness projects to its one candidate
(`ty::projected_witness`), so where every witness is determined the result reads no `𝑐`, and the
type binds none. A key typed `σ₁(𝑐)` then applies to `unbox(𝑐)` as to any
collection over that domain. Two projections are equal when their positions are and their terms
are equal by normal form.

A witness with no key bound has no extent: one over `Type`, or over `Enumerated` candidates whose
key types differ. A consumer that needs the extent of a projection of one refuses it by name.

### A projection at runtime

A projection has no runtime representation of its own. A sum's value is a `Tile::DataFunction`
holding its keys in its domain column, and the extent of `σᵢ(𝑐)` is the `i`th witness's key bound
(`OpConversionContext::witness_domain_extent`). `unbox(𝑐)` is `𝑐`'s value tiled at that bound: a
one-leg flat merge where the value stands at its own domain, as a `[1, 2]` bound as a `List(Int)`
stands at `0..2`, and `𝑐`'s operator where it already stands at the bound or is a collection
materialized into a value, which carries its keys. A witness over the universe, such as a
`Collection(𝑇)`'s, bounds no key type, so `unbox(𝑐)` is `𝑐`'s operator unchanged.
`unbox(𝑐)` carries `𝑐`'s keys, so it is an iteration source exactly when `𝑐` is. No
`IterateExtent` ranges over a projected domain, since it would enumerate the whole bound.

### A `for` loop over a sum

`mut_elim` types the history of `for 𝑥 in 𝑐` over `𝑐`'s projected domain, and the body reads the
item as `__pos ▷ unbox(𝑐)`. The induction driver takes its positions from the source tile's keys,
as for a map source ([The store](../../interpreter/design-operators.md#the-store)).
An accumulator-free loop that appends to a Feed also maps over `unbox(𝑐)`, so the position type
names the source's projected domain.

A source `𝑒` that is not a variable and reads nothing an enclosing loop binds or writes is bound
first, as `let __src = 𝑒 in for 𝑥 in __src` (`mut_elim::bind_sum_loop_sources`). The projection
holds `__src`, and a pass rewriting `𝑒` rewrites the binding's definition. The binding stands
outside every enclosing loop, so the domain depends on no enclosing position. A source computed per
position of an enclosing loop is held as written.

A loop over an outer loop's element ranges over the projected domain of that element, so the
nested positions are a dependent tuple whose second component is `σ₁(𝑡(𝑥))` for the row `𝑡(𝑥)`
the outer position `𝑥` reads. Its keys at `𝑥` are the row's own:
`(λ 𝑥 → unbox(𝑡(𝑥))) ≫ map_domain` (`planning/correlated.rs`, `row_keys_family`).

## Compiling a conditional collection

```
c: Bool = True
sum(box([1, 2]) if c else box([1, 2, 3]))
```

The arms have domains `0..2` and `0..3`. The `Case` therefore has type
`Σ (𝜎 : [0..2, 0..3]). 𝜎 ⤇ Int`, retaining the selected arm's domain; see
[The domain join needs `box`](type-inference.md#the-domain-join-needs-box).

`planning/conditionals.rs` realizes a conditional collection as a union of restricted arms,
`⧺ᵢ (armᵢ | π̂ᵢ)`. Each restriction is the arm's first-match path condition. Exactly one
condition holds; only that leg can contribute rows, though the selected arm may itself be
empty. The union is a `Realized` node typed as the sum, each leg the sum's body at one candidate;
see [A realized conditional is typed as its sum](type-inference.md#a-realized-conditional-is-typed-as-its-sum).
At runtime the value is the leg holding rows, keyed by its own keys: op-conversion compiles it as
a flat merge at the key bound the sum's type declares (`UnionOperator::new_flat_over`), so no key
carries its leg's tag.

Every other sum is materialized: its `box` stays, and the value carries its keys. `box` is the
identity at runtime, since a collection carries its own domain, so a sum over one candidate
compiles to the operators its collection does. This supports `List(𝑇)` over `UIntRanges` and
`Map(𝐾, 𝑉)` over `LosslessSubtypesOf(𝐾)`: `extent_of` supplies a key bound, not an enumeration.
Iteration planning places an `iterate` beneath a standing `box`, and beneath `unbox(box(𝑥))`,
since an applied function's argument is a stream of its own (`planning::iterate::under_box`).

A materialized collection still cannot supply an `IterateExtent` from its type alone.
The standalone `WitnessRef` case in `extent_of` rejects that use. A comprehension can
instead compose its generator with the collection, taking the keys from its values; see
[Sum-source generators](optimization.md#a-generator-over-a-sum-composes-with-its-source).

A `for` loop over a sum types its history over the source's domain; see
[A `for` loop over a sum](#a-for-loop-over-a-sum).

A row a jagged list literal reads from a mutable variable does not compile: op-conversion converts
the literal as a constant, and takes a collection-valued element only written out as a list literal.

A conditional is realized where it stands. The `Case` is replaced in place by a `Realized` node
typed as the `Case` was, which keeps the `Case` as the term it stages. Every consumer reads the
conditional through `unbox`, over the projected domain `σ₁(𝑐)` of the `Case` term `𝑐`, so a
consumer's types hold the conditional rather than name its witness. The check after planning
rebuilds a consumer's result from the realized tree, and normal form reads the `Realized` node as
the `Case` it stages, so the rebuilt result equals the recorded one
([The check after planning reads planning's rewrites back](type-inference.md#the-check-after-planning-reads-plannings-rewrites-back)).
A `let`-bound conditional is realized once, in its binding, and its consumers share it.

Unboxed arms sharing a domain need no sum; boxed arms sharing a domain still have a
one-candidate sum. A same-domain boxed conditional is realized like any other, and the realized
conditional's type keeps its binder.

### A `match` selecting a collection

A `match` in value position whose arms are collections is a conditional collection. Lambda
elimination rewrites it to a guard `Case` and leaves it standing, as it leaves an `if` whose arms
are collections (`value_tag_case_to_guard_case`). Arm `𝑐ᵢ(𝑤ᵢ) → 𝑒ᵢ` becomes the guard
``𝑠 ▷ variant_is(`𝑐ᵢ)`` with body ``𝑒ᵢ[𝑤ᵢ ↦ 𝑠 ▷ variant_project(`𝑐ᵢ)]``. The tags are exhaustive,
so the last arm's guard is `true`. Planning realizes the result as it realizes any conditional
collection.

A `match` with one arm selects nothing, and lambda elimination binds its payload instead:
`match 𝑠 { 𝑐(𝑤) → 𝑒 }` is ``let 𝑤 = 𝑠 ▷ variant_project(`𝑐) in 𝑒``.

``variant_project(`𝑐)`` applied to one variant value, rather than to a collection of them, is the
payload: the collection itself where the payload is one. A value known to carry another tag holds
no rows of a collection payload, so that projection is the empty collection, complete. An unselected branch reads that projection, so its empty result completes the union.

### A conditional chosen per row

A conditional whose condition reads a loop's or a comprehension's variable chooses an arm for each
row:

```
for i in [1, 2]:
    out << sum([1, 2] if i > 1 else [3, 4])
```

Row `i = 1` takes `[3, 4]` and row `i = 2` takes `[1, 2]`, so the sink receives `7` and `3`.

Realization does not compile this conditional. The loop body is a lambda over the row, and lambda
elimination, which runs before planning, replaces the `Case` in it with one leg per arm:

```
⊔ᵢ (filter_values(π̂ᵢ) ≫ (armᵢ ▷ const))
```

A leg keeps the rows that pass its gate `π̂ᵢ`, the arm's first-match path condition, and gives
each of them its arm. Every row passes exactly one gate, so the union of the legs holds one value
per row.

A conditional in a filter's predicate compiles the same way, because the predicate is planned as a
lifted term ([Planning a lifted term](optimization.md#planning-a-lifted-term)):

```
out << sum([x for x in [1, 2, 3, 4, 5, 6, 7, 8] if x > sum([1, 2] if x > 4 else [3, 4])])
```

#### Boxed arms

Arms over one domain give every row a collection over that domain. Boxed arms over different
domains give each row a collection over the domain of the arm it selected:

```
for i in [1, 2]:
    out << sum(box([1, 2]) if i > 1 else box([3, 4, 5]))
```

Each row's value has type `Σ (σ : [0..2, 0..3]). σ ⤇ Int` and carries its own `σ`, so each
arm keeps its `box`, as every `box` does. A consumer that iterates a leg's arm finds the list
beneath the `box` (`mark_component_source`).

A loop over a conditional chosen per row reads it through `unbox`, so a type after the loop holds
the conditional as written, `σ₁({ 𝑔(𝑥) → 𝑎; true → 𝑏 })`, while the tree holds its fan-out. Normal
form reads the fan-out applied to the row back as the `Case`, so the two compare equal
([Predicates are compared by normal form](type-inference.md#predicates-are-compared-by-normal-form)).
A-normalization binds the conditional ahead of the loop, and lambda elimination makes that binding
a collection over the enclosing positions. Nothing feeds a fan-out standing in a binding, so
planning puts an `iterate` over those positions in front of it (`iterate::is_iteration_bearing`).

#### At runtime

The legs are one stream of rows, split by their gates. `UnionOperator` merges them back into one
collection keyed by row, including where each row's value is a collection. Where boxed arms give
rows different domains, the merged collection keys each row's values by the bound the node's type
declares, the bound a list literal of boxed rows has
(`OpConversionContext::witness_domain_extent`).

### A leg is an arm

Each leg is one arm, gated by its first-match path condition `π̂ᵢ`. The arm's types are written at
the `Case`'s witness, which the leg instantiates with the arm's domain, in its refinement
predicates as well (`read_the_arm_instead` and `instantiate_witness_in_types` in
`src/ccl/planning/conditionals.rs`).

An arm typed `List(Int)` carries its domain in its value. A result over `UIntRanges` or
`LosslessSubtypesOf(𝐾)` can use `unbox` and the arm's domain projection. The result type supplies the
extent bound, and [checking the legs](type-inference.md#a-realized-conditional-is-typed-as-its-sum)
checks the projected domain for membership. For `Enumerated`, each candidate needs a leg with
a known domain. A nested conditional without such a domain stays for operator conversion.

Two conditional generators in one comprehension are two `Case`s, each realized where it stands.
The comprehension reads each source through `unbox`, so its domain is the product of their
projected domains, `(σ₁(𝑎), σ₁(𝑏))`, and each generator iterates the keys its realized source holds.
No union is read at a projected index.

