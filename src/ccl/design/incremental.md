# Incremental view maintenance

**[Proposed].** `src/ccl/materialize` implements a fragment of the calculus
([The implementation](#the-implementation)). This document defines the calculus that maintains an
in-transaction materialized view
([mutability.md, "In-transaction materialized views"](mutability.md#in-transaction-materialized-views)).
It has five parts, and each part is computed from the one before:

1. A **change structure** for every CCL type: what a change to a value of that type is, and how it
   applies ([Change structures](#change-structures)).
2. A **derivative** `𝒟⟦𝑡⟧` for every term `𝑡` of the view's body: a CCL term that computes the
   change of `𝑡` from the changes of its free variables
   ([The derivative](#the-derivative)). Composition comes from the chain rule. Each primitive states
   its class (linear, bilinear, aggregate, or neither), and its derivative follows from the class.
3. The **state** the derivative reads: which intermediate values become hidden cells, read off the
   derivative term ([State](#state)).
4. A **correctness** theorem and the obligations each primitive owes it
   ([Correctness](#correctness)).
5. A **cost judgement** over the derivative term, which accepts a `@Materialize` definition or
   rejects it at the subterm that scans a stored collection ([Cost](#cost)).

The calculus follows the incremental λ-calculus (Cai, Giarrusso, Rendel and Ostermann, "A Theory of
Changes for Higher-Order Languages", PLDI 2014), its change-action generalization (Alvarez-Picallo,
Eyers-Taylor, Peyton Jones and Ong, "Fixing Incremental Computation", ESOP 2019), and DBSP (Budiu,
Chajed, McSherry, Ryzhyk and Tannen, "DBSP: Automatic Incremental View Maintenance for Rich Query
Languages", VLDB 2023). Where it departs from them, the departure follows from a property of CCL and
the section says which.

## Notation

- `d𝑥` is a change to `𝑥`, and `𝑥⁺` is `𝑥 ⊕ d𝑥`, the value after the change.
- `𝑣 ⊕ 𝑑` applies a change and `𝑣′ ⊖ 𝑣` is the change from `𝑣` to `𝑣′`. These are the change
  action of this document. They are not the tile combination `⊕` of
  [semantics.md, "Instances"](../../../docs/operational-semantics/semantics.md#instances).
- `𝒟⟦𝑡⟧` is the derivative of the term `𝑡`. Its free variables are those of `𝑡` and a change
  variable `d𝑥` for each free `𝑥`.
- `⊥` is an absent entry. An entry change `⟨𝑜 ↦ 𝑛⟩` takes an entry from `𝑜` to `𝑛`, where each
  of `𝑜` and `𝑛` is a value or `⊥`.
- `Bag(𝑉)` is the ℤ-weighted multiset over `𝑉`: a finite map `𝑉 ⇀ ℤ∖{0}` under pointwise `+`.
  It is DBSP's ℤ-set. It is not a CCL type; it appears only as state ([Aggregates](#aggregates)).
- `𝜅` is a cost ([Cost](#cost)).

Terms are written in the symbolic form of `src/ccl/symbolic.rs`. Examples give CHL source and the
CCL that
[ir.md, "Lambda/Apply encoding of collection iteration"](ir.md#lambdaapply-encoding-of-collection-iteration)
lowers it to. The CHL in the examples follows `docs/chl-spec.md`. Compiled CHL differs from it in
three spellings:

- **A lookup is an `Option`.** `𝑐[𝑘]!` is refused unless the checker proves `𝑘` present, so a
  per-element lookup such as `products[𝑜.sku]!` is written as a helper that matches on `𝑐[𝑘]`.
- **A comprehension over a group-by keeps its keys.** `[Agg(𝑔) for 𝑔 in groupby(𝑐, key)]` is
  keyed by the group key, and `box(…)` holds it as a `Map`. Two binders over a map,
  `for 𝑘, 𝑣 in 𝑚`, do not iterate its entries.
- **A set inside a map is boxed.** `box(set(…))` holds a set whose element type is refined by the
  group it came from.

The test `acceptance_views_as_plain_functions` (`tests/it/compilation_pipeline/materialized_views.rs`)
runs the filtered sum, the per-key sum, the join with a lookup and the per-group max in these
spellings.

## Where the transformation runs

The first inlining exposes the helpers a view calls. The derivation runs on that typed tree,
before exception elimination. A second inlining replaces calls with the residual. The splice
then places maintenance at write sites before `transact_phase`.

- **The rules are type-directed.** The change structure of a value is chosen by its type
  ([Change structures](#change-structures)), so the transformation needs inferred types.
- **Helpers are inlined.** A helper function that a view calls is part of the view's term after
  inlining. A per-element lambda that reads a cell is then visible as a closure, and the
  [support rules](#support) apply to it.
- **The comprehension encoding is in place.** A comprehension is the `cast`/`λ`/`uncurry` term
  that `ccl/comprehension.rs` builds, so the rules are stated over `Apply`, `Lambda`, `Cast` and
  builtins, not over surface comprehensions.

The derivative terms are minted after inference, as `transact_phase` mints `BeginTxn`, and carry
their types. The post-phase check types them.

For a parameterless root with view declarations, `cambra check` runs the linked program through
the derivation and its cost judgement. It stops before the splice checks individual writes
(`cambra_check_refuses_the_view_a_run_refuses`).

## Change structures

A **change structure** on a type `𝑇` is a family of change sets with five operations:

| Operation | Type | Meaning |
|---|---|---|
| validity | `𝑣 ⊢ 𝑑 : Δ𝑇` | `𝑑` is a change that applies to `𝑣` |
| apply | `𝑣 ⊕ 𝑑 : 𝑇` | the value after the change |
| difference | `𝑣′ ⊖ 𝑣 : Δ𝑇` | a change from `𝑣` to `𝑣′` |
| nil | `0_𝑣 : Δ𝑇` | the change that leaves `𝑣` as it is |
| composition | `𝑑₁ ; 𝑑₂ : Δ𝑇` | `𝑑₁` then `𝑑₂` |

The laws, for every `𝑣`, `𝑣′` and valid `𝑑₁`, `𝑑₂`:

1. `𝑣 ⊢ 𝑣′ ⊖ 𝑣` and `𝑣 ⊕ (𝑣′ ⊖ 𝑣) = 𝑣′`.
2. `𝑣 ⊢ 0_𝑣` and `𝑣 ⊕ 0_𝑣 = 𝑣`.
3. If `𝑣 ⊢ 𝑑₁` and `𝑣 ⊕ 𝑑₁ ⊢ 𝑑₂`, then `𝑣 ⊢ 𝑑₁ ; 𝑑₂` and `𝑣 ⊕ (𝑑₁ ; 𝑑₂) = (𝑣 ⊕ 𝑑₁) ⊕ 𝑑₂`.

Validity depends on the base value. A change that removes an entry is valid only for a collection
that holds it. This is the dependent change type of Cai et al. A structure is a **group** when
`Δ𝑇 = 𝑇`, every change is valid everywhere, `⊕` is `+`, and `⊖` is `−`. Only a group admits the
bilinear rule ([Primitive classes](#primitive-classes)). A structure in which `⊕` is an action of a
monoid without inverses is a **change action**, after Alvarez-Picallo et al.

### The structure for each type former

| Type (`src/ccl/ty.rs`) | `Δ𝑇` | `⊕` | Structure |
|---|---|---|---|
| `Int` | `Int` | `+` | group |
| `Bool`, `String`, `Unit` | `keep` or `set(𝑣′)` | replace | change action (last write wins) |
| `Record`, `Tuple` | a record of component changes, components left out are `keep` | componentwise | group if every component's is |
| `DepTuple` `(𝑖 : 𝐴) × 𝐵(𝑖)` | component changes while `d𝑖` is nil; `set(𝑣′)` once `𝑖` changes | componentwise, or replace | change action |
| `Variant`, `Nominal` (incl. `Option`) | `same(𝑑)` (same tag, payload change) or `set(𝑣′)` | payload, or replace | change action |
| `Refinement` `{𝑥: 𝑇 \| 𝑝}` | `Δ𝑇` | `𝑇`'s | `𝑇`'s, valid only where `𝑝(𝑣 ⊕ 𝑑)` holds |
| data function `𝐷 ⤇ 𝑉` | finite map `𝐷 ⇀ Δᵉ𝑉` | entrywise | change action; every change has an inverse |
| `Σ (σ : 𝐾). σ ⤇ 𝑉` (`Map`, `Set`, `List`) | finite map `‖𝐾‖ ⇀ Δᵉ𝑉` | entrywise; the witness follows | as `𝐷 ⤇ 𝑉` |
| `Fun` with `Data` kind and fixed domain (`Array`, `FullMap`) | finite map `𝐷 ⇀ Δ𝑉` | entrywise, no insert or remove | as `𝑉`'s |
| compute function `𝐴 ⇒ 𝐵` | `(𝑎 : 𝐴) ⇒ Δ𝑎 ⇒ Δ𝐵` | pointwise | as in Cai et al.; never stored |
| `History` (`Mut(𝑉, Txn)`, a cell) | the write's change `Δ𝑉` at one position | the write | the source of every change |
| `History` (`Feed(𝑇)`) | insertions at fresh positions | union | commutative monoid, not a group |

`‖𝐾‖` is the key base a sum's kind ranges over: `𝐾` for `LosslessSubtypesOf(𝐾)`, `Int` for
`UIntRanges`
([collections.md, "The six collection types"](collections.md#the-six-collection-types)).
`Δᵉ𝑉` is the entry change of [Collections change by entries](#collections-change-by-entries).

Five rows need a reason.

- **`Int` is a group, not a replacement.** The difference `𝑣′ − 𝑣` carries what a replacement
  carries, and `+` is what makes `Sum` linear. `Float` does not exist in `BaseType`
  (`src/ccl/ops.rs`); a float type would take replacement, because float `+` is not associative.
- **A dependent tuple's later component changes by replacement once an earlier one changes.** Its
  type `𝐵(𝑖)` differs from `𝐵(𝑖⁺)`, and a change between two types is outside the structure.
- **A refinement changes as its base does.** Refinement predicates are erased before op-conversion
  (`erase_refinements.rs`), and a change is applied at runtime, so the change structure is the
  erased type's. The predicate becomes a validity condition: the value after the change satisfies
  it. [Refinements and dependent types](#refinements-and-dependent-types) covers predicates that
  read a changed value.
- **A sum's witness follows its value.** A sum's value is its collection, keys and all
  ([type-inference.md, "4.7 Dependent sums"](type-inference.md#47-dependent-sums)), and the witness
  is erased at runtime. A change is a finite map over the key base, and applying it produces the
  value whose own domain is the new witness. `box` and `unbox` therefore have the identity
  derivative.
- **A compute function's change is a function, and nothing stores one.** A view's value is data,
  and a cell holds data. A function change exists only inside a derivative term, where a
  per-element lambda closes over a changed collection. The derivative of such a closure is
  reduced to collection changes by the [support rules](#support) before anything stores it.

### Collections change by entries

A change to a collection `𝑐 : 𝐷 ⤇ 𝑉` is a finite map from positions to **entry changes**. An entry
change is `⟨𝑜 ↦ 𝑛⟩`:

| `𝑜` | `𝑛` | Meaning |
|---|---|---|
| `⊥` | `𝑣` | insert |
| `𝑣` | `⊥` | remove |
| `𝑣` | `𝑣′` | replace |

- **Validity:** `𝑐 ⊢ {𝑘 : ⟨𝑜 ↦ 𝑛⟩, …}` holds when `𝑐(𝑘) = 𝑜` at each key, reading an absent key as
  `⊥`.
- **Apply:** each key's entry becomes `𝑛`.
- **Difference:** `𝑐′ ⊖ 𝑐` holds `⟨𝑐(𝑘) ↦ 𝑐′(𝑘)⟩` at each key where they differ.
- **Composition:** `⟨𝑎 ↦ 𝑏⟩ ; ⟨𝑏 ↦ 𝑐⟩ = ⟨𝑎 ↦ 𝑐⟩`, dropped when `𝑎 = 𝑐`.
- **Inverse:** `⟨𝑜 ↦ 𝑛⟩⁻¹ = ⟨𝑛 ↦ 𝑜⟩`. Composition is partial, so the changes of one collection
  form a groupoid rather than a group.

An entry change of a present entry may also be `mod(𝑑)` with `𝑑 : Δ𝑉`, a change inside the value.
`mod(𝑑)` at `𝑘` is `⟨𝑐(𝑘) ↦ 𝑐(𝑘) ⊕ 𝑑⟩` with the old value left implicit. It is the form a write
to one field takes, and it is a representation of the same change, not a second structure. Every
rule below is stated for `⟨𝑜 ↦ 𝑛⟩`. A rule that receives `mod(𝑑)` reads `𝑜 = 𝑐(𝑘)` with a point
read.

**The commit store's `Change` is this structure without the old values.** `Change::Entries` maps
keys to `Remove`, `Replace(𝑣)`, or a nested `Fields`/`Entries` change
(`src/interpreter/types/change.rs`). These are `⟨_ ↦ ⊥⟩`, `⟨_ ↦ 𝑣⟩` and `mod(𝑑)`. The derivative
of a write obtains the old value by reading the written key before the write, which `mut_read`
gives a read placed before a write. That read costs one point lookup.

### Entry changes rather than ℤ-sets

DBSP represents every collection as a ℤ-set, a multiset with integer weights, and every change as
a ℤ-set added to it. A CCL collection is a function from positions to values
([chl-spec.md, "Collections are unordered"](../../../docs/chl-spec.md#collections-are-unordered)).
Its change is keyed by position, for four reasons:

- **A map is a function.** A ℤ-set of key–value pairs states a map only while every key has total
  weight one. DBSP leaves that invariant to the query. An entry change preserves it by
  construction, and its validity condition is local to one key.
- **Equal values at two positions are two entries.** `[1, 1]` has two positions. Its ℤ-set image
  `{1 ↦ 2}` forgets which position changed. A rule downstream that reads the position, such as a
  lookup or a group's members, needs it.
- **The store records entry changes.** `Change::Entries` is keyed by position, and a transaction's
  footprint and conflicts are per key
  ([mutability.md, "Indexes"](mutability.md#indexes)). A ℤ-set change would be translated back to
  keys at every write.
- **Old values make every change invertible.** `⟨𝑜 ↦ 𝑛⟩` carries what it replaces. Batched
  maintenance needs that to evaluate a derivative at an earlier version of another source
  ([Several sources](#several-sources)).

ℤ-sets are where positions are forgotten. The image of a collection's values is a bag, and

```text
bag(𝑐) = Σ_{𝑘 ∈ dom 𝑐} [𝑐(𝑘)]          bag(d𝑐) = Σ_{𝑘 : ⟨𝑜 ↦ 𝑛⟩ ∈ d𝑐} [𝑛] − [𝑜]
```

with `[⊥] = 0`. `bag(𝑐 ⊕ d𝑐) = bag(𝑐) + bag(d𝑐)`, so `bag` is a homomorphism from entry changes to
`Bag(𝑉)`. Every aggregate consumes its input through `bag`, and every ℤ-set in this calculus is
the image of an entry change under it ([Aggregates](#aggregates)).

## The derivative

`𝒟⟦𝑡⟧` is defined by one rule per `TypedExprNode` variant. Its correctness statement is

```text
⟦𝑡⟧(𝜌) ⊢ ⟦𝒟⟦𝑡⟧⟧(𝜌, d𝜌)    and    ⟦𝑡⟧(𝜌) ⊕ ⟦𝒟⟦𝑡⟧⟧(𝜌, d𝜌) = ⟦𝑡⟧(𝜌 ⊕ d𝜌)
```

for every environment `𝜌` and valid environment change `d𝜌` ([Correctness](#correctness)).

### The generic rules

These rules are the incremental λ-calculus. They contain the chain rule: a composite's
derivative is assembled from its parts' derivatives and nothing else.

| Node | `𝒟⟦·⟧` |
|---|---|
| `Var(𝑥)` | `d𝑥` |
| `Lit`, `LoadFrom`, a closed term | `0` |
| `Lambda` (compute) `λ 𝑥 → 𝑏` | `λ (𝑥, d𝑥) → 𝒟⟦𝑏⟧` |
| `Apply` `𝑎 ▷ 𝑓` | `(𝑎, 𝒟⟦𝑎⟧) ▷ 𝒟⟦𝑓⟧` |
| `Let` `let 𝑥 = 𝑠 in 𝑏` | `let 𝑥 = 𝑠 in let d𝑥 = 𝒟⟦𝑠⟧ in 𝒟⟦𝑏⟧` |
| `Builtin(𝑝)` | `𝑝′`, the primitive's derivative ([Primitive classes](#primitive-classes)) |
| `Compose` `𝑓 ≫ 𝑔` | `λ (𝑥, d𝑥) → let 𝑦 = 𝑥 ▷ 𝑓 in let d𝑦 = (𝑥, d𝑥) ▷ 𝒟⟦𝑓⟧ in (𝑦, d𝑦) ▷ 𝒟⟦𝑔⟧` |

The `Apply` rule reads `𝑎`, the argument's old value, and the `Let` rule binds it once. A
derivative therefore holds each base subterm once, under its `let`. On a term in A-normal form,
`|𝒟⟦𝑡⟧|` is linear in `|𝑡|` ([Term size](#term-size)).

The generic rules are correct and total, but a derivative built from them alone scans. The
derivative of `map` applied to a function change `d𝑓` must apply `d𝑓` at every element, because
nothing says where `d𝑓` is nil. The rules below refine the generic ones for data. Each refinement
is a theorem about the generic derivative, never a new semantics.

### Data functions

A collection is built by a data lambda over positions,
`λ 𝑟 → 𝑟 ▷ (𝑥𝑠 ▷ unbox) ▷ (λ 𝑥 → 𝑒)`. Its change is an entry change, not a function change:

```text
𝒟⟦λ 𝑟 : 𝐷 → 𝑏⟧  =  { 𝑟 : ⟨𝑏(𝑟) ↦ 𝑏⁺(𝑟)⟩  |  𝑟 ∈ supp(𝑏, 𝑟) ∪ moved(𝐷) }
```

`𝑏(𝑟)` is `⊥` where `𝑟 ∉ 𝐷` and `𝑏⁺(𝑟)` is `⊥` where `𝑟 ∉ 𝐷⁺`. `supp(𝑏, 𝑟)` is the set of
positions at which `𝑏` may change ([Support](#support)). `moved(𝐷)` is the set of positions that
enter or leave the domain, the support of the domain's refinement predicate. Each listed position
evaluates `𝑏` twice, once in `𝜌` and once in `𝜌 ⊕ d𝜌`, by the generic rules restricted to one
position. Positions outside the support keep their entry, and the rule leaves them out.

A position's old value `𝑏(𝑟)` is read from the state, or recomputed from the sources at that
position ([State](#state)).

### Support

`supp(𝑏, 𝑟)` over-approximates `{𝑟 | ⟦𝑏⟧(𝜌)(𝑟) ≠ ⟦𝑏⟧(𝜌 ⊕ d𝜌)(𝑟)}`. It is computed from the free
variables of `𝑏` that have a non-nil change, by the way `𝑏` reads each:

| `𝑏` reads `𝑦` as | Positions reached | Needs |
|---|---|---|
| a read at its own position, `𝑟 ▷ 𝑦` | `dom d𝑦` | nothing |
| a read at a key computed from the position, `(𝑦, 𝑘(𝑟)) ▷ lookup?` or `𝑘(𝑟) ▷ 𝑦` | `{𝑟 \| 𝑘(𝑟) ∈ dom d𝑦}`, from an inverse index `𝐼[𝑥𝑠, 𝑘]` | an index from `𝑘`'s value to positions |
| an equality with the position in a refinement, `𝑘(𝑦, 𝑟′) == 𝑟` | `{𝑘(𝑦, 𝑟′), 𝑘(𝑦⁺, 𝑟′) \| 𝑟′ ∈ dom d𝑦}`, by evaluation | nothing |
| an equality `𝑘₁(𝑟₁) == 𝑘₂(𝑟₂)` between two generators of one product domain | `{(𝑟₁, 𝑟₂) \| 𝑟₁ ∈ dom d𝑦, 𝑘₂(𝑟₂) ∈ {𝑘₁(𝑦(𝑟₁)), 𝑘₁(𝑦⁺(𝑟₁))}}` | an index on the other generator by `𝑘₂` |
| any other read | every position of `𝐷` | a scan |

The support of a compound body is the union over its reads. A key `𝑘(𝑟)` that itself reads a
changed variable adds its own support.

The second row is the join rule and the closure rule at once. A per-element lambda that reads
`products[𝑥.sku]` reaches, for a change to `products` at `𝑠`, the elements whose `sku` is `𝑠`.
The inverse index `𝐼[sku]` is state ([Indexes](#indexes)). The third row is how `groupby` finds the
groups a change touches without an index: the group's refinement `key(𝑐(𝑖)) == 𝑘` names the
position `𝑘` of the outer collection, so the touched groups are the key's values before and after
the change. The fourth row is an equi-join: two generators whose filter equates a key of each.
The last row is correct and costs a scan of `𝐷`, which the cost judgement rejects
([Cost](#cost)).

A free variable read as a whole scalar, such as a threshold cell in `[𝑜 for 𝑜 in 𝑥𝑠 if 𝑜.qty > t]`,
reaches every position by the last row. That is a property of the definition: every element's
membership depends on `t`. A range index on `qty` would reach `{𝑜 | 𝑜.qty between t and t⁺}`. Range
supports are an extension of the table, not part of it.

### Primitive classes

A primitive `𝑝 : 𝐴 ⇒ 𝐵` states its class. Its derivative `𝑝′ : (𝑎 : 𝐴) ⇒ Δ𝑎 ⇒ Δ𝐵` follows:

| Class | Definition | `𝑝′(𝑎, d𝑎)` | Reads the base |
|---|---|---|---|
| linear | `𝑝(𝑎 ⊕ d𝑎) = 𝑝(𝑎) ⊕ 𝑝̂(d𝑎)` for a `𝑝̂` of the change alone | `𝑝̂(d𝑎)` | no |
| bilinear in `(𝑎, 𝑏)` | linear in each argument with the other fixed, into a group | `𝑝(d𝑎, 𝑏) + 𝑝(𝑎, d𝑏) + 𝑝(d𝑎, d𝑏)` | yes, the other argument |
| aggregate | `post ∘ fold` for a homomorphism `fold` into a commutative monoid | [Aggregates](#aggregates) | the accumulator |
| neither | a stated derivative | as stated | as stated |
| fallback | any | `𝑝(𝑎 ⊕ d𝑎) ⊖ 𝑝(𝑎)` | yes, all of it |

Adding a primitive is stating its class, and for a non-linear class its derivative and its cost.
The fallback is always correct, so a primitive with no stated class is still maintained, by
replacement. Whether that is efficient is the cost judgement's question, not the rule table's.

A pointwise collection operation is linear because an entry change carries its old value:
`map(𝑓)` takes `⟨𝑜 ↦ 𝑛⟩` at `𝑘` to `⟨𝑓(𝑜) ↦ 𝑓(𝑛)⟩` at `𝑘` without reading the collection. Under
DBSP's ℤ-sets, pointwise operations are linear for the same reason in a different form.

### Rules for each node

The table covers every `TypedExprNode` variant (`src/ccl/expr.rs`). A variant that a pass before
the transformation removes is listed with that pass.

| Node | Rule | Class |
|---|---|---|
| `Lit`, `LoadFrom` | `0` | constant |
| `Var` | `d𝑥` | generic |
| `Lambda` (compute) | generic | generic |
| `Lambda` (data, a collection) | [Data functions](#data-functions) | linear in each position read |
| `Apply` | generic; a builtin head takes the builtin's row below | generic |
| `Let` | generic | generic |
| `Compose` | generic (chain rule) | generic |
| `Cast` (a refinement onto a domain: a filter, a group) | the domain's `moved` positions: membership `𝑝(𝑟)` before and after, by the support of `𝑝` | linear when `𝑝` reads only its own position |
| `Aggregate` | [Aggregates](#aggregates) | aggregate |
| `BinOp` `+`, `-` on `Int` | `d𝑎 ± d𝑏` | linear |
| `BinOp` `*` on `Int` | `d𝑎·𝑏 + 𝑎·d𝑏 + d𝑎·d𝑏` | bilinear |
| `BinOp` comparison, `and`, `or`, `//`, `%`, string concatenation | fallback on scalars | neither |
| `UnaryOp` `-` | `-d𝑎` | linear |
| `UnaryOp` `not` | fallback | neither |
| `Tuple`, `Record` | the record of component changes | linear |
| `Proj` `.𝑙` | `d𝑒.𝑙` on a component change; on `set(𝑣′)`, `set(𝑣′.𝑙)` | linear |
| `List` (literal) | an entry change at each index whose element changed | linear |
| `VariantCtor`, `NominalCtor` | `same(d𝑒)` | linear |
| `Case` | below | neither |
| `Copair` | the operands' changes, each under its tag | linear |
| `DisjointJoin` | the union of the operands' changes | linear |
| `Member` | occurs only in refinement predicates, which are erased | — |
| `Comprehension` | removed by `ccl/comprehension.rs` before inference | — |
| `Arguments` | removed by inference | — |
| `Method`, `TraitFn`, `DefGroup` | resolved by inference | — |
| `Run`, `LetType`, `Abstract` | removed by linking and `uniquify` | — |
| `Raise`, `Try` | removed by exception elimination, which leaves `Case` and variants | — |
| `Borrow` | consumed by inlining | — |
| `Error` | absent from a compile that reaches the transformation | — |
| `MutDecl`, `MutWrite`, `For`, `ExprStmt` | a view admits no writes; a local loop in a view body | [Open](#open-questions) |
| `Begin`, `Feed`, `Define`, `Defer` | a view is not a transaction block and has no feed | refused |
| `Source`, `Reading` | a view reads cells, not external sources or readings | refused |
| `LetRec`, `Transact`, `Realized` | born after the transformation (`mut_elim`, `plan_loops`, planning) | — |

`Case` with guards `𝑔ᵢ` and arms `𝑒ᵢ` selects arm `𝑖` before the change and arm `𝑗` after it:

```text
𝒟⟦Case[𝑔ᵢ → 𝑒ᵢ]⟧ = let 𝑖 = sel(𝜌) in let 𝑗 = sel(𝜌 ⊕ d𝜌) in
                   if 𝑖 == 𝑗 then 𝒟⟦𝑒ᵢ⟧ else ⟦𝑒ⱼ⟧(𝜌 ⊕ d𝜌) ⊖ ⟦𝑒ᵢ⟧(𝜌)
```

A `match` on a variant selects by tag the same way. Inside a data lambda, a `Case` contributes the
union of its guards' supports and its arms' supports.

### Builtins

The builtins that reach the transformation (`src/ccl/ops.rs`):

| Builtin | Class | Derivative |
|---|---|---|
| `Box`, `Unbox` | linear | identity |
| `EmptyMap` | constant | `0` |
| `Uncurry(𝑛)` | linear | flattens nested entry changes: an inner change at outer `𝑖` becomes entries at `(𝑖, 𝑗)`; an inner `⟨𝑜 ↦ 𝑛⟩` of whole collections becomes `𝑜 ⊖′ 𝑛` re-keyed, where `⊖′` diffs `𝑜` against `𝑛` entrywise |
| `LookupChecked` `(𝑐, 𝑘) ▷ lookup?` | linear in `𝑐`; fallback in `𝑘` | with `d𝑘` nil, `d𝑐(𝑘)` as an `Option` change; else `lookup?(𝑐⁺, 𝑘⁺) ⊖ lookup?(𝑐, 𝑘)` |
| `CollectionContains` (image membership) | aggregate (`Drain` per key) | a count per key ([Aggregates](#aggregates)) |
| `Sum`, `Max`, `Min`, `Drain`, `Sole` | aggregate | [Aggregates](#aggregates) |
| `Copair` | linear | as the node |
| `Primitive(𝑝)` | as `𝑝` declares; fallback by default | |
| `Arithmetic`, `Compare`, `BoolLogic`, `Concat`, `Neg`, `NotFn`, `BinOp` | as the `BinOp` and `UnaryOp` rows | |
| `Insert` | linear in the collection; `⟨𝑐(𝑘) ↦ 𝑣⟩` at `𝑘` | appears in writes, not in view bodies |
| `CellRef`, `CellAddress`, `CellDeref` | a read through a reference | [Open](#open-questions) |
| `Curry`, `CurryOver`, `StrengthOver`, `Const`, `Zip`, `Apply`, `Map`, `MapDomain`, `Converse`, `Restrict`, `Iterate`, `FilterValues`, `PermuteDomain`, `FlattenDomain`, `VariantProject`, `VariantWrap`, `VariantIs`, `FinalOrDefault`, `FinalRead`, `GetPrevSeq`, `GetPrevTxn`, `BeginTxn`, `AwaitFinal`, `PlaceWrites`, `Reading`, `Id` | minted by `lambda_elim`, planning or the transaction phases, after the transformation; `AwaitFinal` is not a view read | — |
| `CtorIs`, `CtorPayload` | never executed; occur in predicates | — |

The point-free combinators have rules in the same classes: `Map`, `Restrict`, `FilterValues`,
`VariantProject` and `VariantWrap` are linear, and `Converse` is an aggregate. They are not needed
while the transformation runs before `lambda_elim`.

### Collection operations as lowered

CHL's collection operations lower to the nodes above. Their derivatives are therefore not
separate rules. This section derives each from the table.

**Map and filter.** `[𝑒 for 𝑥 in 𝑥𝑠 if 𝑝]` is a `Cast` of the data lambda
`λ 𝑟 → 𝑟 ▷ (𝑥𝑠 ▷ unbox) ▷ (λ 𝑥 → 𝑒)` onto `{𝐷 | 𝑝}`. The body reads `𝑥𝑠` at its own position, so
`supp = dom d𝑥𝑠`. The domain's predicate reads `𝑥𝑠` at its own position too, so
`moved ⊆ dom d𝑥𝑠`. At a changed position `𝑘` with `⟨𝑜 ↦ 𝑛⟩`:

```text
⟨ (𝑒(𝑜) if 𝑝(𝑜) else ⊥) ↦ (𝑒(𝑛) if 𝑝(𝑛) else ⊥) ⟩
```

**A dependent generator (flat-map).** `[𝑒 for 𝑜 in 𝑥𝑠 for 𝑖𝑡 in 𝑜.items]` is
`(λ 𝑟 → 𝑟 ▷ (𝑥𝑠 ▷ unbox) ▷ (λ 𝑜 → λ 𝑟′ → 𝑟′ ▷ (𝑜.items ▷ unbox) ▷ (λ 𝑖𝑡 → 𝑒))) ▷ uncurry`. The
outer lambda's change at `𝑘` is `⟨𝑔(𝑜) ↦ 𝑔(𝑛)⟩`, whole inner collections. `Uncurry` diffs them into
entries at `(𝑘, 𝑗)` for `𝑗 ∈ dom 𝑔(𝑜) ∪ dom 𝑔(𝑛)`. The work is the size of the two inner
collections, which is bounded by the size of the written value.

A lookup in `𝑒` can use an index on the pairs. Factor the generator into a collection of
`(𝑜, 𝑖𝑡)` at the original positions `(𝑘, 𝑗)`, followed by the map `(𝑜, 𝑖𝑡) ↦ 𝑒`. The first
collection is independent of each cell the map looks up. When held in a map, it receives
one edit per inner position for each side of the outer write. A change to a looked-up cell
then reaches the second map through the ordinary index on these pairs. The inner source
must be a collection in the outer value, so enumerating it reads no other cell.

**Join.** `[𝑒 for 𝑎 in 𝐴 for 𝑏 in 𝐵 if 𝑎.𝑥 == 𝑏.𝑦]` is a data lambda over the product domain refined
by `𝑎.𝑥 == 𝑏.𝑦`. The product is bilinear in `(𝐴, 𝐵)`. With `𝐵` fixed, a change to `𝐴` at `𝑖` reaches
the positions `(𝑖, 𝑗)` with `𝐵(𝑗).𝑦 ∈ {𝑜.𝑥, 𝑛.𝑥}` by the fourth support row, through the index
`𝐼[𝐵, .𝑦]`. Where `𝐵` is a map keyed by `𝑦` and the generator is a lookup `𝐵[𝑎.𝑥]`, the second row
applies and the index is `𝐵`'s own key.

**Lookup in a helper.** `[𝑜.qty * products[𝑜.sku]!.price for 𝑜 in values(orders)]` after inlining
is a data lambda over `orders` whose body reads `products` at the key `𝑜.sku`. By the second
support row, a change to `products` at `𝑠` reaches `𝐼[orders, .sku](𝑠)`. This is the same rule as
the join, because the closure is the join.

**`groupby`.** `groupby(𝑐, key)` lowers to an outer data lambda over the present-key domain whose
body is `cast(λ 𝑖 → 𝑖 ▷ (𝑐 ▷ unbox), {𝑖 | key(𝑐(𝑖)) == 𝑘})`
([collections.md, "groupby's exact type"](collections.md#groupbys-exact-type)). A change to `𝑐` at
`𝑖` with `⟨𝑜 ↦ 𝑛⟩`:

- reaches the groups `key(𝑜)` and `key(𝑛)` by the third support row;
- in group `key(𝑜)` it is `⟨𝑜 ↦ ⊥⟩` at `𝑖` where the keys differ, and `⟨𝑜 ↦ 𝑛⟩` where they agree;
- in group `key(𝑛)` it is `⟨⊥ ↦ 𝑛⟩` at `𝑖` where the keys differ;
- moves a group key into or out of the present-key domain when the group's count crosses zero. The
  domain is `{𝑘 | 𝑘 ▷ ((𝑐 ≫ key) ▷ collection_contains)}`, and image membership is an aggregate
  with a count ([Aggregates](#aggregates)).

**`map(…)` and `set(…)`.** Both re-key through `groupby` and collapse each group with `Sole` or
`Drain` ([collections.md, "Constructor lowering: runtime `groupby` now, constant-folding later"](collections.md#constructor-lowering-runtime-groupby-now-constant-folding-later)).
Their derivatives are `groupby`'s followed by the aggregate's. One simplification applies before
derivation: where the re-keying function returns the position of the collection it re-keys, as
in `map([𝑠: 𝑒 for 𝑠, 𝑔 in groupby(…)])`, every group has one member and the re-keying is the
identity on positions. The `Sole` and its state are then dropped. The simplification is exact,
and where it does not apply the general rule holds `Sole`'s state.

**`keys(𝑐)` and `values(𝑐)`.** `values` is `𝑐` itself. `keys(𝑐)` is the data lambda
`λ 𝑟 → 𝑟` over `dom 𝑐`, whose change is the insert and remove entries of `d𝑐` with `⟨𝑟 ↦ 𝑟⟩` for a
replacement dropped.

### Aggregates

Every aggregate factors as `post ∘ fold_𝑀 ∘ bag`. `bag` forgets positions. `fold_𝑀` is the unique
monoid homomorphism from bags to a commutative monoid `𝑀` that sends `[𝑣]` to `ℎ(𝑣)`. `post` reads
the result off the accumulator.

The derivative is taken in `𝐺(𝑀)`, the **group completion** of `𝑀`. In `𝐺(𝑀)` every element has
an inverse, so `fold` extends to a homomorphism `Bag(𝑉) → 𝐺(𝑀)`, and it is linear:

```text
𝒟⟦fold(𝑐)⟧ = Σ_{𝑘 : ⟨𝑜 ↦ 𝑛⟩ ∈ d𝑐} ℎ(𝑛) − ℎ(𝑜)          (ℎ(⊥) = 0)
𝒟⟦post(𝑠)⟧ = post(𝑠 + d𝑠) ⊖ post(𝑠)
```

`post` is not linear in general, so its derivative reads the accumulator `𝑠`. The accumulator is
state ([State](#state)). For a monoid that is already a group, `𝐺(𝑀) = 𝑀`.

| Aggregate (`src/ccl/aggregate.rs`) | `𝑀` | `𝐺(𝑀)`, the state | `post` | `post`'s cost |
|---|---|---|---|---|
| `Sum` | `(Int, +)` | `Int` | identity, linear | `1` |
| `Max` / `Min` | `(𝑉, max)` / `(𝑉, min)`, idempotent | `Bag(𝑉)`, ordered | the greatest or least element of positive weight | `log` |
| `Drain` | `({unit}, unit ⊕ unit = unit)`, idempotent | `Int`, a count | `unit` where the count is positive, else absent | `1` |
| `Sole` | `Option(𝑉)`, merge of two `some` faults | `Bag(𝑉)` | the element where the bag holds one; a fault where it holds more | `1` |
| `count` / `len` (planned) | `(Int, +)`, `ℎ = 1` | `Int` | identity | `1` |

The group completion yields three rules:

- **Sum is additive.** Its monoid is a group, so no state is needed beyond the output.
- **Max and min under removal.** `(𝑉, max)` has no inverses, so a removal of the maximum cannot be
  undone in `𝑀`. In `Bag(𝑉)` it is a decrement, and the new maximum is the greatest element of
  positive weight. The state is the bag of the group's values, held in an ordered structure.
- **Distinct.** `set(…)` is `Drain` per key, and `Drain`'s monoid is idempotent. Its completion is
  a count, which is DBSP's incremental `distinct`: an element is present while its count is
  positive.

A per-group aggregate `[𝑘: Agg(𝑔) for 𝑘, 𝑔 in groupby(𝑐, key)]` is the chain rule over `groupby`
and `Agg`. A change touches at most two groups, and each touched group's accumulator changes by
`ℎ(𝑛) − ℎ(𝑜)`, restricted to the group.

`Sole` faults exactly where the from-scratch evaluation faults, which is when a group's bag reaches
two elements ([Faults](#faults)).

### Distinct counts

The size of a set is the sum of `1` over its present keys. For an image value 𝑣 with multiplicity
𝑚, an entry change contributes `[𝑚 + d𝑚 > 0] − [𝑚 > 0]` to that sum. The brackets denote indicators.
A removal of one of two equal values contributes zero. Removing the last contributes −1.

The same rule applies inside a group. The counted key is then the pair of group key and image
value. The outer group's count determines whether the group exists. The inner count determines
whether the value contributes to the group's sum. Both are [counts](#counts).

## State

A derivative reads base values: `𝑎` in the `Apply` rule, `𝑏(𝑟)` at a support position, an
accumulator in an aggregate rule, an index in a support rule. DBSP calls each such read an
integral. Each is either recomputed from the sources or kept in a hidden cell. The **state rule**
decides which, from the derivative term alone.

### The state rule

For each base-value read in `𝒟⟦𝑡⟧` of a subterm `𝑠` of `𝑡`:

1. **`𝑠` is a source cell.** The cell is stored. The read is the cell at its pre-write value.
2. **`𝑠` is point-recomputable.** `𝑠` is a data lambda whose body reads one stored collection at
   its own position, and reads other stored collections only by point lookups. `𝑠(𝑘)` is then
   recomputed from the sources at `𝑘` in the cost of the body. Map, filter, a dependent generator
   and a closure with lookups are point-recomputable over a cell.
3. **Otherwise `𝑠` is materialized.** `𝑠` gets a hidden cell `ŝ`, seeded with `⟦𝑠⟧` over the
   sources' initial values and maintained by `𝒟⟦𝑠⟧`. A `groupby` result, an aggregate's output and
   a collection read at a point that rule 2 does not cover are materialized.

Three kinds of state attach to a subterm rather than replacing it:

- **Accumulators.** An aggregate whose `post` reads its accumulator keeps the accumulator in
  `𝐺(𝑀)`, per group.
- **Indexes.** A support row that needs an index keeps it ([Indexes](#indexes)).
- **Counts.** Image membership (`CollectionContains`, the present-key domain of a `groupby`) keeps
  a count per key.

Each attached state is itself a view of the sources. An accumulator is `fold` per group, a linear
aggregate. An index is a `groupby` of positions. A count is `Sum` of `1` per key. The state rule
emits each as a definition, and the derivative rules maintain it, so no state has maintenance code
of its own. The rule is applied to those definitions in turn. It terminates because each emitted
definition is a subterm of `𝑡` or an accumulator, index or count attached to one, and there are
finitely many of each.

The set of hidden cells of a view is therefore a function of the view's term: one cell per
materialized subterm, one accumulator per aggregate whose `post` reads it, one index per support
row that needs one, and one count per image membership. Its size is at most linear in `|𝑡|`.

A view's root is a subterm like any other. A root that rule 2 covers is not stored, and a call of
the view computes it from the hidden cells. `materialize::derive` calls this term the residual.

A record or tuple with a closed result type has one residual per component. Each component is a
root under the bindings it reads. For example, the residual of
`let 𝑥 = 𝑠 in (𝑓(𝑥), 𝑔(𝑥))` pairs the residuals of `let 𝑥 = 𝑠 in 𝑓(𝑥)` and
`let 𝑥 = 𝑠 in 𝑔(𝑥)`. Each stored collection keeps its own group state. The components share an
index when the indexed source and key agree.

A collection of groups read at a point by a second grouping requires its old entry under
rule 3. For `let 𝑥 = 𝑔 in 𝑓(𝑥)`, keep `box(𝑔)` in a hidden map `ℎ` and derive `𝑓` over a read
`𝑦 ^= ℎ` with `𝑥 = 𝑦 ▷ unbox`. The keys present in `𝑔` are exactly `σ₁(𝑦)`. This equality also
transports a refinement of the keys, so the consumer's groups keep their own predicates.
An entry write to `ℎ` invokes the consumer's maintenance, including the removal of the old
entry before its replacement. Dependencies follow the order of the bindings. A read of the
consumer depends on every source of `𝑔`.

For a tuple of aggregates over the same group, the members form one collection of tuples.
At position `𝑖` its value is `(𝑓₀(𝑖), …, 𝑓ₙ(𝑖))`, where `𝑓ⱼ` computes the input to aggregate
`𝐴ⱼ`. Reading the group after an edit gives component `𝑗` by folding `𝐴ⱼ` over projection `.𝑗`.
One entry change updates all components, and the cost of reading the result is proportional
to the size of the touched group.

### Indexes

An inverse index `𝐼[𝑐, 𝑘]` maps a value `𝑢` to the positions `{𝑟 ∈ dom 𝑐 | 𝑘(𝑐(𝑟)) = 𝑢}`. It is
the `groupby` of `𝑐`'s positions by `𝑘` of each position's value, maintained by `groupby`'s
derivative. It holds positions, not values: a position's value is read back through
rule 2.

An index over a source may include positions a filter excludes. Its key must be total on
every source entry, including those positions. The proof replaces a read at the entry's own
position with its value and checks the remaining key expression for faults. Without that proof
the index cannot supply support. The same condition applies to a probe moved before a filter.

An index costs one hidden cell and one entry per position of `𝑐`. A secondary index is the price
of a join or a closure lookup on a non-key, and the cost judgement reports it
([Cost](#cost)). **[Open]** Whether the state rule adds an index on its own, or whether the program
must declare it (`@Index`, [mutability.md, "Indexes"](mutability.md#indexes)), is a language
decision.

### Counts

An image 𝑖 has one count per key 𝑣, `Σ_{𝑟 ∈ dom 𝑖} [𝑖(𝑟) = 𝑣]`. Grouping the image by value and
summing `1` in each group defines the count as a view. A missing key has count zero. A change
to the image moves a key into or out of the domain exactly when its count crosses zero.
`Derive::moved` reads the count before the change and applies the signed contribution under the
entry's guard. `Shared::count` shares the definition across uses of the same image.

### Cache-transfer style

Giarrusso, Régis-Gianas and Schuster ("Incremental λ-Calculus in Cache-Transfer Style", ESOP 2019)
make every base function return a cache of its intermediate results, and every derivative take
that cache and return the updated one. Hidden cells are those caches. The state rule adopts the
structure and changes two things:

- **The cache is selective.** Static caching keeps every intermediate result. Rule 2 keeps none of
  a pointwise chain over a cell, which would otherwise duplicate the source once per stage.
- **The cache is updated incrementally.** In cache-transfer style the derivative returns the new
  cache. A hidden cell is a collection, and its update is its own derivative, an entry change.

A view takes no arguments, so there is one cache per view rather than one per call
([mutability.md, "Materialized views with parameters"](mutability.md#materialized-views-with-parameters)).

## Correctness

### The theorem

**Validity of environments.** `𝜌 ⊢ d𝜌` holds when `𝜌(𝑥) ⊢ d𝜌(𝑥)` for each `𝑥`. For a compute
function, `𝑓 ⊢ d𝑓` holds when, for every `𝑎 ⊢ d𝑎`, `𝑓(𝑎) ⊢ d𝑓(𝑎, d𝑎)` and
`𝑓(𝑎) ⊕ d𝑓(𝑎, d𝑎) = (𝑓 ⊕ d𝑓)(𝑎 ⊕ d𝑎)`, where `(𝑓 ⊕ d𝑓)(𝑥) = 𝑓(𝑥) ⊕ d𝑓(𝑥, 0_𝑥)`. This is the
logical relation of Cai et al.

**Theorem (derivative correctness).** For `Γ ⊢ 𝑡 : 𝑇`, every `𝜌 ⊨ Γ` and every `𝜌 ⊢ d𝜌`:

```text
⟦𝑡⟧(𝜌) ⊢ ⟦𝒟⟦𝑡⟧⟧(𝜌, d𝜌)    and    ⟦𝑡⟧(𝜌) ⊕ ⟦𝒟⟦𝑡⟧⟧(𝜌, d𝜌) = ⟦𝑡⟧(𝜌 ⊕ d𝜌)
```

**Theorem (state invariant).** For every hidden cell `ŝ` of a view and every version `𝜏` of its
realm, including every position inside a transaction, `ŝ(𝜏) = ⟦𝑠⟧(sources(𝜏))`.

### Proof sketch

The first theorem is by induction on `𝑡`.

- **Generic rules.** `Var`, `Lit`, `Lambda`, `Apply` and `Let` are the cases of Cai et al.'s proof,
  through the logical relation on function changes. `Compose` is `Apply` twice.
- **Data lambda.** The rule lists exactly the positions in `supp ∪ moved` and evaluates the body at
  each in `𝜌` and in `𝜌 ⊕ d𝜌`. By induction each evaluation is correct. The **support lemma** says
  that a position outside `supp ∪ moved` keeps its entry. It is proved row by row:
  - own-position read: a position outside `dom d𝑦` reads an unchanged entry;
  - lookup: `𝑘(𝑟) ∉ dom d𝑦` reads an unchanged entry, and index soundness,
    `𝐼[𝑐, 𝑘](𝑢) = 𝑘⁻¹(𝑢)`, which is the state invariant for the index, finds every `𝑟` with
    `𝑘(𝑟) ∈ dom d𝑦`;
  - equality with the position: the predicate `key(𝑐(𝑖)) == 𝑘` can change only at `𝑘 = key(𝑜)` or
    `𝑘 = key(𝑛)`;
  - equi-join: as the lookup row, on the product;
  - scan: every position is listed.
- **Cast.** The domain's membership at a position changes only in `moved`, by the support lemma
  applied to the predicate.
- **Primitives.** Each primitive discharges its class's obligation below.
- **Case.** Where the selected arm is unchanged, by induction on that arm. Where it changes, the
  rule is the fallback, correct by law 1.

The second theorem is by induction on the writes of the realm in commit order and, inside a
transaction, in program order. Each hidden cell is seeded with `⟦𝑠⟧` of the initial values. Before
a write, every hidden cell holds its definition by the induction hypothesis. The maintenance
evaluates `𝒟⟦𝑠⟧` with those cells as the base values, so by the first theorem it writes
`⟦𝑠⟧(sources ⊕ d)`. The splice places the maintenance in the writing transaction, so no version
separates the write from it ([Transactions](#transactions)).

### Obligations for a primitive

| Class | The implementer proves or tests |
|---|---|
| linear | `𝑝(𝑎 ⊕ 𝑑) = 𝑝(𝑎) ⊕ 𝑝̂(𝑑)`, `𝑝̂(0) = 0`, and `𝑝̂(𝑑₁ ; 𝑑₂) = 𝑝̂(𝑑₁) ; 𝑝̂(𝑑₂)` |
| bilinear | linear in each argument with the other fixed; the result is a group |
| aggregate | `ℎ` into a commutative monoid; `fold` extended to `𝐺(𝑀)`; `post` defined on every accumulator reachable from a bag, and faulting exactly where the aggregate does |
| neither | `𝑝′` satisfies the theorem for `𝑝` alone |
| support row | the positions it reaches include every position whose entry changes; an index it needs is a `groupby` maintained by the rules |
| any | a cost rule ([Cost](#cost)) |

The composition law for a linear `𝑝̂` is what batched maintenance needs
([Several sources](#several-sources)). The test for every class is the same differential property:
random base values and random valid changes, comparing `𝑝(𝑎) ⊕ 𝑝′(𝑎, d𝑎)` with `𝑝(𝑎 ⊕ d𝑎)`. A
whole view is tested the same way, against recomputation, after every write of random
transactions.

### Faults

A partial operation in a derivative is evaluated only at values that the definition evaluates it
at, before or after the change. `Sole` faults when a group's bag reaches two elements, which is
when the definition's `map(…)` meets a duplicate key. An unwrap `𝑐[𝑘]!` in a support position
faults when the definition's does. The maintenance faults in the writing transaction, where the
from-scratch evaluation of the view would fault at the next read
([Open questions](#open-questions)).

### Refinements and dependent types

- **A refinement whose predicate reads a value that changes.** `groupby`'s group domain
  `{𝑖 | key(𝑐(𝑖)) == 𝑘}` reads `𝑐`. Its type before the change differs from its type after it. The
  calculus works on erased values, where both are `𝐼 ⤇ 𝐴`, and the `Cast` rule computes the
  membership change. The types after the change are the definition's types at the new version,
  which inference already established for every version. A hidden cell is typed at the erased type
  of its subterm.
- **A dependent codomain whose key changes.** A change at key `𝑘` of `(𝑘 : 𝐾) ⤇ 𝑉(𝑘)` is in
  `Δ𝑉(𝑘)`, a dependent change type. An entry whose key itself changes is a remove at the old key
  and an insert at the new one, so no change crosses two types.
- **A sum's witness changes.** An insert moves a `Map` to a new domain, a new witness. The witness
  is erased and follows the value
  ([The structure for each type former](#the-structure-for-each-type-former)).
- **[Open]** A view whose result type carries a refinement that reads cells
  ([chl-spec.md, "8.10 Types that read cells"](../../../docs/chl-spec.md#810-types-that-read-cells)).
  The hidden cells hold the erased value. The refinement checker reads the view's definition, not
  its hidden cells, so a fact about the view rests on the state invariant. Whether the checker may
  assume that invariant, or a hidden cell must carry the refinement and each maintenance write
  discharge it, is a language decision.

## Cost

A derivative is efficient when its work is bounded by the size of the change times index probes,
with no scan of a stored collection. The **cost judgement** `⊢ 𝒟⟦𝑡⟧ ⇓ 𝜅` computes a bound `𝜅` over
the derivative term, compositionally. The compiler accepts a `@Materialize` definition whose
derivative's cost, for each source and each write shape, is finite. It rejects one whose cost is
`∞` and names the subterm that introduced the `∞`, through that subterm's
`NodeId` ([provenance.md](provenance.md)).

### Cost expressions

A cost is a polynomial over these atoms, or `∞`:

| Atom | Meaning |
|---|---|
| `1` | a constant amount of work: a scalar operation, a hash probe, a point read of a cell |
| `\|d𝑐\|` | the number of entries of a change |
| `fan(𝐼)` | the largest group of an index `𝐼`: a data-dependent fan-out |
| `log` | a probe of an ordered structure |
| `∞` | a scan of a stored collection |

`fan(𝐼)` is not a constant. It is how many orders one customer holds, or how many order lines name
one SKU. The judgement keeps it as a named factor and reports it, rather than bounding it.

### Rules

| Derivative term | `𝜅` |
|---|---|
| a scalar operation, a point read `𝑐(𝑘)`, `lookup?` | `1` |
| a `let` sequence | the sum of its parts |
| iterate a change `d𝑐` with body `𝑏` | `\|d𝑐\| × 𝜅(𝑏)` |
| iterate an index group `𝐼[𝑐, 𝑘](𝑢)` with body `𝑏` | `fan(𝐼) × 𝜅(𝑏)` |
| a support row that scans, or iteration of a stored collection | `∞` |
| recompute a point-recomputable `𝑠(𝑘)` | `𝜅` of `𝑠`'s body at one position |
| recompute a materialized subterm from the sources | `∞` |
| a fallback `𝑝(𝑎 ⊕ d𝑎) ⊖ 𝑝(𝑎)` on a scalar | `1` |
| a fallback on a collection | `∞` |
| accumulate into `𝐺(𝑀)` | `1` |
| `post` | the aggregate table's cost column |
| the change of a whole write `𝑐 := 𝑚` | `\|𝑐\| + \|𝑚\|` (the diff), reported |

A write `𝑐[𝑘] := 𝑣` or `𝑐.remove(𝑘)` has `|d𝑐| = 1`. The whole-write row costs a scan of the old
value. The write itself already costs `|𝑚|`, so the judgement reports it and does not reject it.

### The test cases

- **Max under removal.** `[𝑠: max([𝑜.price for 𝑜 in 𝑔]) for 𝑠, 𝑔 in groupby(values(orders), …)]`.
  With `𝐺(𝑀) = Bag(Int)`, ordered, per group, a removal costs `1 × (1 + log)`. Accepted. The
  derivative that holds only `𝑀`'s accumulator would recompute the group on removal of its maximum,
  which iterates the group: `∞`. The state rule never produces it, because `post` is defined on
  `𝐺(𝑀)`.
- **A non-injective map into a set.** `set([𝑓(𝑥) for 𝑥 in values(𝑥𝑠)])` with `𝑓` not injective.
  `Drain`'s completion is a count per element, so a removal decrements a count: `1`. Accepted.
  Without the count, the removal of `𝑓(𝑥)` would need to know whether another `𝑥′` maps to it,
  which iterates `𝑥𝑠`: `∞`. Where a refinement proves `𝑓` injective, every count is at most one
  and the count can be dropped. The judgement does not need that proof.
- **A join without an index on the probed side.**
  `[(𝑎, 𝑏) for 𝑎 in values(𝐴) for 𝑏 in values(𝐵) if 𝑎.𝑥 == 𝑏.𝑦]` has an equi-join row, and the
  state rule adds `𝐼[𝐵, .𝑦]`: `|d𝐴| × fan(𝐼[𝐵, .𝑦])`. Accepted, with the index and the fan-out
  reported. With the filter `𝑎.𝑥 < 𝑏.𝑦` no row but the last applies, and the cost is `∞`. The
  rejection names the filter `𝑎.𝑥 < 𝑏.𝑦` and the generator `𝑏 in values(𝐵)`.
- **A scalar read from a changed cell.** `[𝑜 for 𝑜 in values(orders) if 𝑜.qty > threshold]`,
  with `threshold` a cell. A change to `threshold` reaches every position: `∞`. The rejection names
  the read of `threshold`.

**[Open]** The acceptance policy for `fan(𝐼)`. The rules above accept any polynomial without `∞`. A
stricter policy accepts only `|d𝑐| × log`, refusing data-dependent fan-out. It would refuse every
change to the one side of a one-to-many join, including the product and customer changes of
[A composite view](#a-composite-view).

## Transactions

The splice (`materialize::splice`) places each view's maintenance immediately before each write
of a source cell, inside the writing transaction
([mutability.md, "Reading a cell after a write in the block"](mutability.md#reading-a-cell-after-a-write-in-the-block)
states the read rule it relies on). A part maintained by [re-entry](#re-entry) also has maintenance
immediately after the write. This section states why the placement is correct.

### Several writes to one cell

A write's derivative is evaluated in the state the write finds. `mut_read` gives a read placed
before a write the value before that write, and earlier writes in the block are visible to it. Two
writes `𝑐[𝑘₁] := 𝑣₁; 𝑐[𝑘₂] := 𝑣₂` are maintained as

```text
d₁ = 𝒟⟦𝑡⟧(𝑐, ⟨𝑐(𝑘₁) ↦ 𝑣₁⟩)        evaluated at 𝑐
d₂ = 𝒟⟦𝑡⟧(𝑐 ⊕ d₁, ⟨𝑐⁺(𝑘₂) ↦ 𝑣₂⟩)  evaluated at 𝑐 ⊕ d₁
```

By law 3 the view holds `⟦𝑡⟧` after each. A read of the view between the writes sees `d₁` applied,
as a read of the source does. Two writes to one key compose the same way: the second reads the
first's value as its `𝑜`.

### Several sources

A view over `𝑎` and `𝑏` changed in one transaction needs the multivariate chain rule. Applied one
write at a time, it has no explicit cross term:

```text
⟦𝑡⟧(𝑎 ⊕ d𝑎, 𝑏 ⊕ d𝑏) = ⟦𝑡⟧(𝑎, 𝑏) ⊕ 𝒟_𝑎⟦𝑡⟧(𝑎, 𝑏; d𝑎) ⊕ 𝒟_𝑏⟦𝑡⟧(𝑎 ⊕ d𝑎, 𝑏; d𝑏)
```

The second derivative is evaluated at `𝑎 ⊕ d𝑎`, so its bilinear terms read `𝑎⁺`, and the cross
term `d𝑎 ⊗ d𝑏` is inside them. Sequential maintenance gets this for free, because the maintenance
of the `𝑏` write reads `𝑎` after the `𝑎` write. A bilinear rule applied once to both changes at
once must add the cross term `𝑝(d𝑎, d𝑏)` explicitly.

**Batched maintenance** applies a transaction's composed changes later, as a deferred view does. It
composes each source's changes into one with `;`, then applies the per-source derivatives in a
fixed order as above. The derivative for the second source is evaluated at `𝑎⁺` and `𝑏`, the
second source at its old version. `𝑏`'s old value at a key is `𝑜` in `d𝑏`'s entry change, which is
why entry changes carry old values.

### Footprint and conflicts

The maintenance of a write reads and writes the hidden-cell entries its support reaches, and those
are part of the writing transaction's footprint. Two transactions that change one group of a `Sum`
both write that group's entry, and they conflict. Increments commute, so a commit operator could
merge them instead. Whether hidden cells take a commutative merge law
([mutability.md, "Other merge laws"](mutability.md#other-merge-laws)) is not decided here.

## Extensions

**Deferred views.** `@Materialize(realm=𝑅, delay=𝑡)`
([mutability.md, "Deferred materialized views"](mutability.md#deferred-materialized-views)) applies
the derivative to the composed changes of every source transaction committed since the last
maintenance commit, by batched maintenance. Composition `;` is what makes the batch one change,
and its laws are what make batched maintenance agree with maintaining each transaction in turn.
The state rule and the cost judgement are unchanged. The work of a maintenance commit is bounded
by the composed change, which is at most the sum of its parts.

A batch may contain a single committed source transaction. A stream of such batches is
keyed by commit position. A row gives the last edit of each changed key, including removals,
for all the sources together. An aborted transaction contributes no row. A key absent from the
row keeps its previous value. An edit that replaces a whole map is a replacement, so composition
discards earlier edits of that map. Its edit row visits all old keys and all new keys,
charging |old| + |new| only to that replacement. An overlapping key receives just its new
value. For an entry commit, visit only the keys in the commit record. In either case the
row is a map of optional values indexed by the affected keys, one binding per key.

A loop over those positions can read the map it updates at the current position from
the snapshot before the loop. This holds when every write to the map sets or removes
that position, and all reads of the map in an iteration look up that position before
any write to it. Earlier iterations cannot have touched it. The lookup stays under its
original guard, and contributes exactly the entry it reads to validation. Iterating a
collection's values instead gives no such guarantee unless each value is its position.

In the target realm, keep a copy of each source at the installed position. Apply the row to the
copies in a fixed source order in one transaction. The ordinary in-transaction rule maintains
the view over those copies. The transaction advances the installed position together with its
writes. By induction the copies and the view then describe the same committed prefix. At
position zero the copies and the view hold their seeds. A retry sees the preceding prefix and
applies the same row. A later row cannot commit before an earlier row has committed.

The copies supply each old value by key. Taking the difference of successive whole maps would
scan every source entry even for a one-key edit. Delivery can release a row after its target
commit. The delay controls when the row becomes eligible. It does not order the source or
supply a commit position.

**Publishing the change as a feed.** The derivative's output at the view's root is the change of
the view's value for the transaction. For a view `() ⇒ Map(𝐾, 𝑉)` it is an entry change, so a
feed of `{key: 𝐾, old: Option(𝑉), new: Option(𝑉)}` receives one element per changed key per
committing transaction. A consumer reconstructs the view by applying them in commit order. A
deferred view publishes its composed change per maintenance commit.

Write 𝑅 for the realm of the installed map, 𝑚⁻ and 𝑚⁺ for its contents immediately
before and after an accepted decision at 𝑡, and 𝐸 for the keys of the decision's
composed entry change. Its batch is

```text
𝑡 ↦ { 𝑘 ↦ {key = 𝑘, old = 𝑚⁻[𝑘], new = 𝑚⁺[𝑘]} | 𝑘 ∈ 𝐸, 𝑚⁻[𝑘] ≠ 𝑚⁺[𝑘] }
```

Both lookups are checked. At a replacement, 𝐸 is the union of the two maps' domains.
Every key outside 𝐸 is unchanged, so two point reads per member suffice in the entry
case. Repeated edits to one key compare the original binding with its final binding.
Empty batches contribute no element. Neither a seed, an aborted block, a failed
validation nor a change undone in the same commit contributes an element.

The outer collection uses `Txn(𝑅)` positions. A loop over batches followed by a loop
over their entries addresses an element by (𝑡, 𝑘). Keys in one batch are simultaneous.
On a deferred view 𝑡 belongs to the target realm. The cursor read by `source_version`
belongs to the source realm and can differ even when both clocks use the same realm.
A subscription selects the hidden cell holding the result of the resolved declaration.
This is a compiler operation. The surface syntax for consuming it remains open.

**Recursion.** A view defined by a fixpoint, such as reachability, has a derivative that is itself
a fixpoint over changes. DBSP's nested streams compute it: an inner time dimension iterates the
recursion, and the derivative is taken along both dimensions (Budiu et al., the section on recursive
queries). CCL has no recursive collection definition today, and a `LetRec` reaching the
transformation is refused.

## Worked examples

Each example states the view, its CCL schematically, its derivative for each source change, the
state the state rule yields, and the cost.

### A filtered sum

```python
@Materialize
def reserved() => Int requires Transaction:
    sum([o.qty for o in values(orders) if o.qty > 0])
```

In CCL, with `𝐷` the domain of `orders`:

```text
Sum(cast(λ r → r ▷ (orders ▷ unbox) ▷ (λ o → o.qty), {D | (__elem ▷ (orders ▷ unbox)).qty > 0}))
```

For `d orders = {𝑘 : ⟨𝑜 ↦ 𝑛⟩}`:

1. `unbox`: identity, `{𝑘 : ⟨𝑜 ↦ 𝑛⟩}`.
2. The data lambda: body reads its own position, `supp = {𝑘}`.
3. The cast: predicate reads its own position, `moved ⊆ {𝑘}`. The filtered change is
   `{𝑘 : ⟨(𝑜.qty if 𝑜.qty > 0) ↦ (𝑛.qty if 𝑛.qty > 0)⟩}`.
4. `Sum`: `ℎ = id` into a group: `d = [𝑛.qty > 0]·𝑛.qty − [𝑜.qty > 0]·𝑜.qty`.

State: one hidden cell, the root. `Sum` needs no accumulator. Cost: `1`. `materialize` derives this
program, and the test `the_rewritten_program` checks its shape.

### A per-key sum

```python
@Materialize
def qty_by_sku() => Map(Sku, Int) requires Transaction:
    map([s: sum([o.qty for o in g]) for s, g in groupby(values(orders), \o -> o.sku)])
```

For `⟨𝑜 ↦ 𝑛⟩` at `𝑘`:

1. `groupby`: groups `𝑜.sku` and `𝑛.sku`. Where they differ, `⟨𝑜 ↦ ⊥⟩` in the first and
   `⟨⊥ ↦ 𝑛⟩` in the second. The present-key domain's counts move by `−1` and `+1`.
2. `Sum` per group: `−𝑜.qty` at `𝑜.sku`, `+𝑛.qty` at `𝑛.sku`.
3. `map(…)`: the re-keying returns the group key, which is the position. The identity
   simplification drops `Sole`.
4. The root's change: an entry change at each touched SKU. An SKU whose count reaches zero is
   removed, and one whose count leaves zero is inserted.

State: the root `Map(Sku, Int)` and a count per SKU. Cost: `1`. The manual `v2_revenue.cambra`
keeps `n`, the live count, in each entry. It is this count, and its comment that an empty group
cannot be removed is the present-key domain's removal, which the store's `Remove` provides.

### An inverted index

```python
@Materialize
def carts_by_item() => Map(ItemKey, Set(CartKey)) requires Transaction:
    refs = [(i, c) for c, cart in carts for i in cart.lines]
    [i: set([r.1 for r in g]) for i, g in groupby(refs, \r -> r.0)]
```

For `⟨𝑜 ↦ 𝑛⟩` at cart `𝑐`, with removal as `𝑛 = ⊥`:

1. The dependent generator: `Uncurry` diffs `𝑜.lines` against `𝑛.lines`, giving `⟨(𝑖, 𝑐) ↦ ⊥⟩` at
   `(𝑐, 𝑗)` for each removed line and `⟨⊥ ↦ (𝑖, 𝑐)⟩` for each added one.
2. `groupby` on `.0`: each entry lands in group `𝑖`.
3. `set(…)` per group: `groupby` on the element, then `Drain`. The count of `(𝑖, 𝑐)` moves by the
   entry's sign. The set gains `𝑐` when it reaches one and loses `𝑐` when it reaches zero.
4. The outer present-key domain: item `𝑖` is removed when its group's count reaches zero.

State: a count per `(𝑖, 𝑐)`, a count per `𝑖`, and the root. Cost: `|𝑜.lines| + |𝑛.lines|`, the
size of the write. The manual `v4b_carts_by_item_unrolled.cambra` keys a flat membership by
`item/cart` with a `live` flag. The flag is the count where a cart lists an item at most once. A
cart that lists an item twice and then drops one line would make the flag wrong, and the count
right.

### A join with a lookup

```python
@Materialize
def revenue() => Int requires Transaction:
    sum([o.qty * products[o.sku]!.price for o in values(orders)])
```

The per-element body reads `orders` at its own position and `products` at `𝑜.sku`.

- **`d orders = {𝑘 : ⟨𝑜 ↦ 𝑛⟩}`.** `supp = {𝑘}`. `d = 𝑛.qty·products[𝑛.sku]!.price −
  𝑜.qty·products[𝑜.sku]!.price`. Cost `1`.
- **`d products = {𝑠 : ⟨𝑝 ↦ 𝑝′⟩}`.** By the lookup row, `supp = 𝐼[orders, .sku](𝑠)`. `×` is bilinear
  and `orders` is unchanged, so `d = Σ_{𝑘 ∈ supp} orders[𝑘].qty · (𝑝′.price − 𝑝.price)`. Cost
  `fan(𝐼[orders, .sku])`.

State: the root and the index `𝐼[orders, .sku]`.

The manual programs avoid the fan-out two ways. `v2_revenue.cambra` copies the price into the
order, which changes the definition. `v6_qty_by_region.cambra` keeps `qty_by_cust`, a sum per
join key, and moves it whole. That is **aggregate pushdown**: `Sum` is linear and `×` is bilinear,
so

```text
Σ_𝑘 orders[𝑘].qty · price(orders[𝑘].sku) = Σ_𝑠 price(𝑠) · Q(𝑠),   Q(𝑠) = Σ_{𝑘 : orders[𝑘].sku = 𝑠} orders[𝑘].qty
```

`Q` is a per-key sum, maintained at cost `1`. The derivative for a price change is then
`(𝑝′.price − 𝑝.price)·Q(𝑠)` at cost `1`, and the index is not needed. The rewrite is an equality
of CCL terms that follows from the two classes, applied before derivation. It is the factorized
maintenance of F-IVM (Nikolic and Olteanu, SIGMOD 2018). **[Open]** Whether the compiler applies
it automatically.

### A per-group max

```python
@Materialize
def max_price_by_sku() => Map(Sku, Int) requires Transaction:
    map([s: max([o.price for o in g]) for s, g in groupby(values(orders), \o -> o.sku)])
```

For `⟨𝑜 ↦ 𝑛⟩` at `𝑘`: `groupby` as in the per-key sum. `Max` per group: `𝐺(𝑀) = Bag(Int)`, so
`[𝑜.price]` is decremented in group `𝑜.sku` and `[𝑛.price]` incremented in group `𝑛.sku`, and
each touched group's new maximum is its bag's top.

State: a `Bag(Int)` per SKU, ordered, and the root. Cost: `log`. The manual `v5_max_price.cambra`
raises the maximum on insert and, on removal of the maximum, rescans `orders` for the SKU: cost
`|orders|`, which the judgement rejects. The bag stores one weight per distinct price per SKU,
at most one entry per order.

## A composite view

This view chains thirteen subterms of eight operator kinds, with three helpers and six `let`s, over
three cells. It is derived from the rules for a change to each cell, with no rule beyond those
above.

### The definition

```python
Item = {sku: Sku, qty: Int}
Order = {customer: CustomerId, items: List(Item), status: String}
Product = {price: Int, category: String}
Customer = {region: String, tier: String}

orders: Cell(Map(OrderId, Order)) := empty_map()
products: Cell(Map(Sku, Product)) := empty_map()
customers: Cell(Map(CustomerId, Customer)) := empty_map()

def line_revenue(it: Item) => Int requires Transaction:
    it.qty * products[it.sku]!.price

def region_of(o: Order) => String requires Transaction:
    customers[o.customer]!.region

def category_of(top: Option({Int, String})) => Option(String):
    match top:
        case Option::some(t):
            Option::some(t.1)
        case Option::none:
            Option::none

@Materialize
def storefront() => Map(String, {top_category: Option(String), active: Int}) requires Transaction:
    live = [o for o in values(orders) if o.status != "cancelled"]
    lines = [(region_of(o), products[it.sku]!.category, line_revenue(it))
             for o in live for it in o.items]
    rev = map([k: sum([l.2 for l in g]) for k, g in groupby(lines, \l -> (l.0, l.1))])
    rows = [(k.0, k.1, t) for k, t in rev]
    top = map([r: max([(e.2, e.1) for e in g]) for r, g in groupby(rows, \e -> e.0)])
    pairs = [(region_of(o), o.customer) for o in live]
    active = map([r: sum([1 for c in set([p.1 for p in g])])
                  for r, g in groupby(pairs, \p -> p.0)])
    map([r: (top_category=category_of(top[r]), active=n) for r, n in active])
```

A map iterates as `(key, value)` pairs
([chl-spec.md, "7.2 `groupby`"](../../../docs/chl-spec.md#72-groupby)). `top` is the maximum of
`(revenue, category)` pairs, so its second component is the top category.

### The term after inlining

The helpers inline into the data lambdas that call them. Writing `𝑂`, `𝑃`, `𝐶` for the three
cells, the subterms are:

| Name | Term | Operator | Class |
|---|---|---|---|
| `live` | `cast(λ 𝑟 → 𝑟 ▷ 𝑂, {status != "cancelled"})` | filter | linear |
| `lines₀` | `(λ 𝑟 → λ 𝑗 → 𝑗 ▷ ((𝑟 ▷ live).items ▷ unbox)) ▷ uncurry` | dependent generator | linear |
| `lines` | `λ (𝑟, 𝑗) → (𝐶[𝑜.customer]!.region, 𝑃[𝑖𝑡.sku]!.category, 𝑖𝑡.qty · 𝑃[𝑖𝑡.sku]!.price)` over `lines₀` | map with two lookups | linear in `lines₀`; lookups in `𝐶`, `𝑃` |
| `g₁` | `groupby(lines, (l.0, l.1))` | groupby | via the third support row; counts |
| `rev` | `Sum` per `g₁` group, re-keyed by identity | per-group sum | aggregate, `𝐺(𝑀) = Int` |
| `rows`, `g₂` | `rows` re-reads `rev`'s entries pointwise; `groupby(rows, e.0)` | map, groupby | linear; counts |
| `top` | `Max` per `g₂` group of `(e.1, e.0.1)` | per-group max of sums | aggregate, `𝐺(𝑀) = Bag` |
| `pairs` | `λ 𝑟 → (𝐶[(𝑟 ▷ live).customer]!.region, (𝑟 ▷ live).customer)` over `live` | map with a lookup | linear; lookup in `𝐶` |
| `g₃` | `groupby(pairs, p.0)` | groupby | counts |
| `distinct` | `set` per `g₃` group: `Drain` per `(r, c)` | distinct | aggregate, counts |
| `active` | `Sum(1)` per region over `distinct` | per-group count | aggregate |
| root | `λ 𝑟 → (category_of(lookup?(top, 𝑟)), active(𝑟))` over `active` | lookup join on the key | linear in each |

`live` is a shared subterm: `lines` and `pairs` both read it. The `Let` rule binds `live` and
`d live` once, and both derivatives read the one binding.

### The hidden cells

The state rule applied to the derivative yields:

| Hidden cell | Rule | Keyed by | Why the derivative reads it |
|---|---|---|---|
| `𝐼[lines₀, customer]` | index | customer → `(order, line)` positions | `lines` looks up `𝐶` at `𝑜.customer` |
| `𝐼[lines₀, sku]` | index | SKU → `(order, line)` positions | `lines` looks up `𝑃` at `𝑖𝑡.sku` twice; one index serves both reads |
| `𝐼[live, customer]` | index | customer → order positions | `pairs` looks up `𝐶` at `𝑜.customer` |
| `rev` | materialized | `(region, category)` | `g₂` reads it at a point; its `post` reads the old sum |
| count of `g₁` | count | `(region, category)` | `rev`'s present-key domain |
| bag of `top` | accumulator | region → `Bag((Int, String))` | `Max`'s `post` |
| count of `g₂` | count | region | `top`'s present-key domain |
| count of `distinct` | accumulator | `(region, customer)` | `Drain`'s `post` |
| `active` | materialized | region | the root reads it at a point |
| `top` | materialized | region | the root reads it at a point |

`live`, `lines₀`, `lines` and `pairs` are point-recomputable from `𝑂`, `𝑃` and `𝐶` (rule 2), so they
hold no cell. The root is point-recomputable from `top` and `active`, so it holds no cell either,
and a call of `storefront()` reads it entry by entry. `rev`'s present-key count and `top`'s
present-key count are the counts of `g₁` and `g₂`.

`𝐼[lines₀, customer]` and `𝐼[live, customer]` index the same order positions by the same key
through two subterms. `lines₀`'s positions are pairs `(order, line)` whose first component is a
position of `live`. A rule that recognizes an index on a dependent generator's outer positions
would serve both from one cell. The state rule as stated keeps two.

### An order changes status

`d𝑂 = {𝑘 : ⟨𝑜 ↦ 𝑛⟩}` with `𝑜.status = "paid"` and `𝑛.status = "cancelled"`. `𝑃` and `𝐶` are
unchanged, so every lookup row contributes nothing.

1. `live`: the cast's predicate fails at `𝑛`: `⟨𝑜 ↦ ⊥⟩` at `𝑘`.
2. `lines₀`: `Uncurry` diffs `𝑜.items` against `∅`: `⟨(𝑜, 𝑖𝑡ⱼ) ↦ ⊥⟩` at each `(𝑘, 𝑗)`.
3. `lines`: pointwise, each entry's old value recomputed with the old `𝐶` and `𝑃` by rule 2:
   `⟨(𝑟, 𝑐ⱼ, 𝑣ⱼ) ↦ ⊥⟩` with `𝑟` the customer's region, `𝑐ⱼ` the line's category and `𝑣ⱼ` its
   revenue.
4. `g₁`: each entry leaves group `(𝑟, 𝑐ⱼ)`; the group's count drops by one.
5. `rev`: `rev[(𝑟, 𝑐ⱼ)] −= 𝑣ⱼ`; a group whose count reaches zero is removed.
6. `g₂`: each changed `rev` entry is in group `𝑟`, `⟨(𝑠ⱼ, 𝑐ⱼ) ↦ (𝑠ⱼ − 𝑣ⱼ, 𝑐ⱼ)⟩` or `↦ ⊥`.
7. `top`: in `𝑟`'s bag, `[(𝑠ⱼ, 𝑐ⱼ)]` is decremented and `[(𝑠ⱼ − 𝑣ⱼ, 𝑐ⱼ)]` incremented. `top[𝑟]` is
   the bag's new top. This is a max of sums under a decrease.
8. `pairs`: `⟨(𝑟, 𝑜.customer) ↦ ⊥⟩` at `𝑘`.
9. `distinct`: the count of `(𝑟, 𝑜.customer)` drops by one, removing the member at zero.
10. `active`: `−1` at `𝑟` where a member was removed.
11. Root: an entry change at `𝑟` where `top[𝑟]` or `active[𝑟]` changed.

Maintenance writes: `rev` and its count at `(𝑟, 𝑐ⱼ)` for each line, `top`'s bag and `top` at `𝑟`,
the distinct count at `(𝑟, 𝑜.customer)`, and `active` at `𝑟`. The indexes `𝐼[lines₀, ·]` and
`𝐼[live, customer]` lose the order's positions.

Cost: `|𝑜.items| × (1 + log)`, the size of the written order.

### A product's price changes

`d𝑃 = {𝑠 : ⟨𝑝 ↦ 𝑝′⟩}` with only `price` changed.

1. `live`, `lines₀`, `pairs`: they do not read `𝑃`, so their changes are nil.
2. `lines`: by the lookup row, `supp = 𝐼[lines₀, sku](𝑠)`. At each `(𝑘, 𝑗)` there, region and
   category are unchanged and the revenue changes: `⟨(𝑟, 𝑐, 𝑞·𝑝.price) ↦ (𝑟, 𝑐, 𝑞·𝑝′.price)⟩`.
3. `g₁`: each entry stays in its group `(𝑟, 𝑐)`.
4. `rev`: `rev[(𝑟, 𝑐)] += 𝑞·(𝑝′.price − 𝑝.price)` per line.
5. `g₂`, `top`: as steps 6 and 7 above, for each touched `(𝑟, 𝑐)`. A price cut is a decrease of a
   sum, and the bag finds the new top.
6. `distinct`, `active`: nil.

A change of `category` instead moves each reached line from group `(𝑟, 𝑐)` to `(𝑟, 𝑐′)` in step 3.

Cost: `fan(𝐼[lines₀, sku]) × (1 + log)`, the number of order lines naming `𝑠`. With aggregate
pushdown over `(region, category, sku)`, the price change costs the number of regions that hold the
SKU, at the price of one more per-key sum.

### A customer moves region

`d𝐶 = {𝑢 : ⟨𝑥 ↦ 𝑥′⟩}` with `𝑥.region = 𝑟`, `𝑥′.region = 𝑟′`.

1. `lines`: `supp = 𝐼[lines₀, customer](𝑢)`. Each reached line moves from `(𝑟, 𝑐, 𝑣)` to
   `(𝑟′, 𝑐, 𝑣)`.
2. `g₁`, `rev`: `rev[(𝑟, 𝑐)] −= 𝑣` and `rev[(𝑟′, 𝑐)] += 𝑣` per line, counts moving with them.
3. `g₂`, `top`: both `𝑟`'s bag and `𝑟′`'s bag change. `𝑟`'s sums decrease.
4. `pairs`: `supp = 𝐼[live, customer](𝑢)`. Each reached order moves from `(𝑟, 𝑢)` to `(𝑟′, 𝑢)`.
5. `distinct`: the count of `(𝑟, 𝑢)` drops by the number of `𝑢`'s live orders, and the count of
   `(𝑟′, 𝑢)` rises by it. `𝑢` leaves `𝑟`'s set at zero and joins `𝑟′`'s.
6. `active`: `−1` at `𝑟`, `+1` at `𝑟′`.

Cost: `(fan(𝐼[lines₀, customer]) + fan(𝐼[live, customer])) × (1 + log)`, the customer's order
lines and live orders.

### Several writes in one transaction

A transaction that cancels order `𝑘` of customer `𝑢` and then moves `𝑢` to `𝑟′` is maintained by
the order derivative at the pre-transaction state, then by the customer derivative at the state
after the first write. The customer derivative's index `𝐼[live, customer](𝑢)` no longer holds `𝑘`,
so the cancelled order is not moved to `𝑟′`. That is the cross term `d𝑂 ⊗ d𝐶`, read off the state
([Several sources](#several-sources)). In the opposite order, the order derivative reads `𝐶⁺`, so
the cancelled order's lines leave `𝑟′`, where step 1 of the customer derivative put them.

### What the composite needed

The short examples did not exercise these:

- **Shared subterms.** `live` feeds two branches. Sharing comes from the `Let` rule. Without it,
  `live`'s derivative would be computed twice per write, and the two copies would be two hidden
  subterms if either were materialized.
- **State for intermediate collections.** `rev` is read at a point by the next `groupby` and is
  materialized. The pointwise chain `live → lines₀ → lines` holds no state.
- **Indexes on intermediate collections.** The lookups in `lines` and `pairs` index `lines₀` and
  `live`, not a cell. The positions are a cell's positions extended by the generator's index, so
  the index is maintained from the changes of those intermediate collections, which rule 2
  recomputes from `𝑂`.
- **Cross terms.** Handled by sequential maintenance, with no rule of their own.
- **Aggregates of aggregates.** `top` is a `Max` over the outputs of a `Sum`. A `Sum` change is a
  decrease as often as an increase, so `Max` needs its bag even where no source entry is removed.
  The informal rule "max recomputes per group" would scan here.
- **Redundant indexes.** Two subterms index the same positions by the same key
  ([The hidden cells](#the-hidden-cells)).

### Term size

The derivative's size is linear in the view's size:

- **One rule per node.** Each rule's right-hand side holds `𝒟` of each child at most once, and
  base subterms only by the variables the `Let` rule binds.
- **Old and new values are `let`-bound.** A data lambda's rule evaluates its body twice per
  position. The body is the original subterm, referenced by a binding, not a copy.
- **A support row adds one probe per site.** The number of support sites is at most the number of
  lookups and equalities in the term.

Without the `let`s, the `Apply` rule copies `𝑎` into both `(𝑎, 𝒟⟦𝑎⟧)` and the function's base
evaluation, and the size doubles per nesting level. A-normal form before the transformation keeps
it linear. The **bound**: on an A-normal term, `|𝒟⟦𝑡⟧| ≤ 𝑐·|𝑡|` for a constant `𝑐` that the rule
table fixes, and the hidden cells number at most one per subterm plus one per support site.

State size per cell is bounded by the sources: an index holds one entry per position of the
indexed subterm, and an accumulator one weight per distinct value per group. The work per write
grows with depth as the product of the fan-outs along the path from the changed source to the
root: `fan(𝐼[lines₀, customer])` is orders per customer times lines per order. Aggregate pushdown
is the rule that bounds it, where the operators above the join are linear.

## The implementation

The module `materialize` under `src/ccl/` implements a fragment of the calculus: its root file and
its `derivative`, `derive` and `splice` submodules. `derivative` computes a part's change under one
entry write, `derive` selects the parts kept in hidden cells and builds their maintenance, and
`splice` places the maintenance around each write of a source cell.

### What carries over

- **The splice.** Maintenance placed before each write of a source cell, after inlining and
  before `transact_phase`, is the placement [Transactions](#transactions) requires.
  `materialize::ViewInlining`, which the pipeline passes to the inlining after the derivation,
  stops it from moving a hidden-cell read past a maintained write.
- **The old value by a checked lookup.** The maintenance reads `(cell, key) ▷ lookup?` before the
  write, with a mention that reads that entry alone. That is the `𝑜` of the entry change.
- **One-sided changes.** An entry write `⟨𝑜 ↦ 𝑛⟩` is maintained as `⟨𝑜 ↦ ⊥⟩ ; ⟨⊥ ↦ 𝑛⟩`, by
  composition ([Collections change by entries](#collections-change-by-entries)). A maintenance
  binds the tuple `(put, whole, remove, put_after, remove_after, cell)` (`splice::parts`). An
  entry write `cell[𝑘] := 𝑣` becomes `put(𝑘, 𝑣); cell[𝑘] := 𝑣; put_after(𝑘, 𝑣)`, a removal calls
  `remove` and `remove_after` around it, and a whole write calls `whole` before it. `put_after` and
  `remove_after` are `unit` unless a part is maintained by [re-entry](#re-entry), and the splice
  omits a call to `unit`.
- **Seeds.** A hidden cell seeded with its subterm over the cell's initializer is the state
  invariant's base case.
- **Reload identity.** Hidden-cell sites keyed by the view and the seed's content hash.

### How the code derives a change

- **Changes.** `derivative::Delta` is `Nil`, an entry change, an additive change, a change inside
  the value at one position (`At`), the members' change of a `Max` or `Min` (`Aggregate`), an
  entry change at every position of an index group (`Each`), or a recompute naming its node.
  Records, variants and replacements of scalars have no change of their own, so a node that needs
  one is a recompute.
- **Support.** The data-lambda rule reads a changed collection at its own position, or, over keys,
  in groups refined by an equality with the position (the third row of [Support](#support)). A
  lambda over a cell the write leaves alone, whose body looks the written cell up at one key the
  position computes, takes the lookup row: its change is an `Each` over the positions of an index
  on that key. `Sum` consumes an `Each`. A part whose lookup row reaches another consumer is
  maintained by [re-entry](#re-entry).
- **Equi-joins.** For a sum over two distinct map cells, `join_shape` exposes the two positions
  and their predicate in a flattened product or nested sums. `Derive::joined` takes an equality
  between a key of each position. Each side indexes its positions by that key. A removal subtracts
  the sum over the other index's matching positions and an insertion adds it. The remaining
  predicates guard each contribution. A second write sees the first write's index changes, which
  supplies the cross term ([Several sources](#several-sources)).
- **Aggregates.** `Sum` is additive. A `Sum` over a comprehension with two generators is derived as
  the sum of each outer position's sum, `Sum(𝑓 ▷ uncurry) = Sum(λ 𝑟 → Sum(𝑓(𝑟)))`, which holds
  because the fold is associative. `Max` and `Min` keep each group's members' values by position,
  not an ordered bag, so `post` reads the whole group: its cost is `fan` of the group, the group's
  size. `Drain` yields `unit` whatever its members, so its change is nil, and a `set(…)`'s element
  is present where its group's count is positive. `Sole` keeps nothing, so a re-keying `Sole` is
  refused.
- **State.** The selection keeps a part that changes additively and reads only source cells, and
  keeps a result collection at the root or in a record or tuple. The collection can hold
  pointwise values, groups with scalar or tuple aggregates, or `unit`s (a set). A group read
  by another group can also be kept. Its consumer reads the keys of that hidden map, including
  in the types that name those keys. Each intermediate entry write maintains the next group.
  A dependent generator keeps the two elements at each pair of positions. The outer entry
  change enumerates the old and new inner collections, and the consumer reads element pairs
  from the hidden map. The state rule's attached state is emitted as views of the sources,
  built by the typed group-by
  constructor (`typed::groupby`), and the same walk derives and maintains them. A group's presence
  count is built as an index is: the group-by of the image the view's keys range over, by the
  image's value, each group summing `1` (`derivative::count_view`). A `Max` or `Min`'s members are
  the group-by of the members' values (`derivative::members_term`). An index is the group-by of the
  source's positions by the lookup's key, with a count of its own (`Index::definition`). Each is
  seeded by its definition over the cells' initial values, and computed again from the map a whole
  write writes.
- **One walk per phase.** Each one-sided change is derived by one `derivative::Derive` over one
  `derivative::Bindings`, shared by every part of the view, so the `Let` rule holds across parts.
  `Bindings` is a flat prelude of `let`s, each total and free of writes, keyed by the bound term up
  to renaming. A term bound twice is bound once. A position is always a name, and two names bound
  to one atom are the same position. The maintenance of a part follows its derivative in the same
  `Bindings`, and its writes are grouped by guard into one conditional each. `Bindings::assemble`
  drops the `let`s no write reads, and places a `let` that one guard's writes alone read inside
  that guard's conditional, so a hidden entry is read only where the write touches it.
- **Term size.** The maintenance is reduced before it is spliced (`materialize::tidy`): a test
  whose answer a guard around it decides, a match of a constructor, a match of a conditional of
  constructors, additions of `0`, `let`s that only rename, and empty statements. The splice reduces
  each call's inlined body again. `maintenance_budget` bounds the nodes of a maintained write
  by a multiple of the inlined transaction's size without materialization.
- **Cost.** `derivative::cost` folds over a part's change. A recompute costs `∞`; every other
  change is finite, and its `fan` factors are not reported (`derivative::Cost`).
  `derive::scans_in_change` refuses a part whose change evaluates an aggregate
  over every position of a cell at each write. It reads the terms of the change and the `let`s
  the change reads, both the derivative's own and those of the part's scope. An aggregate counts
  when its input's domain is `σ₁(𝑥)` unrefined and `𝑥` is a cell or the binder of a cell read. An
  aggregate over a group ranges over a refined domain, and the group's state serves it
  (`a_change_that_evaluates_an_aggregate_over_an_unwritten_cell_is_refused`). A refusal names the
  recompute's subterm and its read (`derivative::Reads`): every entry of a cell, or every position
  an index group holds. A subterm that is the body of a library function inlined at the call
  (`sum`, `max`, `box`) is named by the collection it takes (`derivative::anchor`).
  `a_refusal_names_the_subterm_and_its_read` checks the text and span. A refusal lists which
  bindings derive for the source write. If the blocking node has no spelling in the program,
  the diagnostic points to the definition.

### Re-entry

A part whose dependence on a written cell `𝐶` is only through lookups `(𝐶, 𝑘) ▷ lookup?` is
maintained under writes of `𝐶` by re-entry, where the derivative of the write yields no change the
part's consumer follows. A `Sum` follows the lookup row's `Each`, so a sum of lookups is derived
instead ([How the code derives a change](#how-the-code-derives-a-change)). Each key `𝑘` must be
computed from the positions of another source cell `𝑆`. `derivative::lookup_sites` finds the lookups, and `Shared::index_key`
states each key as an index key over `__elem`. Such a part is not derived under `𝐶`'s write.
Instead, `derive::reentry` emits a loop before the write of `𝐶` at key `𝑠`, for each source `𝑆`
and each distinct index `𝐼`:

```text
match I[s] {
  some(group) → for r in keys(group) do
                  match S[r] { some(entry) → <removal phase of entry at r>; none → () };
  none → ()
}
```

The same loop with the insertion phase follows the write. With several indexes, from lookups at
several keys, the loop over each further group skips the positions that earlier groups hold. A
part's family (the part, its group count and its members) is re-entered together. A count of
distinct values shares the loop for each lookup its definition reads. The loop is the
lowering's form, built by `typed::for_loop` and `typed::keys`.
`a_reentered_write_sits_between_its_removal_and_insertion_loops` checks that the removal loop
precedes the write and the insertion loop follows it.

Selection accepts re-entry only when every read of the written cell is a lookup with a
total index key over another source's positions. An unaccounted read leaves the original
refusal in force. For example, a scan of prices to compute an order's charge still reads
the whole cell at every write.

`a_reentered_view_follows_its_writes` runs three views over three transactions.
`a_reentered_maximum_follows_its_writes` runs the fourth.
For each of seeds 1 through 4, `reentered_harness` checks the complete map after each of
eight transactions. It compares the materialized view and the plain function separately with
`reentered_answers`, which rebuilds the result from the orders and products after the writes.
Odd seeds start with empty maps. Even seeds start with three orders and two products. The
maximum and the differential test are ignored by default for their time and memory use.

All four views follow their writes in the three-transaction test. In the differential test the
maximum of `price_of` per `qty` group has two conditional writes to `products`. Each write
walks an index group before and after the write. The second write reads the first branch's
result at the transaction's position. Copying that result's definition into the second
write's loops would repeat the first write's histories, including the types that lambda
elimination builds for them. The
[writer placement rule](mutability.md#reading-a-cell-after-a-write-in-the-block)
keeps those histories at their original positions
(`each_conditional_loop_has_one_history` in `tests/it/compilation_pipeline/transactions.rs`).

For seed 1 the four loops and the commit group give five `letrec` groups after transaction
lowering. Lambda elimination produces about 75,000 term nodes. In a release run the process
holds about 7.4 GiB at the end of planning and peaks at 9.5 GiB during execution.

The other three views are the filtered join summed per looked-up category, the sum of `qty` per
looked-up category and the stored collection
`box([price_of(o.sku) for o in values(orders)])`. A skipped write can leave a branch with no
row for the transaction. The [flat union](../../interpreter/design-operators.md#joining-branch-results)
retains the branch's statements of absent keys so the loop can complete
(`a_loop_reads_a_record_after_a_skipped_write_and_removal` in
`tests/it/compilation_pipeline/transactions.rs`). A sum of lookups at two keys maintains
a separate index for each key
(`a_reentered_sum_follows_lookups_at_two_keys`). A lookup at a constant key indexes all positions
under that key (`a_view_filtered_by_a_lookup_at_a_constant_key`).

A loop over the keys of a cell's entry inside a transaction plans
(`a_loop_in_a_block_over_the_members_of_a_cell`, in
`tests/it/compilation_pipeline/transactions.rs`).

### Where it departs

- **A sum consumes the equi-join's matches.** A self-join changes both generators at once.
  It has no one-sided support rule. A product without a separating equality requires a scan
  (`a_refusal_names_the_subterm_and_its_read`, case `a_join`).
- **A distinct count inside a group requires an image defined across all groups.** A filter
  whose types depend on the enclosing group prevents that definition
  (`refuses`, case `distinct_count_of_a_filtered_group`).
- **`Max` and `Min` over a whole cell are refused.** A removal of the extreme value reads the
  whole group, which is every entry of the cell
  (`a_refusal_names_the_subterm_and_its_read`, case `max_over_a_whole_cell`).
- **An index group can contain every source position.** A constant key indexes them all
  together. A write at that key visits them all, even when the result is a single sum
  ([Re-entry](#re-entry)).
- **Each write site holds its own copy of the maintenance.** A function that writes a cell cannot
  be bound inside a transaction (`pin_a_function_bound_in_a_transaction_writes_a_cell`).

### Compiler defects in the way

Each pin is a test in `tests/it/compilation_pipeline/materialized_views.rs`.

| Pin | Fails at | What it pins |
|---|---|---|
| `pin_a_group_by_over_a_generator_through_a_cell_lookup_in_a_function` | lambda elimination | the plain function of the inverted index |
| `pin_a_group_by_over_a_generator_through_a_cell_lookup_in_a_transaction` | planning | the inverted index, written in a transaction |
| `pin_a_correlated_count_over_a_map_after_two_writes` | `MapDomain` | two inserts, then a correlated count over the map |
| `pin_a_correlated_sum_over_a_map_argument_in_a_transaction` | `Product` | a correlated sum over a map parameter |
| `pin_a_loop_index_retrieves_its_own_item` | inference | a list field read at its own key |
| `pin_a_generator_over_a_boxed_maps_lookup_at_its_keys` | an inference panic | a generator over a boxed map's lookup at each of its keys |
| `pin_a_guarded_generator_over_a_cell_before_a_dependent_generator` | an inference scope violation | the composite's `lines` |
| `pin_a_group_by_over_a_filtered_cell_fed_to_a_sink` | scoping | a group-by over a filtered cell fed to a sink in a transaction |
| `pin_a_lookup_sum_after_a_whole_write_of_an_empty_map` | operator conversion | a whole write of a cell that a lookup's sum reads |
| `pin_a_map_literal_summed_through_a_map_parameter` | `post-lambda-elim` check | a whole write of a cell with a map literal |
| `pin_a_whole_write_from_another_cell_read_back` | `post-transact` check | a view read after a whole write of another cell's value |
| `pin_a_cell_initialised_with_a_group_by_over_a_map_literal` | `post-lambda-elim` check | a cell initialised with a group-by over a map literal |
| `pin_a_join_over_a_cell_initialised_from_a_comprehension` | operator conversion | a lookup join whose looked-up cell is initialised from a comprehension |
| `pin_a_comprehension_with_two_generators_and_an_equality_filter` | planning | an equi-join over a refined product domain |
| `pin_a_filtered_outer_generator_with_an_inner_sum` | operator conversion | the domain of the inner map under a filter |
| `pin_a_function_bound_in_a_transaction_writes_a_cell` | lowering | maintenance bound once per transaction |
| `pin_a_grouped_view_read_with_a_default` | inference | feeding a grouped lookup through `unwrap_or` |
| `pin_a_cell_of_a_thousand_record_literals_compiles_quickly` | compile time, about 107 s | a cell initialised with 1,000 records |
| `pin_a_map_literal_of_a_thousand_pairs_compiles_quickly` | compile time, about 23 s | a cell initialised with a map of 1,000 pairs |

The two compile-time pins use release builds. They and `the_plain_storefront` are
`#[ignore]`d. The full storefront exceeds the ordinary suite's budget.
`a_second_group_over_filtered_orders_and_items` in
`tests/it/compilation_pipeline/joins_aggregates_groupby.rs` checks both successive groupings
in the ordinary suite, including a filter on the orders and a tuple key over their items.
[Instantiation](type-parameters.md#generalized-types) preserves the types of the argument's
own terms, and generalization shares a predicate across binders it never reads.
`each_region_takes_the_maximum_of_its_own_category_totals` checks both groupings on a flat
source. On the full report the first grouping's keys depend on the row. Planning
[applies the second grouping's filter to the pair](type-inference.md#lifting-a-filter-onto-the-pair)
so each region sees its own category totals.

`the_storefront_definition_derives` checks the annotated
definition through inlining. `two_grouped_maps_in_one_result` checks both components of a
record after each write. On the full ten writes, `the_materialized_storefront` exceeded
28 GiB during lambda elimination in a run without debug assertions. That test and the
eight-transaction `storefront_harness` are ignored by default.

Lambda elimination turns a data lambda whose own parameter is refined by an enclosing lambda's
parameter, and whose body does not read that parameter, into one `const` collection, and drops the
refinement. Lowering never builds that shape: a group is a cast of a lambda over all positions
onto the group (`cast(λ 𝑖 → …)`). `typed::groupby` builds a group the same way, so the attached
state of a view does not reach the defect.

### The differential harness

`harness` in `tests/it/compilation_pipeline/materialized_views.rs` runs each maintained view over
four seeded scripts of eight transactions, two over cells that start empty and two over cells that
start with entries. The transactions run inside a `for` loop over the script. Each transaction
writes an order, a product and an order, each slot an insert or overwrite, a removal of a present
or absent key, or nothing, over small key ranges. After every transaction it compares the view
with the plain function. For a group-by over a filtered source the harness compares both runs
with the sums and minima the script computes in Rust (`harness_groups_of_a_filtered_source`).

### Operational cost

The table gives baseline mean wall time per overwrite transaction in a release build with
entry validation for the source map alone. The benchmarks run serially.
A comprehension over two integer ranges seeds a map of orders
with integer keys and 50 SKUs. The lookup sum multiplies each quantity by the price in a second
map of five products, with a default price of zero. The other views sum quantities or take the
least price among orders for each SKU.

After one warm-up overwrite, the process reads a batch of lines from standard input, each
encoding one overwrite. The last transaction signals completion on standard output. Removing
`@Materialize` leaves the seed and batch unchanged. Only a subsequent transaction requests the
result. The times therefore cover writes, including maintenance, and exclude the cost of
recomputing the plain view on demand. At both sizes the final reads of the plain grouped
views exceeded the 30 s read limit. All timed batches finished. The six maintained results
and both plain lookup sums agreed with an independent calculation.

| View | Orders | Overwrites | Plain | Materialized |
|---|---:|---:|---:|---:|
| Sum per SKU | 1,000 | 100 | 3.82 ms | 23.82 ms |
| Sum per SKU | 10,000 | 100 | 13.14 ms | 95.39 ms |
| Lookup sum | 1,000 | 12 | 3.12 ms | 435.57 ms |
| Lookup sum | 10,000 | 4 | 14.82 ms | 2278.35 ms |
| Minimum per SKU | 1,000 | 12 | 3.99 ms | 906.95 ms |
| Minimum per SKU | 10,000 | 4 | 13.80 ms | 8503.70 ms |

For an overwrite of an order, the grouped sum observes the old sum and count for each
qualifying group. The minimum observes the count and the members. It reads the members again
after the edit (`derive::read_back`). Both reads depend on the same snapshot entry. A write to
the minimum itself is blind and has an empty read plan. The lookup sum observes the index and
its count at the old and new keys.

The writer receives each of those maps as a shared root for point reads. The commit validates
the entries the writer observed. The delivery and validation plans are checked separately in
`a_maintenance_transaction_reads_each_hidden_map_by_entry` and
`a_grouped_write_plans_its_hidden_entries`.

In a CPU sample during inserts with one write site and a minimum per SKU, 63% of main-thread
samples were in `MemoProducer::consume_input`. Of all main-thread samples, 40% were in
`Tile::append` calling `state_held_values_under`, including 23% in
`Predicate::flatten_or`.
This work recurs as the maps grow even with a single copy of the maintenance.

The tests `a_single_write_inlines_within_a_node_budget` and
`a_single_write_compiles_within_a_node_budget` bound the size of the transaction after inlining
and transaction planning relative to the inlined transaction without maintenance.

### Moving the derivation after inference

A direct call of a function whose body is replaced receives the residual's reads. A whole
cell read explained by the original body leaves the call only if no written clause can
require it. All extra requirements and effects stay. The residual is then inlined like
any other function. A caller selecting an entry of its returned map can narrow that read
under the [entry validation rules](mutability.md#validation-is-sound-when-every-dependency-is-observed).

The derivation runs after inference, on a typed tree:

- **The view's term, once.** The first inlining keeps a materialized view's binding and leaves
  its calls as calls. Inference can leave several bindings of one declaration, for instance
  when a helper and its caller both read the view. A view takes no parameters or type arguments.
  Its bindings share one derivation and read the same hidden cells. The second inlining inlines
  the residual at each call site. A view no program calls is dropped by inference and has
  nothing to maintain.
- **Typed minting of maintenance terms.** Each phase boundary runs `typecheck`, which re-derives
  every node's type by inference's own rules and requires the recorded type to match.
  `src/ccl/typed.rs` holds constructors that take typed children and stamp the type the check
  derives; each panics with the invariant its children break. Every term the derivation emits is
  built through them.
- **Seeds over typed terms.** A seed is a stored subterm with its cells read as their initial
  values, copied with its binders renamed.

## Open questions

1. **Automatic state.** Whether the state rule may add secondary indexes and aggregate-pushdown
   sums on its own, or each must be declared ([Indexes](#indexes)).
2. **The fan-out policy.** Whether `fan(𝐼)` is accepted, reported, or refused
   ([Cost](#cost)).
3. **Refinements that read cells in a view's result type.** Whether the checker assumes the state
   invariant ([Refinements and dependent types](#refinements-and-dependent-types)).
4. **Faults in maintenance.** A write that makes the definition fault faults its own transaction's
   maintenance. Whether that write should instead be refused before it commits.
5. **Reads through references.** A view that reads a cell through a `Ref` (`CellDeref`) reads cells
   not known statically. A change to such a cell has no support row. One option treats the realm's
   cells as one collection keyed by address and the dereference as a lookup.
6. **Positional changes to lists.** Removing a middle element of a `List` renumbers every later
   position, so its change has the size of the suffix. Whether a list cell is maintained
   positionally or as a map from stable identities.
7. **Loops in a view body.** A local `mut` accumulator in a view is a fold. A fold whose step is a
   monoid action is an aggregate; any other fold takes the fallback, which scans.
8. **Commutative merges on hidden cells.** Whether increments to an aggregate's hidden cell merge
   at commit instead of conflicting ([Footprint and conflicts](#footprint-and-conflicts)).
9. **Maintenance bound once per transaction.** Several writes of a source in one transaction
    each carry their own copy of the maintenance. Lowering refuses a function declared inside a
    transaction (`pin_a_function_bound_in_a_transaction_writes_a_cell`), and that refusal stays.
    Whether the splice should bind the maintenance once some other way is open.
