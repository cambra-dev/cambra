# The Lean model of the CCL type system

`formal/` specifies selected operations of the
[CCL inference engine](../src/ccl/design/type-inference.md#1-algorithm-overview) in Lean 4.
Proofs establish properties of the model. Differential tests compare five modeled operations
with Rust on generated inputs. Neither form of validation establishes correctness outside its
stated fragment.

## The oracle stance: the model checks, it does not reproduce

The planned term-typing oracle checks admissibility: a type inferred by Rust must be accepted
for the term by the declarative typing judgment. It need not reproduce Rust's choice among
several valid types. This oracle is not implemented; see [The typing oracle](#the-typing-oracle).

The implemented oracles compare subtyping, polar merge, kind membership, kind merge and coalescing.
They compare each operation's verdict or result using its wire representation and model
equivalence, rather than comparing complete inference runs.
[The differential oracles](#the-differential-oracles) describes their inputs and exclusions.

## What is pinned today, and what is not

| Solver component | Model and differential coverage | Proof coverage |
| --- | --- | --- |
| `constrain_subtype` | `Subtyping` / `subtypeCheck`; generated pairs in the modeled concrete fragment. The solver's answers are checked against the facts every theory's answers share, and its proofs against the theory of evaluation. | Reflexivity and transitivity for well-formed types, in every theory; checker soundness for an `ask` that answers in the theory, and completeness for one that decides it. |
| The Σ subtyping premise | `SigmaBelow` relates a candidate list, element types and a kind. No differential of the full Σ rule. | `sigma_below_iff_elementwise` and `swapped_premise_is_unsound` specify the kind-premise direction. Binder correspondence and sums nested in types are not modeled. |
| `CompactType::merge` | `CompactTy.merge`, including the tuple width; each generated fold step is compared. | Commutativity, idempotence, associativity and congruence; leastness and uniqueness for the induced absorption order. |
| `admits_resolved` | `admitsCheck`; generated concrete types and kinds. | `admitsCheck_iff_admits`: the check decides `Admits`. |
| `CompactTypeKind::merge` | `mergeTypeKind`; encodable generated fold steps are compared. | Commutativity, idempotence and join associativity. Meet associativity is checked over a finite universe, not proved generally. |
| `coalesce_compact` | `coalesce`; generated compact bounds are materialized and compared. | Total result computation, well-formedness of successful results, and the conditional bound/leastness results described under [Materialization](#materialization-the-merge-is-a-bound-and-the-least-one). |
| Term typing | `Term` / `HasTy`; no Rust term-typing differential yet. | Progress, preservation and refinement soundness for the pure-core fragment below. |
| Bound recording, sweeping, `extrude`, traits, `simplify_type` and schemes | Not modeled or differentially checked here. | None here. |
| `compact_go` | Produces operands for the merge/coalesce differentials; its output shape is modeled by `CompactTy`. | The operation itself is not checked. |

A defect in `compact_go` can affect the shared operands before comparison and therefore escape
the merge and coalesce oracles. Agreement on those operands does not validate their construction.

[`CclFormal/Axioms.lean`](CclFormal/Axioms.lean) checks the axiom lists of named headline results
with `#guard_msgs` around `#print axioms`. The expected lists contain only `propext`,
`Classical.choice` and `Quot.sound`, with some results using only a subset. An added assumption or
`sorryAx` changes the checked output and fails the build. This is an explicit list of checked
results, not an automatic scan of every declaration.

A semantic change to modeled constraint or coalescing behavior must update the model in the same
change or record the divergence in the PR. Generated tests exercise this agreement but do not
prove it for all Rust inputs.

## The concrete type grammar

[`CclFormal/Ty.lean`](CclFormal/Ty.lean) defines `Ty`: base types, unsigned index ranges, data
source domains, `Txn`, functions, closed tuples, open tuples, records, closed variants and
refinements. Function kinds are the two fixed values `compute` and `data`. An open tuple is a
bound only, so the term calculus never types a value with one.

The grammar is a subset of concrete Rust types, not every type a fully inferred program can
contain. It has no Σ or witness-reference constructor and no open variant form. It also excludes
inference unknowns (`Hole`, `SharedHole`, `BoundedHole` and `Infer`), funkind variables, and the
`History` and `ChanDom` forms. The `ty_json` encoder in
[the differential harness](../tests/differential_oracle.rs) defines the supported wire boundary:
it rejects sum-bearing function kinds and function binders other than a raw name or no name.

`Ty.WellFormed` requires unique record/variant keys, recursively well-formed children, and
nonempty refinement lists over an unrefined base. Refinements are represented as lists; the
subtype relation reads a list as the conjunction of its predicates, so it observes neither their
order nor their repetition.

A dependent reference to an enclosing function binder is `Predicate.piBound`, corresponding to
`Name::PiBound`. Free references remain identity-bearing names. The subtype relation compares
closed codomains without a rename environment and does not read the function's binder-name slot;
the slot still participates in `Ty`'s structural equality. Closing binder references therefore
does not make the entire `Ty` representation independent of that slot.

The predicate grammar omits expression type slots. Predicate-local lambda binders use positional
references; embedded casts retain the target domain's refinement predicates. The Rust encoder
`pred_json` supplies these forms to match `eq_term_modulo_ty_slots`. The general binder
representation is specified in
[Forms](../src/ccl/design/type-inference.md#a-binder-reference-is-stored-in-one-of-two-forms).

## The declarative subtype relation

[`Subtyping.lean`](CclFormal/Subtyping.lean) defines the relation;
[`SubtypeChecker.lean`](CclFormal/SubtypeChecker.lean) implements its terminating checker.
`subtyping_of_subtypeCheck` and `subtypeCheck_of_subtyping` establish the two directions of
agreement. Rule examples are checked by `#guard` declarations.

The relation is read in a theory of the refinement predicates
([`Theory.lean`](CclFormal/Theory.lean)). A theory reads a value through its paths, the tuple
positions and record fields reached from the root. A point gives a value at every path and to every
free name a predicate reads. At each point an atomic predicate is true or false, and `and` and `or`
read as connectives ([`Formula.lean`](CclFormal/Formula.lean)). A point is in a type where the value
at each leaf's path belongs to the leaf (`Theory.inBase`). `Subtyping T x y` holds where `x` is
structurally below `y` (`StructurallyBelow`) and every point in `x` that satisfies `x`'s lifted
refinements is in `y` and satisfies `y`'s (`Theory.Within`).

The checker asks one question per [frame](#frames) (`withinCheck`): whether `x`'s lifted refinements
entail, at every point in `x` (`Theory.Entails`), what the deficit leaves of `y`'s lifted
refinements and range demands. `constrain_refined` asks the solver the same question (`smt_sub`).
The checker takes an `ask` that answers it, and decides `Subtyping T` for every `ask` that decides
`T` (`subtypeCheck_iff_subtyping`). Its acceptance needs half of that: where `ask` answers `true`
only where `T` entails (`Theory.Answers`), every pair it accepts is related
(`subtyping_of_subtypeCheck`).

Every point assigns its atoms coherently at every path (`Theory.atom_coherent`, `PathCoherent`). Of
the atoms about the value at a path, at most one `==` with a literal holds, and a bound below `𝑚`
that holds makes every bound below `𝑛 ≥ 𝑚` hold. At the root these are the two readings beside `and`
and `or` that Rust's structural entailment relies on (`elem_equals`, `elem_below`), so every theory
entails what holds under every coherent assignment (`Theory.Entails.of_coherent`). A location
(`Loc`) is a path into the element or into the value of one of the point's binders. A point's binder
point is a point, so every point is coherent at every location (`Theory.locCoherent`,
`LocCoherent`). At a path whose value is an `Int`, the atoms comparing the value there with an
integer literal read the point's integer at the path (`atom_boundAt`): `lt` is `< 𝑛` and `ge` is
`>= 𝑛`, the two comparisons a widened range's bound uses, and `gt` with the literal first is `𝑛 >`.
The free theory (`Theory.free`) fixes nothing else and entails least: its points are the assignments
coherent at every location. `freeAsk` decides it by `locBoundEntails`, under every reading of those
atoms at an integer at each location holding an `Int` or a range. Under one reading, `entailsIn`
joins each disjunct of the hypotheses' disjunctive normal form with the negation of each clause of
the demand's conjunctive normal form, and requires that no assignment coherent at every location
satisfies the result (`consistentIn`). Each range leaf contributes its own bound (`Ty.leafBounds`),
so a `0..0` leaf entails everything. A derivation in the free theory is one in every theory
(`Subtyping.of_free`), so a result proved with `freeAsk` holds in every theory.

Every theory's entailments share two more facts. Each entailment survives a narrower type, a
stronger held set and a weaker demanded set (`Theory.Entails.mono`), and each theory entails what
the free theory does (`Theory.entails_of_freeAsk`).

The theory of evaluation (`Theory.evaluation`,
[`EvaluationTheory.lean`](CclFormal/EvaluationTheory.lean)) reads every predicate as
`Predicate.evalRead` evaluates it. A point gives a literal, or none, at each location and to each
free name. An atom holds where it evaluates to `true`. A point's integer at a path is the literal
there where that literal is an `Int`.

A tuple's width is part of its type
([Tuple width](../src/ccl/design/type-inference.md#tuple-width)). The `tuple` rule relates two
closed tuples of equal width, `tupleOpen` a closed tuple below an open one listing at most its
positions, and `openTuple` two open tuples the same way. No rule puts an open tuple below a closed
one.

Any two leaves of the `Int` chain, `Int` and the ranges `0..𝑛`, are structurally related (`chain`),
and the semantic part reads the ranges. Where the lhs leaf at a path is wider than the rhs range
`0..𝑛` there, the rhs demands the range's bound read at the path (`rangeDemandsAt`). A range is
therefore below every range that includes it and below `Int`, mirroring `constrain_go`'s
`(UIntRange(a), UIntRange(b)) if a <= b` and `(UIntRange(_), Base(Int))` arms. A refined `Int` or
wider range is below a range where its refinements put every value in the range. An unrefined `Int`
or wider range is below a narrower range only in a context with no point, since nothing else bounds
its values. `constrain_go`'s base arm refuses that pair without a query, and the differential
drivers record the refusal as the solver's answer
([The differential oracles](#the-differential-oracles)). A data domain stays invariant because the
function edge relates two data domains in both directions.
`absorbUIntRanges` mirrors coalesce's `absorb_uint_ranges`: where `Int` and ranges meet at a
position, a join keeps the greatest and a meet the least.

The relation differs from the Rust implementation in three recorded ways: it has no trivial-equality
shortcut, compares closed function codomains without binder correspondence, and has no
partition-collapse arm. The module documentation states these boundaries. In particular, omitting
the equality shortcut exposes the need for unique field keys in the reflexivity theorem.

`subtyping_trans` requires `Ty.WellFormed` for all three types and two subtype derivations.
It adds no rename-environment premises. This is a theorem about the modeled grammar; it does not
extend the fragment to inference variables or dependent sums.

### Frames

A **frame** of a type is a part the relation relates as an edge of its own: the type's root, each
function's domain and codomain, and each variant's payloads. A product's positions and fields are
paths of the frame that holds the product, and the semantic part reads them at that frame's root.
`OwnReads`, `FramesExact`, `FrameFree` and `JoinsFrameFree` use the word in this sense.
`constrain.rs` uses it for the coordinates a substitution reads a type in, a different sense.

### Binder contexts

The relation is judged in a context of binders, innermost first (`Binder`, `Theory.lean`). A
codomain is related with its function's binder, whose value is in the rhs's domain, the arguments
both functions accept, so a codomain's refinement may read the binder as that domain describes it.
`constrain_go` judges the codomain edge in the same scope
([A codomain is judged under its binder](../src/ccl/design/type-inference.md#a-codomain-is-judged-under-its-binder)).

A product's parts are related with the product edge's lhs as a **root**. A tuple's position is also
related with its earlier positions. Telescope numbering makes position `𝑖 - 1` the position's binder
`piBound 0` (`Predicate.telescopeAt`), and the context names each earlier position as an **alias**,
the root's value at the position's path (`positionContext`). A position of a dependent tuple
therefore reads the earlier positions as the lhs holds them, as `constrain_go`'s `DepTuple` arm
reads them ([4.8 Dependent tuples](../src/ccl/design/type-inference.md#48-dependent-tuples)). A
point holds the value of each function binder and each root (`Theory.inBinders`), and `ctxLoc`
sends each binder reference to its location: a binder of the point, or a path of the nearest root.

A theory relates contexts by rereading a point (`Theory.reread`): the reread point has the point's
element, and its binder `𝑗` holds the point's value at a chosen location. An atom holds at the
reread point as it holds at the point with its binder references relocated (`atom_reread`). A
relation judged in one context therefore holds in every context that reads it (`Within.reread`), and
a relation judged with no context holds in every context. A relation judged in `Δ` holds in a
context of the same shape whose every point is in `Δ` (`Subtyping.narrow`). Read relocated, an
assignment coherent at every location stays coherent at every location (`LocCoherent.relocate`), so
the free theory's reread point is one of its points.

A cast's target refinements read their own element, and a predicate has no spelling for the element
outside the cast. Relocating a cast's target therefore sends a binder reference it keeps to the
cast's element (`Predicate.relocate`), and a cast target that reads an earlier position has no
reading at the root. No theory the model stands for reads a cast's target: the SMT encoding
abstracts a cast atom to a fresh constant, and evaluation gives a cast no value. The differential
oracle's encoder refuses such a type.

## Terms, typing, and safety

[`Term.lean`](CclFormal/Term.lean) defines literals, indexed variables, lambdas, application,
let-bindings, tuples/projections, tagged variants/cases and refinement casts. It defines values,
capture-free substitution, call-by-value stepping, a filter-blocked judgment and `HasTy`.

`Ty.TermFragment` restricts all refinement predicates to `Predicate.elemOnly`. Such predicates
can use the refined element but not free names, enclosing Pi binders, predicate-local lambdas or
embedded casts. `HasTy` enforces this restriction where a typing rule selects a type.

`HasTy` is read in a theory, and subsumes along that theory's `Subtyping`. `HasTy.sub` relates the
two types in a binder context and takes a value for each function binder and each root the context
holds (`Binder.boundTypes`), each typed at its binder's type. A context with no binders needs no
values.
[`WellTypedTermsAreSafe.lean`](CclFormal/WellTypedTermsAreSafe.lean) proves `progress` in every
theory, and `preservation` and `refinement_soundness` in every theory with a reading of the values
(`Theory.ValueReading`): a point for each list of values, the element's first and each binder's
after it, which holds an atom exactly where the atom evaluates to `true` on them.

- `progress`: a closed well-typed term is a value, takes a step, or is filter-blocked.
- `preservation`: a step preserves typing when the context's types are in the term fragment. A
  projection needs the reading: `Subtyping` relates two tuple types by their whole lifted
  descriptions, so a component's type follows from what the tuple's point satisfies.
- `refinement_soundness`: if a closed refined term evaluates to a value, its predicates hold on
  that value. This does not assert that evaluation terminates or that a filter never blocks. A
  theory without a reading may entail what no value satisfies; one with no points entails every
  refinement. The free theory and the theory of evaluation have one, and
  `refinement_soundness_in_evaluation` states the theorem in the latter. Evaluation reads `not` as
  two-valued and `and` and `or` as Kleene's connectives, so a predicate evaluates to `true` exactly
  where it holds propositionally under the truth evaluation gives its atoms
  (`Predicate.holds_evalIn`).

Composition, record terms, wildcard case arms and dependent term refinements remain outside this
calculus. `case_binder_sound` covers tagged arms, not wildcards. Extending it to wildcard payloads
requires checking the payload-binding rule; the existing tag-arm result provides no such coverage.

## The polar merge

`CclFormal/Merge.lean` defines a compact representation and a polarity-indexed merge.
It models selected fields of Rust's `CompactType`, not the complete solver state.
A function slot is `(KindMerge, MergeTree (CompactTy × CompactTy))`: a kind and the operands the
merges met, each a domain and a codomain. A merge joins the kinds and puts the two slots' trees
under one node. Two slots are `equiv` where their kinds are equal and each slot's operands are among
the other's (`covers`), compared syntactically. Rust compares operands with `equiv` instead
(`CompactType::equiv_in`). Materialization merges the domains at `!pol` and the codomains at `pol`
([The function slot keeps its operands](#the-function-slot-keeps-its-operands)).

Kind accumulation uses `joinKind`: `unknown` is its identity, `data` and `compute` are
incomparable, and `conflict` absorbs either. The kind's domain rule depends on the completed
accumulation. Applying it pairwise would let bound arrival order decide acceptance, so the model
applies it in `funShapes` and Rust in `coalesce_compact_go`, after every merge.
`undetermined_kinds_join_without_deciding_the_domain_rule` pins this behavior.

The principal representation laws are:

| Result | Scope and hypotheses |
|---|---|
| `equiv_refl`, `equiv_symm`, `equiv_trans` | Equivalence of compact representations. |
| `merge_comm`, `merge_assoc` | Either polarity; no well-formedness premise. |
| `merge_idem` | The operand is `wellFormed`. |
| `merge_congr_left`, `merge_congr_right` | Equivalent operands give equivalent results. |
| `foldMerge_perm` | A fixed seed and permuted remaining contributions. |
| `foldMerge_dup` | The duplicated contribution is `wellFormed`. |
| `merge_is_least_absorber`, `least_absorber_unique` | Both operands are `wellFormed`; leastness and uniqueness use `absorbedBy`, not `Subtyping`. |

The record slot carries a tuple width beside its keys, mirroring Rust's `TupleWidth`
([Tuple width](../src/ccl/design/type-inference.md#tuple-width)). `TupleWidth.merge` mirrors
`TupleWidth::merge` at both polarities, and `mergeWidth` lifts it with an absent width as the
identity. Its commutativity, associativity and idempotence laws are exact equalities
(`TupleWidth.merge_comm`, `TupleWidth.merge_assoc`, `TupleWidth.merge_idem`), so the record slot's
laws carry over with no width hypothesis. The model's `conflict` carries no payload; Rust's keeps
the two widths that met, for its diagnostic only.

`equiv` compares atoms by membership, maps by key lookup and recursive payload equivalence, the
tuple width by equality, and function slots componentwise. It compares refinement sets by
`refinementsEquiv`. At a position holding an atom of the `Int` chain, two sets are equivalent when
they agree under every coherent reading of the comparison atoms at an integer (`boundEquiv`) and are
empty together; elsewhere they are equivalent under every coherent assignment (`coherentEquiv`).
Rust's join leaves out a disjunct no value satisfies and a bound another bound implies, so its
spelling equals the model's join only up to that equivalence. The slot is not compared
where an atom of the chain meets other content (`chainBesideOther`), because coalesce refuses that
position whatever its slot holds. `wellFormed` requires unique map keys, recursively well-formed
children, no conflicting function kind, and a present refinement slot at every content-bearing
position. It places no condition on the tuple width.

An absent refinement slot means no contribution and is the merge identity. A present set is the
conjunction of its predicates. At positive polarity two sets join by disjunction (`joinSets`), so a
value of either side satisfies the result, and a join with the empty set, which every value
satisfies, is empty. At negative polarity the sets unite. Merging with the absent slot retains the
other contribution.
The empty compact position is an identity at either polarity
(`merge_cempty_left` and `merge_cempty_right`).

A position names a shape (`namesShape`) when it carries an atom or a record, variant or function
slot. Rust's `CompactType::shapes` also counts the history, dependent-tuple, family and nominal
slots, which the model does not carry. At positive polarity, a side naming no shape contributes no
refinements beside a side that names one (`contributed`, mirroring
`CompactType::contributed_refinements`). Coalesce materializes such a position from the shape and
drops the variables of the side naming none. `mergeSlot` merges the two contributions. A merged
position names a shape exactly when an operand does (`namesShape_merge`).

At positive polarity, a side whose widest atom of the `Int` chain is a range `0..𝑛` below the other
side's widest joins under the range's bound: its set gains `__elem >= 0` and `__elem < 𝑛`
(`widenSlot`, mirroring `PendingJoin::mint` and `range_bound` in `compact.rs`). The merged atoms
settle to the chain's widest, and the side's refinements describe only its own values, which the
bound keeps apart from the rest of the wider base. A side ranks by its widest chain atom
(`widestRank`), and ranks merge by taking the wider (`ChainRank.omax`). `mergeSlot_assoc` gives the
refinement slot's half of `merge_assoc` wherever the merged position holds no chain atom beside
other content. At such a position `equiv` leaves the slot uncompared, so `merge_assoc` holds with no
premise.

### Cross-polarity laws require a semantic interpretation

The module proves laws for each fixed-polarity merge. It does not prove cross-polarity absorption
or distributivity by treating `CompactTy` as one lattice carrier.

The intended polar interpretation reads contributions as alternatives at positive polarity and
requirements at negative polarity. Using the same compact syntax at opposite polarities therefore
does not establish that it denotes the same type. A semantic lattice account would need a common
carrier and an interpretation connecting both operations to it.

The materialization theorems below state the available relationship with `Subtyping`.

### The lattice is a semantic statement

`absorbedBy pol a b` means `equiv (merge pol a b) b = true`. This is an order induced by
one representation operation. Leastness in that order does not establish that every semantic
type join has a representable `Ty` or that coalescing computes every such join.

`coalesce` is a total Lean function whose result distinguishes a type, an unresolved position
and an error. As a function from compact positions to successful types, it is partial.
For example, multiple atom contributions have no untagged union constructor in `Ty`.
An error is an outcome of the implemented model, not a theorem that a unique semantic join
exists but lacks syntax.

A full lattice semantics and a justification of `simplify_type`'s absorption/co-occurrence
rewrites remain outside the proved model. A previous corpus check found the pass observationally
inert: disabling it failed only its own unit tests in `simplify_type.rs`.

### Why the model carries `CompactTy` at all

The merge differential needs the operation's input and output representation, not only
materialized types. Fixed-polarity permutation and duplication laws are also representation
properties. Agreement after materialization alone would not prove those laws.

The comparison boundary matters. Rust carries inference-variable sets, kinding constraints,
history and nominal slots, function names, sum binders and a width conflict's two widths, which
this `CompactTy` does not model. The encoder also maps Rust's `Plain` and `Data` kinds to the
model's `data`. Model equivalence is therefore not equality of complete Rust `CompactType` values.

The data-domain test differs in where it reads the domains: Rust reads two operands' domains before
they merge, and the model reads the merged domain. That gap is specified under
[The function slot keeps its operands](#the-function-slot-keeps-its-operands).

## Materialization: the merge is a bound, and the least one

`CclFormal/Coalesce.lean` materializes compact slots into `Ty`. Its result has three forms:

| Result | Meaning in the model |
|---|---|
| `ok (some t)` | A concrete type was produced. |
| `ok none` | A component remains unresolved; no modeled type is available. |
| `error e` | The modeled materializer rejected the position. |

An unresolved result need not be an entirely empty position. A function or product with an
unresolved child also remains unresolved. The Rust comparison records this
category rather than an inference-variable identity or its attached predicates.

Each occupied shape contributes an entry to `combine`, even when that entry is unresolved.
No entries produce `ok none`; one entry is returned with refinements attached; multiple entries
produce `incompatible`. Error propagation from the shape helpers occurs before this combination.

The atom slot contributes one entry per distinct atom, after `absorbUIntRanges`, which mirrors
`absorb_uint_ranges` in `coalesce.rs`. Where `Int` meets a range, a positive position drops the
ranges and a negative one drops `Int`, so the join is `Int` and the meet is the range. Two ranges
stay two entries. `atomShapes_singleton` states what a single surviving entry means: it is one of
the position's atoms, and every atom there is below it at a positive position or above it at a
negative one.

The slot rules are:

- A record slot with no fields is incompatible, not unit. Index keys materialize the tuple the
  width names, in index order: closed at `exactly`, open at `atLeast`. A conflicted width is
  incompatible. Index keys that are not the positions `0..𝑛` the width lists, or that carry no
  width, give `malformedTuple`; `materialize_record` asserts both away, so no Rust outcome
  agrees with it. Name keys materialize a record and ignore the width. Mixed index/name keys
  give `partialRecord` before payload traversal. Otherwise payload errors propagate before the
  width is read.
- Variant payloads materialize recursively. An empty closed variant is distinct from an
  empty record slot.
- A function slot materializes its operands as one function
  ([The function slot keeps its operands](#the-function-slot-keeps-its-operands)). Its merged
  codomain materializes first. `conflict` then gives `conflictedSlot`. A `data` function whose
  merged domain holds several distinct bare atoms gives `domainJoin`. Otherwise the merged domain
  materializes at opposite polarity; both children must resolve to produce a function type. An
  `unknown` kind uses the compute default.

Termination uses a lexicographic measure: `(depth t, 1)` for `coalesce` and `(depth t, 0)`
for the shape helpers. Calls from `coalesce` to a helper keep the position and decrease the
second component; recursive child calls decrease depth. A slot's merged domain and merged
codomain are each shallower than the slot (`depth_opsDomain_lt`, `depth_opsCodomain_lt`).

Unit is a base type, not the result of width-subtyping a product down to zero fields; see
[The empty product is unit](../docs/chl-spec.md#66-the-empty-product-is-unit).

### Bound and leastness hypotheses

`merge_is_a_bound` in `MaterializedMergeIsABound.lean` requires:

1. `concreteAt pol a` and `concreteAt pol b`.
2. `concreteAt pol (merge pol a b)`.
3. `DataAgree pol a (merge pol a b)` and `DataAgree pol b (merge pol a b)`.

`concreteAt pol` is `wellFormed && kindResolvedAt pol`. The second condition requires every
function kind to be `data` or `compute`, and each slot's merged domain and codomain to be concrete
at the polarities coalesce reads them at. Defaulting an unknown operand before merging can disagree
with a kind resolved by another contribution.

`DataAgree` recursively checks shared fields and function components. When the left function
kind is `data`, its merged domain must be `equiv` to the right one's, at either polarity.
Domain recursion checks both directions, and codomain recursion retains the current polarity.
This is a structural sufficient hypothesis used by the proof, not a proved equivalence with
existence of a subtype bound.

The theorem concludes `MergeIsBoundAt`. When both operands and their merge materialize,
the positive result is above both operand types and the negative result is below both.
If any of the three does not materialize, that Boolean statement is true without asserting
a subtype relation. The theorem does not prove successful materialization. Its edges are decided
with the free theory's answers, and `merge_is_a_bound_in` states the same bound in every theory.

`merge_is_least_type` in `MaterializedMergeIsTheLeastBound.lean` has different hypotheses:
concrete operands, a well-formed candidate type `u`, successful materialization of both operands
and the merge, and the two subtype bounds involving `u`, judged in any context. Two more are
semantic: `u`'s refinements read only its own paths, at its root and at every frame (`OwnReads`).
The merge is exact at its root and at every frame it reaches, carries its codomains at every
position it reaches, and joins only frame-free parts of products (`MergeExact`). It does not require
`DataAgree` or a concrete merged position. It proves that `u` also bounds the materialized result.
That conditional leastness statement alone does not assert that the result bounds its operands.

The theorem holds in every theory and every context. Exactness is read in every context: at a
negative merge it is `MeetExact`, where every value of both operands is a value of the meet. At a
positive merge it is `JoinCovers`, where every value of the join reads, at the join's paths and its
binders, as a value of an operand. A value in a context is a value at the root of the reread point
(`inTypeIn_iff_holds`), so a fact about every value at the root holds in every context.
`MergeIsExact.lean` proves the negative half for every merge of well-formed operands (`meetAt`). The
positive half holds at atoms and at the refinement slots of variants and functions for every merge
(`joinCovers_root`).

At a positive product merge, `MergeExact` asks that the parts both operands carry hold no function
or variant (`JoinsFrameFree`). A frame inside a part is judged with the product's root in its
context, so a bound above an operand can tie the frame to the operand's root. The join's rows read
only paths, so they cannot keep that tie. `(Int@0, Int ⇒ Int@0)` and `(Int@1, Int ⇒ Int@1)` are
each below `(a : Int) × (Int ⇒ {Int | __elem == a})`. Their join holds `1` beside a function
answering `0`, so it is not below that bound. A part with no frame relates by the leaf and product
rules alone, which read no context, so its bound holds at the join's root unchanged
(`StructurallyBelow.reframe`). A negative merge needs no such condition: a value of the meet is a
value of each operand.

A positive merge keeps the wider of two leaves (`absorbUIntRanges`) and joins the refinement sets
over it, a narrower range's set under the range's bound. `{Int | 𝑝}` and `{0..3 | 𝑞}` merge to
`{Int | 𝑝 ∨ (𝑞 ∧ 0 ≤ __elem ∧ __elem < 3)}`. At a point holding an `Int` where the bound holds, the
theory's comparisons put the point in the range (`Theory.allHold_rangeBound_iff`). So every point
of the join is a point of one operand's type (`joinAt_atoms`). Joined without the bound,
`{0..0 | 𝑝}` and `{0..5 | 𝑞}` would merge to `{0..5 | 𝑝 ∨ 𝑞}`, which is not below `{0..5 | 𝑞}`
although both operands are; a `#guard` checks that the widened merge is.

A positive product merge keeps the fields both operands carry and each side's rows restricted to
them. A value of the join that satisfies one side's restricted rows is a value of that side once
the fields the join drops hold values the side allows (`Extends`). A theory need not offer
such values
([Dropping a field drops what reads it](../docs/chl-spec.md#dropping-a-field-drops-what-reads-it)).
`Extends` is stated in each context, since the value of the side it names must read the context's
binders as the join's value does. Three corollaries state leastness under a hypothesis at each
positive product merge the merge reaches, beside `JoinsFrameFree`:

| Theorem | Hypothesis at each positive product merge |
|---|---|
| `merge_is_least_type_of_extends` | Each side extends from the join (`Extends`). |
| `merge_is_least_type_of_keeps` | Each side's rows are faithful, and the join keeps every path of each side. |
| `merge_is_least_type_of_local` | The theory is local (`Theory.Local`). Each side's rows are faithful, no conjunct of a row reads both a kept and a dropped path, and each row's dropped conjuncts, read in each context, are satisfiable (`SideLocal`). |

A side's rows are faithful (`RowsFaithful`) where a point of the side's primitive kinds that
satisfies them is a value of the side. `rowsFaithfulCheck` decides a sufficient condition in every
theory. A theory is local where, for any two points that read every atom reading no path alike,
some point reads the kept paths as the first and the other paths as the second. The free theory is
local (`free_local`).

The induction `bounds_merge` varies the bound's side independently of merge polarity:

| Merge polarity | `u` above both operands | `u` below both operands |
|---|---|---|
| Positive | `u` is above the result: join leastness. | `u` is below the result. |
| Negative | `u` is above the result. | `u` is below the result: meet greatestness. |

The off-diagonal cases support function domains, where polarity and subtype direction reverse
and data-function domains require both directions. The proof reasons about materialized types
rather than assuming that `Subtyping` reflects into `absorbedBy`.

Tuple widths leave both statements unchanged. Two closed tuples of different widths conflict at
either polarity, so their merge does not materialize and neither theorem says anything of it.
Where a tuple merge materializes, the bound proof reads how the widths relate off absorption
(`widthBelow_of_absorbed`), and the leastness proof reads the operands' widths off a closed
merged width (`TupleWidth.merge_eq_exactly`) and off a closed bound (`ClosedBelow`).

### Rust absorption checks

`CompactType::is_below(a, b)` tests whether the positive merge of `a` and `b` is `equiv` to `b`.
At a function slot the merge appends `a`'s operands to `b`'s, and `equiv` asks that each operand of
one slot be `equiv` to an operand of the other. `is_below` therefore holds there only where each of
`a`'s operands is one of `b`'s, not wherever `a`'s function is a subtype of `b`'s.
Its debug assertion requires both operands to satisfy `denotes_a_type`. That predicate checks
shape compatibility; it permits unresolved function kinds and does not establish the recursive
data-domain agreement required by the [bound theorem](#bound-and-leastness-hypotheses).

The `Enumerated`/`SubtypesOf` kind meet retains candidates that pass this test.
`relate_params_by_bounds` also uses it: at a negative position, it retains a parameter alone
when a nonrecursive compacted bound passes the test against the other contributions.
Both callers check `denotes_a_type`. Neither separately establishes the theorem's kind-resolution
and domain-agreement hypotheses. Their use of absorption as subtyping requires an additional
soundness argument covering Rust's represented fields.

`data_domains_disagree` compares refinements, atoms and immediate record keys after excluding
domains that only name a variable or witness. It does not recurse into record field types.
A false result therefore does not establish recursive domain agreement. An incorrect positive
answer from `is_below` can retain a candidate outside a kind bound or discard a parameter's
incompatible companion constraint.

### The function slot keeps its operands

A function slot keeps each function merged into it as an operand, a domain and a codomain. The
model holds the operands as the tree of merges that met them (`MergeTree`, `Merge.lean`). Rust holds
them as a list in merge order and skips an operand equal to one it holds (`FunOperands`, in
`compact.rs`). A slot materializes as one function (`funShapes`):

- The domain is the operands' domains merged at the domain's polarity (`opsDomain`).
- At a positive slot, and at a `data` slot, the codomain is the operands' codomains merged.
- At a negative `compute` slot, each operand's codomain is conditioned on its own domain's binder
  facts (`conditionedOperand`), and the conditioned codomains meet (`opsCodomain`). The
  materialized meet is read under the merged domain's binder facts (`codomainUnder`).

[A function slot keeps its operands](../src/ccl/design/type-inference.md#a-function-slot-keeps-its-operands)
states the Rust materialization, which follows the same rule, and gives an example where the
unconditioned meet holds no value.

The reading under the merged domain's facts changes no value where the binder lies in that domain:
the type and its reading are each a subtype of the other (`subtyping_underFacts`, in
`UnderFactsIsEquivalent.lean`). The bound proof removes the reading with that equivalence.

Leastness needs one more hypothesis at a negative `compute` merge. Each side's codomain is judged
under the side's domain, and the merged codomain under the merged domain, the join of the two.
`CarriesAt` asks that a bound below a side's codomain under the side's domain remain one under the
merged domain (`Carries`). `MergeExact` asks it at every position the merge reaches
(`CarriesThrough`). `carriesThrough_of_codomainsCarry` (`MergeIsExact.lean`) proves it where each
side satisfies `SideCarries` at every such position: no operand's codomain holds a function or a
variant, and a point of the merged domain where an operand's domain description holds lies in the
side's domain.

The model and Rust differ in the data-domain test. Rust asks `data_domains_disagree` of the
domains merged so far and each next operand's domain, before they merge, and reports the first
disagreeing pair as a `DomainJoinConflict`. The model asks `denotesSeveralDomains` of the merged
domain, which sees several distinct atoms only where nothing else, a refinement included, sits
beside them, as Rust's `denoted_domains` reads a merged domain. Merging two domains that differ in
their record keys or refinements erases the difference the Rust test reads. A generated sample with
no reported differences does not establish agreement on these cases.

A one-off measurement recorded on 2026-08-28 instrumented negative-position data-domain merges
in `CompactFun::merge`. It counted 473 merges over the integration corpus and 48 over four
programs intended to force disagreement; all operand domains agreed apart from variable sets.
The four programs read a parameter raw and filtered, used one parameter under two different
filters, read a source raw and filtered, and filtered an already filtered binding.
This is reachability evidence from that corpus, not a standing assertion or a proof that the
`Enumerated`/`SubtypesOf` kind meet cannot reach disagreeing data domains.

### Checked samples and their limits

`MaterializedMergeIsABound.lean` contains executable `#guard` assertions for:

- 3,200 well-formed cases and 2,312 concrete cases.
- 2,108 concrete cases satisfying the bound theorem's additional hypotheses.
- No failures among those 2,108 cases.
- Eight unguarded bound failures and four monotonicity failures among the concrete cases.
- No failures of `MergeIsBoundGuarded` on that finite sample.

`MergeIsBoundGuarded` searches the finite `pool` for a candidate bound. It does not quantify
over every `Ty`. Its passing sample is not a general bound-existence theorem or a proof that
every Rust-produced compact value meets the required hypotheses.

`coalesce_wellFormed` proves well-formedness of a successfully materialized well-formed position,
and `pool_wellFormed` applies it to the candidate pool. The sample's leastness line is a `#guard`
in `MaterializedMergeIsTheLeastBound.lean`, not a theorem. The leastness corollaries' hypotheses
quantify over every frame a merge reaches and over the theory's points, and the model has no
procedure that decides them for a given pair. These proofs remain statements about the modeled
fragment.

## The differential oracles

[The README](README.md#the-differential-oracles) owns the operation table, run commands and
replay instructions. [The harness](../tests/differential_oracle.rs) uses the seeded generator in
[`tests/type_gen/mod.rs`](../tests/type_gen/mod.rs). The `test-helpers` feature exposes the compact
operations needed by this integration target.

The compared fragment is bounded by the encoders, not just by whether Rust accepts a type:

- `ty_json` encodes closed variant arm sets and functions without sum binders. It has no
  representation for inference unknowns, histories, channel domains or witness references. It
  raises a plain tuple's position 𝑘 by 𝑘 into the model's telescope coordinates, and it refuses a
  tuple holding a cast target that reads an earlier position ([Binder contexts](#binder-contexts)).
- `cty_json` omits inference-variable identity, the Pi binder name, variant openness and
  diagnostic domain-conflict and width-conflict payloads. It rejects a history slot, a function
  with binders, a sum-kind pin, and unsupported atoms or predicates. Rust and the model keep a
  tuple's positions, plain or dependent, in `rec` in telescope coordinates, rows included, so
  `cty_json` writes them as they are.
- `KindPin::Data` and `KindPin::Plain` both encode as the model's data kind. Their distinction
  is therefore not checked by that comparison. The active
  `bug_plain_and_data_pins_have_the_same_wire_encoding` test pins this missing distinction.
- `gen_ty` builds no open tuple, since it stands for a value's type. The subtype and merge
  generators reopen some generated tuples (`open_some_tuples`, and the tuple arm of `gen_pair`)
  so every tuple arm of `constrain_go` and every width merge is reached.
- `gen_dep_pair` draws two tuples, each stating one relation between two positions in a dependent
  tuple's component, at a plain tuple's root, or not at all. The subtype driver relates the two.
  The merge and coalesce drivers fold the two as bounds (`gen_bounds`), with some plain tuples
  reopened, so a join keeps which positions came from one side, and a dependent tuple joined with
  a shorter open one materializes as an open tuple whose position reads an earlier one. Rust
  refuses that tuple (`OpenDependentTuple`), and the oracle accepts the refusal exactly where the
  model's type holds one (`holdsOpenDependentTuple`, `Coalesce.lean`).
- `gen_ty` refines a leaf only under a Pi binder. `gen_bound` also draws refined `Int` and range
  bounds, the operands a positive merge widens (`PendingJoin::mint`).
- `gen_path_pair` compares the leaf at its chosen path only where that leaf is an `Int` or a range,
  and makes any other chosen leaf an `Int`. Inference refuses an ordering comparison of a
  non-integer with an integer (`Orderable`), so no program states one. Rust's solver encodes such
  a comparison as an opaque atom (`abstraction`) and relates no two of them, while every point of
  the model assigns them coherently.
- The subtype generator excludes duplicate record/variant keys, which violate
  `Ty.WellFormed`. The model's find-first field rules and Rust's equality shortcut must not be
  assumed equivalent for duplicate-keyed inputs.
- The predicate wire carries element/free/Pi references, literals, operations, projections,
  application, predicate-local lambdas and cast-domain refinements. Expression nodes without a
  corresponding predicate constructor, such as let-bindings and aggregates, are outside it.
- `pred_json` spells `BoolLogic(And)` and `BoolLogic(Or)` as the model's connectives `and` and
  `or`, the two Rust's structural entailment reads (`clauses_of`). It spells the operations
  the model evaluates as `Predicate.evalRead` does: the six unrefined comparisons, `Add`, `Sub`,
  `Mul`, `Not` and `Neg`. Of these, `lt`, `ge` and `gt` are the comparisons the model reads at an
  integer and builds a widened range's bound from, and `eq` is the one the model reads an atom
  `__elem == 𝑙` from. Every other operation is an atom on both sides, compared by its `Debug`
  spelling, so each `^` sibling is an atom of its own.
- The merge driver compares the Rust's merged bound with the model's by `equiv`, and compares the
  refinement slots `equiv` leaves uncompared by `slotsAgree` in `Main.lean`.
- The subtype and membership drivers record each entailment question `constrain_refined` asks the
  SMT solver, with the answer (`Solver::record_entailments`), and send the table with the case.
  The model's checker asks its theory through it (`recordedAsk`), so the comparison holds the
  solver's answers fixed and checks where each side asks and what it does with the answer. A
  question carries the context its edge is judged in (`AskedBinder`): the function binder of each
  codomain around it at the right side's domain, the root of each product edge whose parts hold
  it, and each earlier position of a tuple. The driver writes the context and the question in the
  model's numbering ([Binder contexts](#binder-contexts)): the Rust numbers a reference by the
  function binders it crosses, and the model also counts each earlier position. A question is
  looked up by its context, its type with refinements erased, and its two sets read as sets. A
  verdict that turns on a question the solver was not asked is an error. A question with no
  encoding or an `unknown` answer is refused, as the edge reads it; a failed exchange with the
  solver panics the driver.
- The base arm refuses an unrefined `Int`, or a range wider than the right side's, below a range
  without asking the solver. The model's checker asks whether the context entails the range's
  bound, so the drivers record the refusal as the solver's answer to that question.
- One oracle run checks all its answers together (`RunTable`). A refusal of what the free theory
  entails in the context the solver declares is an error. The solver declares the binders a
  question reads and those their types read, each with its type's facts, and no other
  (`ScopeEnv`), so the free theory reads every other entry at its type's shape
  (`Asked.declaredContext`). A proof beside a refusal of a question that asks at most as much in
  the same context is an error too (`Asked.within`): every theory's answers share both facts. The
  second compares questions about types of one shape (`Ty.shape`) only. A theory reads a type
  through its leaves alone, so every point is in `()`, while the solver reads `()` as one value,
  equal to any name typed beside it. Each proof is checked against the theory of evaluation.
  `searchRefutation` tries points in the question's context that give each leaf the theory reads,
  the binders' leaves included, a literal in it, from a few small `Int`s, the predicates' own
  literals and their neighbours. A point that refutes the proof is an error. A point refutes only
  where a demanded predicate evaluates to `false`, every `eq` and `ne` compares literals of one
  type and every `not` negates a `Bool` (`Predicate.typedAt`), since the solver reasons about no
  other point. A search that finds no refutation proves nothing.
- The solver proves almost no entailment between `gen_pred`'s predicates, so the subtype
  generator also refines `Int` and range bases by comparisons of the element with small literals
  (`int_pred`), whose entailments the solver decides.

All five drivers panic when a generated case unexpectedly falls outside their wire schema.
The generators target the modeled fragment; encoding failures are not omitted from comparisons.
The drivers check the number of returned verdicts as well as their agreement.

The documentation-reference checker scans Markdown and Rust, not Lean comments. Markdown
citations in Lean therefore require manual review when a heading changes. The Lake configuration
does not promote every warning to an error; proof elaboration, executable assertions and the
named axiom checks are separate from warning cleanliness.

## Roadmap

The following extensions are proposals, not coverage supplied by the current proofs or oracles.

### The typing oracle

Generate small CHL programs, encode Rust's typed AST, and check admissibility of the inferred root
type with the Lean typing judgment. This requires a term wire format and an explicit agreement
on the supported fragment. It would compare typing results, not require both systems to choose
the same type.

### The solver model

Represent constraint processing as state over variables and their bound lists, initially with
fuel. The intended proof obligations are:

- Bound-recording soundness and admissibility of the final inferred type.
- Termination, replacing fuel with a well-founded measure that accounts for the seen-cache
  and fresh variables introduced by extrusion.
- Scope preservation, including levels, extrusion and escaping references.

Termination is the priority of the three: it is the property with live field bugs, and a hanging
build in this repo is, as a working rule, solver non-termination.

### Σ types and `FunKind` inference

The current kind definitions and `SigmaBelow` predicate do not put dependent sums into `Ty`
or sum binders into `CompactTy`. Extending the grammar and wire format would require modeling
binder correspondence, witness scope, candidate-kind constraints and their materialization.
The current kind-merge differential is not a substitute for that extension.

The relevant Rust contracts are owned by
[What checks each premise](../src/ccl/design/type-inference.md#what-checks-each-premise) and
[Data vs compute functions](../src/ccl/design/type-inference.md#46-data-vs-compute-functions).
A formal extension must preserve their distinction between a term introducing a sum and
subtyping an existing sum. A domain disagreement must not silently acquire a sum merely because
a merge needs a representable result.

Unresolved funkind variables also require a model of pinning and final defaulting. Adding sums or
funkind variables does not by itself discharge `DataAgree` or supply a proof of semantic joins.

### Histories: the mutability semantic model

A history model can be developed independently of the solver-state model. Its proposed subject
is semantic equivalence between surface mutation and the emitted `letrec`/`transact` recurrence,
not admission of every pipeline transient into the concrete typing grammar.

The reference contracts are
[The model: histories and causal recursion](../src/ccl/design/mutability.md#the-model-histories-and-causal-recursion)
and [Semantics](../src/ccl/design/mutability.md#semantics).
The model would distinguish overwrite's last-write-wins and off-path carry-forward behavior
from append's accumulation law, and a transaction's snapshot reads from terminal reads.
`History`, `ChanDom`, `Hole` and `Infer` remain outside the current concrete typing grammar.
