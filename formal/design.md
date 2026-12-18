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

The implemented oracles compare subtyping, polar merge, kind membership, kind merge, finite
kind queries, dense-range containment, witness comparison, dependent witness membership,
scheme transformation and coalescing.
They compare each operation's verdict or result using its wire representation and model
equivalence, rather than comparing complete inference runs.
[The differential oracles](#the-differential-oracles) describes their inputs and exclusions.

## What is pinned today, and what is not

| Solver component | Model and differential coverage | Proof coverage |
| --- | --- | --- |
| `constrain_subtype` | `Subtyping` / `subtypeCheck`; generated pairs in the modeled concrete fragment. | Reflexivity and transitivity for well-formed types; checker soundness and completeness. |
| The Σ subtyping premise | `SigmaBelow` relates a candidate list, element types and a kind. No differential of the full Σ rule. | `sigma_below_iff_elementwise` and `swapped_premise_is_unsound` specify the kind-premise direction. Binder correspondence and sums nested in types are not modeled. |
| `CompactType::merge` | `CompactTy.merge`, including the tuple width; each generated fold step is compared. | Commutativity, idempotence, associativity and congruence; leastness and uniqueness for the induced absorption order. |
| `admits_resolved` | `admitsCheck`; generated concrete types and kinds. | `admitsCheck_iff_admits` decides membership. |
| `CompactTypeKind::merge` | Membership of the Rust result versus union or intersection membership on concrete probes at each materialized fold step. | `TypeKind.union_is_least_upper_bound` and `TypeKind.intersection_is_greatest_lower_bound` over semantic containment. |
| `contains_resolved` and the common comparison type | The source has a finite cover. The oracle checks each admitted member and derives the comparison type from those members. | `TypeKind.finiteContainment_iff` and `TypeKind.finiteComparisonType_iff` decide the semantic judgments on the cover. |
| Containment of a source of bounds | The source combines `SubtypesOf`, `LosslessSubtypesOf` and `LosslessSupertypesOf`, so it has no finite cover or range test. For each containment Rust accepts, the oracle checks that the target admits every concrete probe the source admits. | None for the solver's rules for such a source: the joint bound and least member, the shapes the bounds fix, and exclusion by an upper bound or by composing lossless edges. |
| Dense-range kind containment | A dense-range guard restricts the source. The oracle tests representative lengths, including integer-width boundaries in the Rust sample. | `TypeKind.rangeContainment_iff` proves that the verdict holds over every length in the modeled source. |
| Equality of candidates with Σ binders | A separate wire fragment carries pairs, references and Σ binders with concrete classifiers. | `witnessComparison_iff` decides lexical correspondence in that grammar. |
| Scoped kind judgments | `scopedAdmits` compares Rust with membership over every assignment admitted by a dependent scope with a finite cover at each step. | Respectful substitution preserves membership and containment for arbitrary modeled classifiers. `ClassifierScope.finiteAdmission_iff` connects the executable test to membership. |
| Scheme instantiation and requantification | `scopedScheme` compares bodies and dependent classifiers up to parameter names. | Admissible arguments induce respectful substitutions. Requantification retains transitive dependencies and preserves universal kind judgments when all retained assignments extend. |
| `coalesce_compact` | `coalesce`; generated compact bounds are materialized and compared. | Total result computation, well-formedness of successful results, and the conditional bound/leastness results described under [Materialization](#materialization-the-merge-is-a-bound-and-the-least-one). |
| Term typing | `Term` / `HasTy`; no Rust term-typing differential yet. | Progress, preservation and refinement soundness for the pure-core fragment below. |
| Bound recording, sweeping, `extrude`, traits and `simplify_type` | Outside the model and differential tests. | None here. |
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
subtype relation observes predicate membership rather than list order.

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

A tuple's width is part of its type
([Tuple width](../src/ccl/design/type-inference.md#tuple-width)). The `tuple` rule relates two
closed tuples of equal width, `tupleOpen` a closed tuple below an open one listing at most its
positions, and `openTuple` two open tuples the same way. No rule puts an open tuple below a closed
one.

A range is below every range that includes it (`uintRange`) and below `UInt` (`uintRangeUInt`),
mirroring `constrain_go`'s `(UIntRange(a), UIntRange(b)) if a <= b` and `(UIntRange(_), Base(UInt))`
arms. A data domain stays invariant because the function edge relates two data domains in both
directions. A refined `UInt` or wider range below a range is decided by the solver in the Rust
(`smt_sub_at`), and the model, which has no solver, rejects it as a refinement deficit.
`absorbUIntRanges` mirrors coalesce's `absorb_uint_ranges`: where `UInt` and ranges meet at a
position, a join keeps the greatest and a meet the least.

A membership in a subtype-bound kind invokes the Rust refinement solver. The membership
generator removes literal true predicates from its subtype-bound cases, whose entailment
requires no syntactic predicate in the supplied type. Enumerated membership retains them
because it compares predicate identity.

The relation differs from the Rust implementation in three recorded ways: it has no trivial-equality
shortcut, compares closed function codomains without binder correspondence, and has no
partition-collapse arm. The module documentation states these boundaries. In particular, omitting
the equality shortcut exposes the need for unique field keys in the reflexivity theorem.

`subtyping_trans` requires `Ty.WellFormed` for all three types and two subtype derivations.
It adds no rename-environment premises. This is a theorem about the modeled grammar; it does not
extend the fragment to inference variables or dependent sums.

## Terms, typing, and safety

[`Term.lean`](CclFormal/Term.lean) defines literals, indexed variables, lambdas, application,
let-bindings, tuples/projections, tagged variants/cases and refinement casts. It defines values,
capture-free substitution, call-by-value stepping, a filter-blocked judgment and `HasTy`.

`Ty.TermFragment` restricts all refinement predicates to `Predicate.elemOnly`. Such predicates
can use the refined element but not free names, enclosing Pi binders, predicate-local lambdas or
embedded casts. `HasTy` enforces this restriction where a typing rule selects a type.

[`WellTypedTermsAreSafe.lean`](CclFormal/WellTypedTermsAreSafe.lean) proves:

- `progress`: a closed well-typed term is a value, takes a step, or is filter-blocked.
- `preservation`: a step preserves typing when the context's types are in the term fragment.
- `refinement_soundness`: if a closed refined term evaluates to a value, its predicates hold on
  that value. This does not assert that evaluation terminates or that a filter never blocks.

Composition, record terms, wildcard case arms and dependent term refinements remain outside this
calculus. `case_binder_sound` covers tagged arms, not wildcards. Extending it to wildcard payloads
requires checking the payload-binding rule; the existing tag-arm result provides no such coverage.

## The polar merge

`CclFormal/Merge.lean` defines a compact representation and a polarity-indexed merge.
It models selected fields of Rust's `CompactType`, not the complete solver state.
A function slot is `(KindMerge, CompactTy, CompactTy)`: kind, one domain and one codomain.
There is no list or optional domain inside that slot.

The domain merges at `!pol` and the codomain at `pol`. Kind accumulation uses `joinKind`:
`unknown` is its identity, `data` and `compute` are incomparable, and `conflict` absorbs
either. The model's domain merge does not select a rule from the intermediate kind.
The kind's domain rule depends on the completed accumulation. Applying it pairwise would let
bound arrival order decide acceptance, so Rust defers it to `coalesce_compact_go`.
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

`equiv` compares atoms and refinements by membership, maps by key lookup and recursive payload
equivalence, the tuple width by equality, and function slots componentwise. `wellFormed`
requires unique map keys, recursively well-formed children, no conflicting function kind, and a
present refinement slot at every content-bearing position. It places no condition on the tuple
width.

An absent refinement slot means no contribution and is the merge identity. A present empty
set means a value with no predicates. At positive polarity, intersecting with that set removes
predicates; merging with the absent slot retains the other contribution.
The empty compact position is an identity at either polarity
(`merge_cempty_left` and `merge_cempty_right`).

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
history and nominal slots, function names, sum binders, `domains_disagree`, a `combined`
diagnostic snapshot and a width conflict's two widths, which this `CompactTy` does not model.
The encoder also maps Rust's `Plain` and `Data` kinds to the model's `data`. Model equivalence
is therefore not equality of complete Rust `CompactType` values.

The absent domain-disagreement fields are particularly relevant to acceptance: Rust can retain
evidence about the two pre-merge domains that is no longer recoverable from the merged domain.
That gap is specified under [The fn slot holds one domain](#the-fn-slot-holds-one-domain).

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
`absorb_uint_ranges` in `coalesce.rs`. Where `UInt` meets a range, a positive position drops the
ranges and a negative one drops `UInt`, so the join is `UInt` and the meet is the range. Two ranges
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
- A function first materializes its codomain. `conflict` then gives `conflictedSlot`.
  A `data` function whose bare atom domain contains multiple distinct atoms gives `domainJoin`.
  Otherwise its domain materializes at opposite polarity; both children must resolve to
  produce a function type. An `unknown` kind uses the compute default.

Termination uses a lexicographic measure: `(depth t, 1)` for `coalesce` and `(depth t, 0)`
for the shape helpers. Calls from `coalesce` to a helper keep the position and decrease the
second component; recursive child calls decrease depth. There is no recursive materialization
of a folded list of domain alternatives in the current implementation.

Unit is a base type, not the result of width-subtyping a product down to zero fields; see
[The empty product is unit](../docs/chl-spec.md#66-the-empty-product-is-unit).

### Bound and leastness hypotheses

`merge_is_a_bound` in `MaterializedMergeIsABound.lean` requires:

1. `concrete a` and `concrete b`.
2. `concrete (merge pol a b)`.
3. `DataAgree pol a (merge pol a b)` and `DataAgree pol b (merge pol a b)`.

`concrete` is `wellFormed && kindResolved`. The second condition requires every function kind
to be `data` or `compute`; defaulting an unknown operand before merging can disagree with a
kind resolved by another contribution.

`DataAgree` recursively checks shared fields and function components. When the left function
kind is `data`, its domain must be `equiv` to the right domain, at either polarity.
Domain recursion checks both directions, and codomain recursion retains the current polarity.
This is a structural sufficient hypothesis used by the proof, not a proved equivalence with
existence of a subtype bound.

The theorem concludes `MergeIsBoundAt`. When both operands and their merge materialize,
the positive result is above both operand types and the negative result is below both.
If any of the three does not materialize, that Boolean statement is true without asserting
a subtype relation. The theorem does not prove successful materialization.

`merge_is_least_type` in `MaterializedMergeIsTheLeastBound.lean` has different hypotheses:
concrete operands, a well-formed candidate type `u`, successful materialization of both operands
and the merge, and the two subtype bounds involving `u`. It does not require `DataAgree`
or a concrete merged position. It proves that `u` also bounds the materialized result.
That conditional leastness statement alone does not assert that the result bounds its operands.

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

### The fn slot holds one domain

Both model and Rust function slots contain one compact domain. Rust additionally records
`domains_disagree` and `combined`. `data_domains_disagree` inspects input domains because a
contravariant merge can erase their distinction by combining record keys or refinements.
`coalesce_compact_go` uses the retained evidence to reject a data-domain conflict.

The model has neither field. `funShapes` recognizes the bare-multiple-atom domain case,
but cannot reconstruct every operand-level disagreement from one merged domain.
A generated sample with no reported differences does not establish agreement on these omitted
cases. No domain-list fold, `widest` tie-break, or `Option CompactTy` domain encoding describes
the current model.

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

`coalesce_wellFormed` proves well-formedness of a successfully materialized well-formed position.
`pool_wellFormed` applies it to the candidate pool, and `leastness_failures_eq_nil` derives the
sample's leastness result from `merge_is_least_type` rather than reevaluating a Boolean sample.
These proofs remain statements about the modeled fragment.

## The differential oracles

[The README](README.md#the-differential-oracles) owns the operation table, run commands and
replay instructions. [The harness](../tests/differential_oracle.rs) uses the seeded generator in
[`tests/type_gen/mod.rs`](../tests/type_gen/mod.rs). The `test-helpers` feature exposes the compact
operations needed by this integration target.

Signed branch expansion preserves membership at each candidate type.
`containment_iff_no_counterexample_branch` connects those branches to semantic containment.
The Rust query also needs a decision procedure for each branch. The proofs cover a finite source
and the dense-range fragment. A source of bounds has neither, and its oracle checks only the
containments Rust accepts, at concrete probes. The range oracle samples one length per interval
defined by a bound or a named length. The proof establishes that admission is constant on each
interval.

For a finite witness kind, applying a read to the named candidates gives exactly the domains of
that read. A dependent singleton witness inherits the comparison type of an enclosing witness
whenever its sole candidate is the domain chosen by that witness. The model proves both properties with
concrete `Ty` domains. The active solver graph, live substitutions, SMT answers and runtime
extent conversion require a model of their state and operations.

`ScopedTypeKinds.lean` indexes references by the depth of their lexical scope. Each classifier
reads only its predecessors. A type expression may use a reference, a concrete type, a refinement
with fixed predicates, a pair, a record field, or a function without a term binder. Membership and
containment quantify over every assignment satisfying the scope. Substitution preserves these
judgments whenever it maps satisfying assignments of the result scope to satisfying assignments
of the original scope. This argument allows infinite classifiers such as `Type` and `SubtypesOf`.
A singleton witness read evaluates to the declaration's candidate under every valid assignment.
Filters remain on that read after substitution.

`SchemeInstantiationPreservesKinds.lean` derives this mapping for a mixture of retained
parameters and admissible arguments. `GeneralizationPreservesClassifierDependencies.lean`
proves that selection retains all parameters read by the body and the classifiers it keeps.
Preservation in both directions requires completing each retained assignment to an original
assignment. Inhabited dropped classifiers under every valid preceding assignment suffice.
Dropping an unused empty classifier illustrates the failure of this condition.

The scoped membership driver enumerates finite dependent scopes, including conjunctions with
subtype bounds and filtered reads. The scheme driver compares classifier and body syntax with
lexical indices, exercising transitive dependency retention and reminting through partial
instantiation. The scheme wire carries ordinary type parameters, compound classifiers,
references, concrete domains, refinements, pairs and binder-free functions. It excludes families,
trait requirements and the types held inside predicates.

The compared fragment is bounded by the encoders, not just by whether Rust accepts a type:

- `ty_json` encodes closed variant arm sets and functions without sum binders. It has no
  representation for inference unknowns, histories, channel domains or witness references.
- `cty_json` omits inference-variable identity, the Pi binder name, variant openness and
  diagnostic domain-conflict and width-conflict payloads. It rejects a history slot, a function
  with binders, a sum-kind pin, and unsupported atoms or predicates.
- `KindPin::Data` and `KindPin::Plain` both encode as the model's data kind. Their distinction
  is therefore not checked by that comparison. The active
  `bug_plain_and_data_pins_have_the_same_wire_encoding` test pins this missing distinction.
- `gen_ty` builds no open tuple, since it stands for a value's type. The subtype and merge
  generators reopen some generated tuples (`open_some_tuples`, and the tuple arm of `gen_pair`)
  so every tuple arm of `constrain_go` and every width merge is reached.
- The subtype generator excludes duplicate record/variant keys, which violate
  `Ty.WellFormed`. The model's find-first field rules and Rust's equality shortcut must not be
  assumed equivalent for duplicate-keyed inputs.
- The predicate wire carries element/free/Pi references, literals, operations, projections,
  application, predicate-local lambdas and cast-domain refinements. Expression nodes without a
  corresponding predicate constructor, such as let-bindings and aggregates, are outside it.

The drivers panic when a generated case unexpectedly falls outside their wire schema.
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

For kind queries, a solver-state proof would track each pending membership or containment
premise through substitution, generalization and instantiation. A reported decision would
carry evidence for the branch premises that justify it. Refinement proofs would need a checked
SMT certificate or an explicit assumption about the solver's answer.

Termination is the priority of the three: it is the property with live field bugs, and a hanging
build in this repo is, as a working rule, solver non-termination.

### Σ types and `FunKind` inference

The `WitnessType` fragment defines lexical comparison for sums with concrete classifiers.
Dependent sums in `Ty` would also need kinds that read earlier binders and a subtyping rule
that preserves their scope. Modeling sum binders in `CompactTy` would extend those rules to
kind merge and materialization.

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
