# formal/ — the Lean model of the CCL type system

This directory contains a Lean 4 model, proofs about that model, and an executable oracle used
by Rust differential tests. [The design reference](design.md#what-is-pinned-today-and-what-is-not)
owns the coverage table and theorem qualifications. This README owns build, test and replay
instructions.

## What is stated, and what is proved

The model covers selected concrete types and operations, not the complete inference engine.
It neither infers program types nor checks Rust's inferred term typings yet. The latter is a
[planned oracle](design.md#the-typing-oracle).
[The concrete type grammar](design.md#the-concrete-type-grammar) lists exclusions, including
dependent sums as grammar nodes; `SigmaBelow` instead states a separate rule for their kind premise.

The proof families have distinct scopes:

- Subtyping, term safety, compact merging and materialization are summarized in
  [the coverage table](design.md#what-is-pinned-today-and-what-is-not).
- [`TypeKind.lean`](CclFormal/TypeKind.lean) defines type classifiers, their membership check,
  lossless edges and comparison types. Containment preserves membership.
- [`TypeKindIsALattice.lean`](CclFormal/TypeKindIsALattice.lean) proves that union and intersection
  are the least upper and greatest lower bounds in the containment order.
- The kind query proofs cover signed branch search, exact finite containment and comparison types,
  and dense-range containment over all lengths.
  [Kind queries](CclFormal/KindQueriesAreSound.lean)
  [Dense ranges](CclFormal/RangeKindQueriesAreSound.lean)
- The witness comparison proof covers lexical references, pairs and Σ binders with concrete
  classifiers. [Witness comparison](CclFormal/WitnessComparisonRespectsScope.lean)
- Scoped kind judgments quantify over the assignments admitted by a telescope of classifiers.
  Substitution and admissible scheme instantiation preserve membership and containment.
  Generalization retains transitive classifier dependencies and preserves universal judgments
  when every retained assignment extends to the original scope.
  [Scoped kinds](CclFormal/ScopedTypeKinds.lean)
  [Instantiation](CclFormal/SchemeInstantiationPreservesKinds.lean)
  [Generalization](CclFormal/GeneralizationPreservesClassifierDependencies.lean)

The axiom gate checks named Lean results. Differential tests sample correspondence with Rust.
[`Axioms.lean`](CclFormal/Axioms.lean)

## Record-width subtyping in the model and implementation

Record-width subtyping connects four definitions:

1. Rust's `constrain_go` checks every field demanded by the right-hand record against the
   matching left-hand field.
2. The `record` constructor in [`Subtyping.lean`](CclFormal/Subtyping.lean) states that relation
   using find-first field lookup.
3. [`SubtypeChecker.lean`](CclFormal/SubtypeChecker.lean) computes a verdict.
   [`SubtypeCheckDecidesSubtyping.lean`](CclFormal/SubtypeCheckDecidesSubtyping.lean) proves its
   equivalence to the relation.
4. [The Rust harness](../tests/differential_oracle.rs) sends the encoded pair to the oracle and
   compares that verdict with `constrain_subtype`.

Thus a record with `a: Int` and `b: Bool` is below a record requiring only `a: Int`, but not
conversely. Unique field keys are part of the modeled well-formed fragment; duplicate-key behavior
is not generalized from this example.

A closed tuple's width is part of its type, so the `tuple` constructor relates two closed tuples
of equal width only. An open tuple is above every tuple listing at least its positions
(`tupleOpen`, `openTuple`); see [Tuple width](../src/ccl/design/type-inference.md#tuple-width).

## The differential oracles

[`Main.lean`](Main.lean) reads one JSON object per line and returns one verdict line.
[`CclFormal/Json.lean`](CclFormal/Json.lean) defines the wire codec.

| Operation tag | Compared operation | Oracle response |
| --- | --- | --- |
| `sub` | `constrain_subtype` versus `subtypeCheck` | `true` or `false` |
| `merge` | `CompactType::merge` versus `CompactTy.merge` | `ok` or a mismatch with the model result |
| `mergeKind` | The resulting witness kind versus membership in the operands' union or intersection | `ok` or a mismatch with a witness type |
| `admits` | `admits_resolved` versus `admitsCheck` | `ok` or a mismatch with the model verdict |
| `finiteKind` | Containment and comparison type derivation for a source kind with a finite cover | `ok` or the model verdicts |
| `rangeKind` | Containment of a dense-range source in a classifier with a range test | `ok` or the model verdict |
| `boundKind` | A containment Rust accepts for a source of bounds, versus membership at concrete probes | `ok` or a probe the source admits and the target does not |
| `witnessEq` | Candidate equality for types containing scoped witnesses | `ok` or the model verdict |
| `scopedAdmits` | Witness membership under dependent classifiers with finite covers | `ok` or the model verdict |
| `scopedScheme` | Classifiers and body after Rust generalization or instantiation | `ok` or a description of the mismatch |
| `coalesce` | Materialization versus `CompactTy.coalesce` | `ok` or a mismatch with the model outcome |

Type merge compares with `equiv`. Kind merge compares membership at concrete witness probes.
Coalescing compares successful types, unresolved results and error kinds. The kind-merge oracle
is separate because the compact-type wire has no Σ binder slot.

Coverage is limited by both the generators and encoders.
[The design reference](design.md#the-differential-oracles) owns these exclusions. The drivers
fail on unexpected unencodable cases or steps; a passing run establishes agreement only for the
generated fragment.

## Running it

From the repository root:

```bash
(cd formal && lake build)
./ci.sh formal
```

[`lean-toolchain`](lean-toolchain) pins the Lean version. Lake's default targets build the
`CclFormal` library and `subverdict` executable according to [`lakefile.toml`](lakefile.toml).
The library imports its proofs and axiom checks through [`CclFormal.lean`](CclFormal.lean).
Building checks those declarations and evaluates their `#guard` assertions.

`./ci.sh formal` builds the model and then names the Rust integration target explicitly:

```bash
cargo test --features test-helpers --test differential_oracle -- --nocapture
CAMBRA_DIFF_N=20000 CAMBRA_DIFF_SEED=7 cargo test --features test-helpers --test differential_oracle -- --nocapture
```

`Cargo.toml` sets `test = false` for this target, so a plain `cargo test` does not run it.
The harness expects `formal/.lake/build/bin/subverdict`. Without that binary, the
differentials print skips locally and fail if the `CI` environment variable exists.
The shell gate separately skips a missing `lake` locally and fails when `CI` is nonempty.
Running the Rust target directly does not rebuild a stale oracle; use the full gate after edits.

`CAMBRA_DIFF_SEED` and `CAMBRA_DIFF_N` configure the subtype, merge, membership and
coalescing generators. The default count of 4,000 applies to accepted cases or fold steps.
A complete merge fold can take its step count past that threshold. The finite-kind, range-kind
and scoped witness checks use fixed cases.

### Reading a mismatch

The failure message includes the operation's JSON case and the differing answers. Replay the JSON
object, not the entire diagnostic line, through `formal/.lake/build/bin/subverdict`.
For example, this subtype query asks whether `Int` is below `Bool`:

```bash
echo '{"op":"sub","lhs":{"k":"base","base":"Int"},"rhs":{"k":"base","base":"Bool"}}' \
  | formal/.lake/build/bin/subverdict
```

`CAMBRA_DIFF_DUMP=<path>` appends the subtype driver's generated JSONL cases only.
Opening or writing the dump fails the test with a diagnostic naming the path.
Keep the failing seed and source revision for replay. Unknown operation tags and malformed JSON
produce error verdicts rather than a subtype answer.

## Reading order

Start with [the coverage table](design.md#what-is-pinned-today-and-what-is-not), then select the
definition/proof family relevant to the operation being changed.

| Files under `CclFormal/` | Purpose |
| --- | --- |
| `Ty.lean` | Type/predicate grammar, equality and well-formedness. |
| `Subtyping.lean`, `SubtypingIsReflexive.lean` | Relation and reflexivity for well-formed types. |
| `SubtypeChecker.lean`, `SubtypeCheckDecidesSubtyping.lean` | Executable checker and its equivalence to the relation. |
| `SubtypingIsTransitive.lean` | Transitivity assuming well-formed input types. |
| `Term.lean`, `WellTypedTermsAreSafe.lean` | Pure-core typing, evaluation and safety. |
| `Merge.lean` | Compact representation, polar merge, absorption order and algebraic laws. |
| `Coalesce.lean` | Total computation of a type, unresolved outcome or error. |
| `MaterializedMergeIsABound.lean`, `MaterializedMergeIsTheLeastBound.lean` | Materialized bound and leastness statements with their hypotheses. |
| `TypeKind.lean`, `TypeKindIsALattice.lean` | Kind membership, containment and bounds. |
| `SigmaIsTheElementwiseReading.lean` | The kind-premise direction for the separate Σ rule. |
| `Json.lean`, `Axioms.lean` | Codec and named-result axiom checks. |

Term safety and compact materialization are separate developments over the same type grammar.
For merging, read refinement-slot and `joinKind` laws before the merge laws; then read coalescing
and the materialized-bound proofs. Local lookup, peeling and well-formedness lemmas stay beside
their definitions rather than in a separate utility module.
