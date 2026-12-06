import CclFormal.MergeIsExact
import CclFormal.WellTypedTermsAreSafe
import CclFormal.EvaluationTheory
import CclFormal.SigmaIsTheElementwiseReading
import CclFormal.TypeKindIsALattice
import CclFormal.TypeKindMerge

/-!
# The axiom gate

Every headline result depends on `propext`, most of them on `Quot.sound` and `Classical.choice` as
well, and on nothing else. Those three are Lean's own classical axioms, shipped with the standard
library; a fourth name in any list below would mean this development had assumed something of its
own. The three merge-algebra results need only `propext` and `Quot.sound`: over a one-domain
function slot their proofs are `rw` plus a triple of componentwise facts, and a refinement slot's
equivalence is decided on disjunctive normal forms, at a position of the `Int` chain at finitely
many integers (`boundEntails`), with no case analysis that reaches for choice. `simp`'s
string-literal simproc and `omega` on an `↔` both reach for choice, so those proofs decide operator
names by `decide` and split each `↔` by hand.

`#print axioms` reports the list and `#guard_msgs` compares it to the docstring, so `lake build`
fails on a mismatch. Without the pairing the report is a build message nobody reads, and an axiom
added anywhere under `CclFormal/` reaches every theorem that uses it silently.

A `sorry` is caught the same way: it is an axiom (`sorryAx`), so it appears in these lists rather
than only in the build log.
-/

/-- info: 'CclFormal.subtyping_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.subtyping_trans

/-- info: 'CclFormal.CompactTy.merge_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_assoc

/-- info: 'CclFormal.CompactTy.merge_is_least_absorber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_least_absorber

/-- info: 'CclFormal.CompactTy.least_absorber_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.least_absorber_unique

/-- info: 'CclFormal.CompactTy.coalesce_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.coalesce_wellFormed

/-- info: 'CclFormal.CompactTy.merge_is_a_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_a_bound

/-- info: 'CclFormal.CompactTy.merge_is_least_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_least_type

/-- info: 'CclFormal.CompactTy.merge_is_least_type_of_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_least_type_of_extends

/-- info: 'CclFormal.CompactTy.merge_is_least_type_of_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_least_type_of_keeps

/-- info: 'CclFormal.CompactTy.merge_is_least_type_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.merge_is_least_type_of_local

/-- info: 'CclFormal.CompactTy.carriesThrough_of_codomainsCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.carriesThrough_of_codomainsCarry

/-- info: 'CclFormal.Admits.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.Admits.mono

/-- info: 'CclFormal.admitsCheck_iff_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.admitsCheck_iff_admits

/-- info: 'CclFormal.ContainedIn.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ContainedIn.trans

/-! The three lattice rows need `propext` alone: each is two derivations exhibited and one
inversion, with no case analysis over a quantifier. The two `subtypesOf` rows carry the
type-order bound as a hypothesis rather than computing it. The elementwise reading of `Σ` needs no
choice. -/

/-- info: 'CclFormal.lub_candidates_subtypesOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CclFormal.lub_candidates_subtypesOf

/-- info: 'CclFormal.glb_candidates_subtypesOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CclFormal.glb_candidates_subtypesOf

/-- info: 'CclFormal.lub_candidates_uintRanges_of_not_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CclFormal.lub_candidates_uintRanges_of_not_all

/-- info: 'CclFormal.sigma_below_iff_elementwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.sigma_below_iff_elementwise

/-! The one result below needs `propext` alone: it is two derivations exhibited and one
refuted, with no case analysis over a quantifier. -/

/-- info: 'CclFormal.swapped_premise_is_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CclFormal.swapped_premise_is_unsound

/-! The two kind-merge laws need neither choice, for the reason the merge-algebra results
above do not: the candidate case is two membership lemmas and a propositional commuting, with
no case analysis that reaches for it. -/

/-- info: 'CclFormal.CompactTypeKind.mergeTypeKind_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.mergeTypeKind_comm

/-- info: 'CclFormal.CompactTypeKind.mergeTypeKind_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.mergeTypeKind_idem

/-- info: 'CclFormal.CompactTypeKind.mergeTypeKind_join_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.mergeTypeKind_join_assoc

/-- info: 'CclFormal.kind_glb_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.kind_glb_assoc

/-- info: 'CclFormal.kind_lub_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.kind_lub_assoc

/-- info: 'CclFormal.CompactTypeKind.joinAll_unionCandidates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.joinAll_unionCandidates

/-- info: 'CclFormal.CompactTypeKind.denotesAUIntRange_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.denotesAUIntRange_congr

/-- info: 'CclFormal.CompactTypeKind.all_union_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.all_union_range

/-- info: 'CclFormal.CompactTypeKind.mem_atoms_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTypeKind.mem_atoms_congr

/-- info: 'CclFormal.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.progress

/-- info: 'CclFormal.preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.preservation

/-- info: 'CclFormal.refinement_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refinement_soundness

/-- info: 'CclFormal.refinement_soundness_in_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refinement_soundness_in_evaluation

/-- info: 'CclFormal.refutes_entails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refutes_entails
