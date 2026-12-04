import CclFormal.MaterializedMergeIsTheLeastBound
import CclFormal.WellTypedTermsAreSafe
import CclFormal.SigmaIsTheElementwiseReading
import CclFormal.TypeKindIsALattice
import CclFormal.RangeKindQueriesAreSound
import CclFormal.WitnessComparisonRespectsScope
import CclFormal.SchemeInstantiationPreservesKinds
import CclFormal.GeneralizationPreservesClassifierDependencies
import CclFormal.FiniteScopeChecksDecideMembership

/-!
# The axiom gate

Every headline result depends on `propext` and `Quot.sound`, most of them on `Classical.choice` as
well, and on nothing else. Those three are Lean's own classical axioms, shipped with the standard
library; a fourth name in any list below would mean this development had assumed something of its
own. The three merge-algebra results need only two of the three: over a one-domain function slot
their proofs are `rw` plus a triple of componentwise facts, with no case analysis that reaches for
choice.

`#print axioms` reports the list and `#guard_msgs` compares it to the docstring, so `lake build`
fails on a mismatch. Without the pairing the report is a build message nobody reads, and an axiom
added anywhere under `CclFormal/` reaches every theorem that uses it silently.

A `sorry` is caught the same way: it is an axiom (`sorryAx`), so it appears in these lists rather
than only in the build log.
-/

/-- info: 'CclFormal.ClassifierScope.substitute_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.substitute_admission

/-- info: 'CclFormal.ClassifierScope.substitute_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.substitute_containment

/-- info: 'CclFormal.ClassifierScope.singleton_witness_read_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.singleton_witness_read_evaluates

/--
info: 'CclFormal.ClassifierScope.filtered_singleton_witness_read_evaluates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.filtered_singleton_witness_read_evaluates

/--
info: 'CclFormal.filtered_witness_substitution_excludes_dense_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CclFormal.filtered_witness_substitution_excludes_dense_ranges

/--
info: 'CclFormal.SchemeArguments.instantiation_preserves_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CclFormal.SchemeArguments.instantiation_preserves_membership

/--
info: 'CclFormal.SchemeArguments.instantiation_preserves_containment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CclFormal.SchemeArguments.instantiation_preserves_containment

/-- info: 'CclFormal.ClassifierScope.generalization_retains_body_and_classifiers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.generalization_retains_body_and_classifiers

/-- info: 'CclFormal.ParameterSelection.complete_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ParameterSelection.complete_assignment

/-- info: 'CclFormal.ParameterSelection.project_admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ParameterSelection.project_admission_iff

/-- info: 'CclFormal.ParameterSelection.project_containment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ParameterSelection.project_containment_iff

/-- info: 'CclFormal.ClassifierScope.finiteAdmission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ClassifierScope.finiteAdmission_iff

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

/-- info: 'CclFormal.CompactTy.leastness_failures_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.CompactTy.leastness_failures_eq_nil

/-- info: 'CclFormal.Admits.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.Admits.mono

/-- info: 'CclFormal.admitsCheck_iff_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.admitsCheck_iff_admits

/-- info: 'CclFormal.refinementMemberCheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refinementMemberCheck_iff

/-- info: 'CclFormal.refinementKind_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refinementKind_containment

/-- info: 'CclFormal.ContainedIn.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.ContainedIn.trans

/-- info: 'CclFormal.sigma_below_iff_elementwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.sigma_below_iff_elementwise

/-- info: 'CclFormal.swapped_premise_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.swapped_premise_is_unsound

/-- info: 'CclFormal.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.progress

/-- info: 'CclFormal.preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.preservation

/-- info: 'CclFormal.refinement_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.refinement_soundness

/-- info: 'CclFormal.TypeKind.union_is_least_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.union_is_least_upper_bound

/-- info: 'CclFormal.TypeKind.intersection_is_greatest_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.intersection_is_greatest_lower_bound

/-- info: 'CclFormal.TypeKind.finite_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.finite_members

/-- info: 'CclFormal.bounded_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.bounded_ranges

/-- info: 'CclFormal.containment_iff_no_counterexample_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.containment_iff_no_counterexample_branch

/-- info: 'CclFormal.TypeKind.finiteContainment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.finiteContainment_iff

/-- info: 'CclFormal.TypeKind.finiteCarrier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.finiteCarrier_iff

/-- info: 'CclFormal.record_kind_empty_if_carrier_lacks_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.record_kind_empty_if_carrier_lacks_field

/-- info: 'CclFormal.TypeKind.rangeContainment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.TypeKind.rangeContainment_iff

/-- info: 'CclFormal.witnessComparison_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CclFormal.witnessComparison_iff
