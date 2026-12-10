import CclFormal.ScopedTypeKinds

namespace CclFormal

private def enumerateExtensions (kind : ScopedKind depth) :
    List (TypeAssignment depth) → Option (List (TypeAssignment (depth + 1)))
  | [] => some []
  | assignment :: rest =>
      let declared := kind.evaluate assignment
      match declared.finiteCover, enumerateExtensions kind rest with
      | some cover, some tail =>
          some ((cover.filter (admitsCheck declared)).map assignment.extend ++ tail)
      | _, _ => none

private theorem member_of_extensions {kind : ScopedKind depth}
    {earlier : List (TypeAssignment depth)} {extended : List (TypeAssignment (depth + 1))}
    (enumerated : enumerateExtensions kind earlier = some extended)
    (assignment : TypeAssignment (depth + 1)) :
    assignment ∈ extended ↔
      assignment.earlier ∈ earlier ∧ Admits (kind.evaluate assignment.earlier) (assignment 0) := by
  induction earlier generalizing extended with
  | nil =>
      cases enumerated
      simp
  | cons before rest ih =>
      cases cover : (kind.evaluate before).finiteCover <;>
        cases restResult : enumerateExtensions kind rest <;>
        simp [enumerateExtensions, cover, restResult] at enumerated
      subst extended
      rename_i coverTypes tail
      rw [List.mem_append, ih restResult]
      have first :
          assignment ∈ (coverTypes.filter (admitsCheck (kind.evaluate before))).map before.extend ↔
            assignment.earlier = before ∧ Admits (kind.evaluate assignment.earlier) (assignment 0) := by
        rw [List.mem_map]
        constructor
        · rintro ⟨ty, member, rfl⟩
          simpa using (TypeKind.finite_members cover ty).mp member
        · rintro ⟨sameEarlier, member⟩
          refine ⟨assignment 0, (TypeKind.finite_members cover _).mpr ?_, ?_⟩
          · simpa [sameEarlier] using member
          · rw [← sameEarlier, TypeAssignment.extend_prefix]
      rw [first, List.mem_cons, or_and_right]

/-- An executable enumeration when each classifier reached by the scope has a finite cover. -/
def ClassifierScope.finiteAssignments :
    (scope : ClassifierScope depth) → Option (List (TypeAssignment depth))
  | .empty => some [Fin.elim0]
  | .extend earlier kind => earlier.finiteAssignments >>= enumerateExtensions kind

theorem ClassifierScope.finiteAssignments_iff {scope : ClassifierScope depth}
    {assignments : List (TypeAssignment depth)} (enumerated : scope.finiteAssignments = some assignments)
    (assignment : TypeAssignment depth) :
    assignment ∈ assignments ↔ scope.Admits assignment := by
  induction scope with
  | empty =>
      cases enumerated
      have empty : assignment = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      simp [empty, Admits]
  | extend earlier kind ih =>
      cases earlierResult : earlier.finiteAssignments with
      | none => simp [finiteAssignments, earlierResult] at enumerated
      | some earlierAssignments =>
          have result : enumerateExtensions kind earlierAssignments = some assignments := by
            simpa [finiteAssignments, earlierResult] using enumerated
          rw [member_of_extensions result, ih earlierResult]
          rfl

def ClassifierScope.finiteAdmission (scope : ClassifierScope depth) (ty : ScopedTy depth)
    (kind : ScopedKind depth) : Option Bool := do
  let assignments ← scope.finiteAssignments
  return assignments.all fun a => admitsCheck (kind.evaluate a) (ty.evaluate a)

theorem ClassifierScope.finiteAdmission_iff {scope : ClassifierScope depth}
    {assignments : List (TypeAssignment depth)} (enumerated : scope.finiteAssignments = some assignments)
    (ty : ScopedTy depth) (kind : ScopedKind depth) :
    scope.finiteAdmission ty kind = some true ↔ scope.AdmitsType ty kind := by
  simp [finiteAdmission, enumerated, List.all_eq_true, admitsCheck_iff_admits,
    finiteAssignments_iff enumerated, AdmitsType]

end CclFormal
