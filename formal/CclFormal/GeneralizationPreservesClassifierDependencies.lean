import CclFormal.ScopedTypeKinds

namespace CclFormal

def TypeKind.payloads : TypeKind α → List α
  | .candidates ds => ds
  | .subtypesOf bound | .losslessSubtypesOf bound | .losslessSupertypesOf bound => [bound]
  | .everyType | .uintRanges => []
  | .union a b | .intersection a b => a.payloads ++ b.payloads

private theorem TypeKind.mapTypes_of_agreement (kind : TypeKind α) (f g : α → β)
    (agree : ∀ ty ∈ kind.payloads, f ty = g ty) : kind.mapTypes f = kind.mapTypes g := by
  induction kind with
  | candidates ds =>
      simp only [mapTypes, TypeKind.candidates.injEq]
      exact List.map_congr_left agree
  | union a b ha hb | intersection a b ha hb =>
      simp only [payloads] at agree
      have left := ha (fun ty h => agree ty (List.mem_append_left _ h))
      have right := hb (fun ty h => agree ty (List.mem_append_right _ h))
      simp [mapTypes, left, right]
  | _ => simp_all [payloads, mapTypes]

def ScopedTy.references : ScopedTy depth → List (Fin depth)
  | .concrete _ => []
  | .reference index => [index]
  | .refined base _ | .field _ base => base.references
  | .pair left right | .function _ left right => left.references ++ right.references

def ScopedKind.references (kind : ScopedKind depth) : List (Fin depth) :=
  kind.payloads.flatMap ScopedTy.references

theorem ScopedTy.evaluate_of_agreement (ty : ScopedTy depth)
    (left right : TypeAssignment depth) (agree : ∀ i ∈ ty.references, left i = right i) :
    ty.evaluate left = ty.evaluate right := by
  induction ty with
  | pair a b ha hb | function _ a b ha hb =>
      simp only [references] at agree
      have leftEq := ha (fun i h => agree i (List.mem_append_left _ h))
      have rightEq := hb (fun i h => agree i (List.mem_append_right _ h))
      simp [evaluate, leftEq, rightEq]
  | _ => simp_all [evaluate, references]

theorem ScopedKind.evaluate_of_agreement (kind : ScopedKind depth)
    (left right : TypeAssignment depth) (agree : ∀ i ∈ kind.references, left i = right i) :
    kind.evaluate left = kind.evaluate right := by
  apply kind.mapTypes_of_agreement
  intro ty member
  apply ty.evaluate_of_agreement
  intro i reads
  exact agree i (List.mem_flatMap.mpr ⟨ty, member, reads⟩)

inductive ParameterSelection : Nat → Nat → Type where
  | empty : ParameterSelection 0 0
  | retain (earlier : ParameterSelection original retained) :
      ParameterSelection (original + 1) (retained + 1)
  | drop (earlier : ParameterSelection original retained) :
      ParameterSelection (original + 1) retained

def ParameterSelection.embed : ParameterSelection original retained → Fin retained → Fin original
  | .empty => Fin.elim0
  | .retain earlier => Fin.cases 0 (fun i => (earlier.embed i).succ)
  | .drop earlier => fun i => (earlier.embed i).succ

def ParameterSelection.lookup : ParameterSelection original retained →
    Fin original → Option (Fin retained)
  | .empty => Fin.elim0
  | .retain earlier => Fin.cases (some 0) (fun i => (earlier.lookup i).map Fin.succ)
  | .drop earlier => Fin.cases none earlier.lookup

theorem ParameterSelection.include_of_lookup (selection : ParameterSelection original retained)
    {i : Fin original} {j : Fin retained} (found : selection.lookup i = some j) :
    selection.embed j = i := by
  induction selection with
  | empty => exact Fin.elim0 i
  | retain earlier ih =>
      revert found
      refine Fin.cases ?_ (fun k => ?_) i
      · intro found
        have eq : j = 0 := by simpa [lookup, eq_comm] using found
        subst j
        simp [embed]
      · intro found
        cases lookupEarlier : earlier.lookup k with
        | none => simp [lookup, lookupEarlier] at found
        | some position =>
            have eq : j = position.succ := by simpa [lookup, lookupEarlier, eq_comm] using found
            subst j
            simp [embed, ih lookupEarlier]
  | drop earlier ih =>
      revert found
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [lookup]
      · intro found
        simp only [lookup, Fin.cases_succ] at found
        simp [embed, ih found]

def ParameterSelection.Covers (selection : ParameterSelection original retained)
    (references : List (Fin original)) : Prop :=
  ∀ i ∈ references, (selection.lookup i).isSome

private def ParameterSelection.substitution (selection : ParameterSelection original retained) :
    TypeSubstitution original retained := fun i =>
  match selection.lookup i with
  | some j => .reference j
  | none => .concrete (.base .unit)

private theorem ParameterSelection.substitution_agrees_on_references
    (selection : ParameterSelection original retained) (references : List (Fin original))
    (covered : selection.Covers references) (assignment : TypeAssignment original) :
    ∀ i ∈ references, selection.substitution.evaluate (assignment ∘ selection.embed) i =
      assignment i := by
  intro i used
  cases lookup : selection.lookup i with
  | none =>
      exfalso
      simpa [lookup] using covered i used
  | some j =>
      simp [ParameterSelection.substitution, TypeSubstitution.evaluate, lookup, ScopedTy.evaluate,
        selection.include_of_lookup lookup]

def ParameterSelection.projectTy (selection : ParameterSelection original retained)
    (ty : ScopedTy original) : Option (ScopedTy retained) :=
  if ty.references.all (fun i => (selection.lookup i).isSome) then
    some (ty.substitute selection.substitution)
  else none

def ParameterSelection.projectKind (selection : ParameterSelection original retained)
    (kind : ScopedKind original) : Option (ScopedKind retained) :=
  if kind.references.all (fun i => (selection.lookup i).isSome) then
    some (kind.substitute selection.substitution)
  else none

theorem ParameterSelection.projectTy_preserves_evaluation
    {selection : ParameterSelection original retained} {ty : ScopedTy original} {kept : ScopedTy retained}
    (projected : selection.projectTy ty = some kept) (assignment : TypeAssignment original) :
    kept.evaluate (assignment ∘ selection.embed) = ty.evaluate assignment := by
  unfold projectTy at projected
  split at projected
  · rename_i covered
    cases projected
    rw [ScopedTy.evaluate_substitution]
    exact ty.evaluate_of_agreement _ _
      (selection.substitution_agrees_on_references _ (List.all_eq_true.mp covered) assignment)
  · contradiction

theorem ParameterSelection.projectKind_preserves_evaluation
    {selection : ParameterSelection original retained} {kind : ScopedKind original}
    {kept : ScopedKind retained} (projected : selection.projectKind kind = some kept)
    (assignment : TypeAssignment original) :
    kept.evaluate (assignment ∘ selection.embed) = kind.evaluate assignment := by
  unfold projectKind at projected
  split at projected
  · rename_i covered
    cases projected
    rw [ScopedKind.evaluate_substitution]
    exact kind.evaluate_of_agreement _ _
      (selection.substitution_agrees_on_references _ (List.all_eq_true.mp covered) assignment)
  · contradiction

def ParameterSelection.projectScope : ParameterSelection original retained →
    ClassifierScope original → Option (ClassifierScope retained)
  | .empty, .empty => some .empty
  | .retain selection, .extend earlier kind => do
      let result ← selection.projectScope earlier
      let kept ← selection.projectKind kind
      pure (.extend result kept)
  | .drop selection, .extend earlier _ => selection.projectScope earlier

theorem ParameterSelection.projectScope_preserves_assignments
    {selection : ParameterSelection original retained} {scope : ClassifierScope original}
    {kept : ClassifierScope retained} (projected : selection.projectScope scope = some kept)
    (assignment : TypeAssignment original) (accepted : scope.Admits assignment) :
    kept.Admits (assignment ∘ selection.embed) := by
  induction selection with
  | empty =>
      cases scope
      cases projected
      trivial
  | retain selection ih =>
      cases scope with
      | extend earlier kind =>
          cases earlierResult : selection.projectScope earlier with
          | none => simp [projectScope, earlierResult] at projected
          | some earlierKept =>
              cases kindResult : selection.projectKind kind with
              | none => simp [projectScope, earlierResult, kindResult] at projected
              | some kindKept =>
                  simp [projectScope, earlierResult, kindResult] at projected
                  subst kept
                  have readEarlier :
                      TypeAssignment.earlier (assignment ∘ (ParameterSelection.retain selection).embed) =
                        assignment.earlier ∘ selection.embed := by
                    funext i
                    simp [TypeAssignment.earlier, embed]
                  have readLatest :
                      (assignment ∘ (ParameterSelection.retain selection).embed) 0 =
                        assignment 0 := by simp [embed]
                  change earlierKept.Admits _ ∧ CclFormal.Admits (kindKept.evaluate _) _
                  rw [readEarlier, readLatest, projectKind_preserves_evaluation kindResult]
                  exact ⟨ih earlierResult assignment.earlier accepted.1, accepted.2⟩
  | drop selection ih =>
      cases scope with
      | extend earlier _ => exact ih projected assignment.earlier accepted.1

/-- Dropping a classifier permits the same universal judgments when every retained
assignment can still be completed to an admissible assignment of the original scope. -/
def ParameterSelection.AssignmentExtension (selection : ParameterSelection original retained)
    (scope : ClassifierScope original) (kept : ClassifierScope retained) : Prop :=
  ∀ assignment, kept.Admits assignment →
    ∃ full, scope.Admits full ∧ full ∘ selection.embed = assignment

def ParameterSelection.DroppedInhabited : ParameterSelection original retained →
    ClassifierScope original → Prop
  | .empty, .empty => True
  | .retain selection, .extend earlier _ => selection.DroppedInhabited earlier
  | .drop selection, .extend earlier kind =>
      selection.DroppedInhabited earlier ∧
        ∀ full, earlier.Admits full → ∃ ty, CclFormal.Admits (kind.evaluate full) ty

theorem ParameterSelection.complete_assignment
    {selection : ParameterSelection original retained} {scope : ClassifierScope original}
    {kept : ClassifierScope retained} (selectedScope : selection.projectScope scope = some kept)
    (inhabited : selection.DroppedInhabited scope) : selection.AssignmentExtension scope kept := by
  intro assignment valid
  induction selection with
  | empty =>
      cases scope
      cases selectedScope
      exact ⟨assignment, valid, by funext i; exact Fin.elim0 i⟩
  | drop selection ih =>
      cases scope with
      | extend earlier kind =>
          obtain ⟨full, accepted, agree⟩ := ih selectedScope inhabited.1 assignment valid
          obtain ⟨ty, member⟩ := inhabited.2 full accepted
          refine ⟨full.extend ty, (ClassifierScope.admits_extension earlier kind full ty).mpr
            ⟨accepted, member⟩, ?_⟩
          funext i
          have same := congrFun agree i
          simpa [embed, TypeAssignment.extend] using same
  | retain selection ih =>
      cases scope with
      | extend earlier kind =>
          cases earlierResult : selection.projectScope earlier with
          | none => simp [projectScope, earlierResult] at selectedScope
          | some earlierKept =>
              cases kindResult : selection.projectKind kind with
              | none => simp [projectScope, earlierResult, kindResult] at selectedScope
              | some kindKept =>
                  simp [projectScope, earlierResult, kindResult] at selectedScope
                  subst kept
                  obtain ⟨full, accepted, agree⟩ := ih earlierResult inhabited assignment.earlier valid.1
                  refine ⟨full.extend (assignment 0),
                    (ClassifierScope.admits_extension earlier kind full (assignment 0)).mpr
                      ⟨accepted, ?_⟩, ?_⟩
                  · have member := valid.2
                    change CclFormal.Admits (kindKept.evaluate assignment.earlier) (assignment 0) at member
                    rwa [← agree, projectKind_preserves_evaluation kindResult] at member
                  · funext i
                    refine Fin.cases ?_ (fun j => ?_) i
                    · simp [embed]
                    · have same := congrFun agree j
                      simpa [embed, TypeAssignment.extend, TypeAssignment.earlier] using same

theorem ParameterSelection.project_admission_iff
    {selection : ParameterSelection original retained} {scope : ClassifierScope original}
    {kept : ClassifierScope retained} {ty : ScopedTy original} {kind : ScopedKind original}
    {newTy : ScopedTy retained} {newKind : ScopedKind retained}
    (selectedScope : selection.projectScope scope = some kept)
    (body : selection.projectTy ty = some newTy) (classifier : selection.projectKind kind = some newKind)
    (completion : selection.AssignmentExtension scope kept) :
    kept.AdmitsType newTy newKind ↔ scope.AdmitsType ty kind := by
  constructor
  · intro admitted full valid
    have member := admitted _ (projectScope_preserves_assignments selectedScope full valid)
    simpa only [projectTy_preserves_evaluation body, projectKind_preserves_evaluation classifier]
      using member
  · intro admitted assignment valid
    obtain ⟨full, accepted, rfl⟩ := completion assignment valid
    simpa only [projectTy_preserves_evaluation body, projectKind_preserves_evaluation classifier]
      using admitted full accepted

theorem ParameterSelection.project_containment_iff
    {selection : ParameterSelection original retained} {scope : ClassifierScope original}
    {kept : ClassifierScope retained} {lhs rhs : ScopedKind original}
    {newLhs newRhs : ScopedKind retained}
    (selectedScope : selection.projectScope scope = some kept)
    (left : selection.projectKind lhs = some newLhs) (right : selection.projectKind rhs = some newRhs)
    (completion : selection.AssignmentExtension scope kept) :
    kept.ContainedIn newLhs newRhs ↔ scope.ContainedIn lhs rhs := by
  constructor
  · intro contained full valid
    have result := contained _ (projectScope_preserves_assignments selectedScope full valid)
    simpa only [projectKind_preserves_evaluation left, projectKind_preserves_evaluation right]
      using result
  · intro contained assignment valid
    obtain ⟨full, accepted, rfl⟩ := completion assignment valid
    simpa only [projectKind_preserves_evaluation left, projectKind_preserves_evaluation right]
      using contained full accepted

theorem ParameterSelection.empty_classifier_has_no_assignment_extension :
    ¬ (ParameterSelection.drop .empty).AssignmentExtension (ClassifierScope.empty.extend (.candidates [])) .empty := by
  intro completion
  obtain ⟨full, accepted, _⟩ := completion Fin.elim0 trivial
  have impossible : CclFormal.Admits (.candidates []) (full 0) := accepted.2
  cases impossible with
  | candidates member => simp at member

private def earlierReferences (references : List (Fin (depth + 1))) : List (Fin depth) :=
  references.filterMap (Fin.cases none some)

/-- Visit declarations newest first, adding the dependencies of each retained classifier. -/
def ClassifierScope.selectDependencies : ClassifierScope depth → List (Fin depth) →
    (retained : Nat) × ParameterSelection depth retained
  | .empty, _ => ⟨0, .empty⟩
  | .extend earlier kind, requested =>
      if requested.contains 0 then
        let ⟨size, selection⟩ := earlier.selectDependencies (kind.references ++ earlierReferences requested)
        ⟨size + 1, .retain selection⟩
      else
        let ⟨size, selection⟩ := earlier.selectDependencies (earlierReferences requested)
        ⟨size, .drop selection⟩

theorem ClassifierScope.selected_dependencies_are_available
    (scope : ClassifierScope depth) (requested : List (Fin depth)) :
    (scope.selectDependencies requested).2.Covers requested ∧
      ((scope.selectDependencies requested).2.projectScope scope).isSome := by
  induction scope with
  | empty =>
      exact ⟨fun i => Fin.elim0 i, rfl⟩
  | extend earlier kind ih =>
      by_cases latest : requested.contains 0 = true
      · let dependencies := kind.references ++ earlierReferences requested
        have available := ih dependencies
        cases selected : earlier.selectDependencies dependencies with
        | mk size selection =>
            rw [selected] at available
            have choice : (earlier.extend kind).selectDependencies requested =
                ⟨size + 1, selection.retain⟩ := by
              rw [selectDependencies, if_pos latest]
              change (match earlier.selectDependencies dependencies with
                | ⟨size, selection⟩ => (⟨size + 1, selection.retain⟩ :
                    Sigma (ParameterSelection (_ + 1)))) = _
              rw [selected]
            rw [choice]
            refine ⟨?_, ?_⟩
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · intro _
                simp [ParameterSelection.lookup]
              · intro member
                have needed : j ∈ earlierReferences requested :=
                  List.mem_filterMap.mpr ⟨j.succ, member, by simp⟩
                have present := available.1 j (List.mem_append_right _ needed)
                cases lookup : selection.lookup j
                · simp [lookup] at present
                · simp [ParameterSelection.lookup, lookup]
            · have classifier :
                  kind.references.all (fun i => (selection.lookup i).isSome) = true :=
                List.all_eq_true.mpr (fun i member =>
                  available.1 i (List.mem_append_left _ member))
              cases result : selection.projectScope earlier
              · simp [result] at available
              · simp [ParameterSelection.projectScope, ParameterSelection.projectKind, classifier,
                  result]
      · have available := ih (earlierReferences requested)
        cases selected : earlier.selectDependencies (earlierReferences requested) with
        | mk size selection =>
            rw [selected] at available
            have choice : (earlier.extend kind).selectDependencies requested = ⟨size, selection.drop⟩ := by
              rw [selectDependencies, if_neg latest, selected]
            rw [choice]
            refine ⟨?_, available.2⟩
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · intro member
              exact (latest (List.contains_iff_mem.mpr member)).elim
            · intro member
              have needed : j ∈ earlierReferences requested :=
                List.mem_filterMap.mpr ⟨j.succ, member, by simp⟩
              simpa [ParameterSelection.lookup] using available.1 j needed

theorem ClassifierScope.generalization_retains_body_and_classifiers
    (scope : ClassifierScope depth) (body : ScopedTy depth) :
    let selected := scope.selectDependencies body.references
    (selected.2.projectScope scope).isSome ∧ (selected.2.projectTy body).isSome := by
  have selected := scope.selected_dependencies_are_available body.references
  exact ⟨selected.2, by
    simp [ParameterSelection.projectTy, List.all_eq_true.mpr selected.1]⟩

end CclFormal
