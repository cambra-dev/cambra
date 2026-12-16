import CclFormal.TypeKind

namespace CclFormal

structure KindTest where
  kind : TypeKind
  admitted : Bool

abbrev KindBranch := List KindTest

def KindBranch.accepts (branch : KindBranch) (ty : Ty) : Bool :=
  branch.all fun test => admitsCheck test.kind ty == test.admitted

private def crossBranches (lhs rhs : List KindBranch) : List KindBranch :=
  lhs.flatMap fun left => rhs.map fun right => left ++ right

private theorem appendBranch_accepts (branch : KindBranch) (rhs : List KindBranch) (ty : Ty) :
    rhs.any (fun right => (branch ++ right).accepts ty) =
      (branch.accepts ty && rhs.any (·.accepts ty)) := by
  induction rhs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.any_cons] at *
      rw [ih]
      have append : (branch ++ b).accepts ty = (branch.accepts ty && b.accepts ty) := by
        simp [KindBranch.accepts, List.all_append]
      rw [append]
      cases branch.accepts ty <;> simp

private theorem crossBranches_accepts (lhs rhs : List KindBranch) (ty : Ty) :
    (crossBranches lhs rhs).any (·.accepts ty) =
      (lhs.any (·.accepts ty) && rhs.any (·.accepts ty)) := by
  induction lhs with
  | nil => rfl
  | cons branch rest ih =>
      change
        ((rhs.map (branch ++ ·) ++ crossBranches rest rhs).any (·.accepts ty)) = _
      simp only [List.any_append, List.any_map, List.any_cons]
      rw [ih]
      change ((rhs.any fun right => (branch ++ right).accepts ty) || _) = _
      rw [appendBranch_accepts]
      cases branch.accepts ty <;> cases rest.any (·.accepts ty) <;> simp

/-- Each branch tests one type against a conjunction of leaf requirements. -/
def kindBranches : TypeKind → Bool → List KindBranch
  | .union a b, true => kindBranches a true ++ kindBranches b true
  | .union a b, false => crossBranches (kindBranches a false) (kindBranches b false)
  | .intersection a b, true => crossBranches (kindBranches a true) (kindBranches b true)
  | .intersection a b, false => kindBranches a false ++ kindBranches b false
  | leaf, admitted => [[⟨leaf, admitted⟩]]

theorem kindBranches_accept_iff (kind : TypeKind) (admitted : Bool) (ty : Ty) :
    (kindBranches kind admitted).any (·.accepts ty) = (admitsCheck kind ty == admitted) := by
  induction kind generalizing admitted with
  | union a b ha hb =>
      cases admitted <;> simp only [kindBranches, List.any_append, crossBranches_accepts,
        ha, hb, admitsCheck] <;> cases admitsCheck a ty <;> cases admitsCheck b ty <;> rfl
  | intersection a b ha hb =>
      cases admitted <;> simp only [kindBranches, List.any_append, crossBranches_accepts,
        ha, hb, admitsCheck] <;> cases admitsCheck a ty <;> cases admitsCheck b ty <;> rfl
  | _ => cases admitted <;> simp [kindBranches, KindBranch.accepts]

def counterexampleBranches (source target : TypeKind) : List KindBranch :=
  crossBranches (kindBranches source true) (kindBranches target false)

theorem counterexampleBranches_accept_iff (source target : TypeKind) (ty : Ty) :
    (counterexampleBranches source target).any (·.accepts ty) = true ↔
      Admits source ty ∧ ¬ Admits target ty := by
  have rejected : admitsCheck target ty = false ↔ ¬ Admits target ty := by
    rw [← admitsCheck_iff_admits]
    cases admitsCheck target ty <;> simp
  simp [counterexampleBranches, crossBranches_accepts, kindBranches_accept_iff,
    admitsCheck_iff_admits, rejected]

theorem containment_iff_no_counterexample_branch (source target : TypeKind) :
    ContainedIn source target ↔
      ∀ ty, (counterexampleBranches source target).any (·.accepts ty) = false := by
  constructor
  · intro contained ty
    cases h : (counterexampleBranches source target).any (·.accepts ty)
    · rfl
    · exact False.elim (let ⟨hs, ht⟩ := (counterexampleBranches_accept_iff _ _ _).mp h
                        ht (contained ty hs))
  · intro noCounterexample ty hs
    by_cases ht : Admits target ty
    · exact ht
    · have h := (counterexampleBranches_accept_iff source target ty).mpr ⟨hs, ht⟩
      rw [noCounterexample ty] at h
      contradiction

theorem containment_in_remaining_union_arm {source left right : TypeKind}
    (excludes : ∀ d, Admits source d → ¬ Admits right d) :
    ContainedIn source (.union left right) ↔ ContainedIn source left := by
  constructor
  · intro contained d member
    cases contained d member with
    | unionLeft leftMember => exact leftMember
    | unionRight rightMember => exact (excludes d member rightMember).elim
  · intro contained d member
    exact .unionLeft (contained d member)

def TypeKind.finiteContainment (source target : TypeKind) (cover : List Ty) : Bool :=
  (cover.filter (admitsCheck source)).all (admitsCheck target)

theorem TypeKind.finiteContainment_iff {source target : TypeKind} {cover : List Ty}
    (covered : source.finiteCover = some cover) :
    source.finiteContainment target cover = true ↔ ContainedIn source target := by
  simp only [finiteContainment, List.all_eq_true, finite_members covered,
    admitsCheck_iff_admits, ContainedIn]

private theorem subtypeFields_append (fields left right : List (String × Ty)) :
    subtypeFields fields (left ++ right) =
      (subtypeFields fields left && subtypeFields fields right) := by
  induction left with
  | nil => simp [subtypeFields]
  | cons field rest ih =>
      obtain ⟨name, ty⟩ := field
      simp only [List.cons_append, subtypeFields]
      rw [ih, Bool.and_assoc]

theorem joint_record_requirements (fields left right : List (String × Ty)) :
    Admits (.intersection (.subtypesOf (.record left)) (.subtypesOf (.record right)))
        (.record fields) ↔
      Admits (.subtypesOf (.record (left ++ right))) (.record fields) := by
  rw [← admitsCheck_iff_admits, ← admitsCheck_iff_admits]
  simp [admitsCheck, subtypeCheck, subtypeFields_append]

private theorem comparisonType_peel : (ty : Ty) →
    comparisonType ty.peel.1 = comparisonType ty
  | .refined ty _ => by simpa [Ty.peel, comparisonType] using comparisonType_peel ty
  | .base _ | .uintRange _ | .dataSource _ | .txn
  | .fn .. | .tuple _ | .openTuple _ | .record _ | .variant _ => rfl

private theorem comparisonTypeFields_mem {field : String × Ty} {fields : List (String × Ty)}
    (member : field ∈ fields) : (field.1, comparisonType field.2) ∈ comparisonTypeFields fields := by
  induction fields with
  | nil => simp at member
  | cons first rest ih =>
      rcases List.mem_cons.mp member with rfl | tail
      · cases field
        simp [comparisonTypeFields]
      · cases first
        simp only [comparisonTypeFields]
        exact List.mem_cons_of_mem _ (ih tail)

theorem record_below_has_required_field {candidate : Ty} {required : List (String × Ty)}
    {name : String} {field : Ty}
    (bound : Subtyping candidate (.record required))
    (demanded : (name, field) ∈ required) :
    ∃ fields actual, candidate.peel.1 = .record fields ∧ lookupBy fields name = some actual := by
  have below := (subtyping_peel_inv bound).2
  change Subtyping candidate.peel.1 (.record required) at below
  have unrefined := Ty.peel_fst_not_refined candidate
  generalize candidate.peel.1 = base at below unrefined ⊢
  cases below with
  | @record fields _ requiredFields _ =>
      cases read : lookupBy fields name with
      | none =>
          exfalso
          simpa [read] using requiredFields name field demanded
      | some actual => exact ⟨fields, actual, rfl, read⟩
  | refined left right refined _ _ =>
      rw [Ty.peel_of_not_refined unrefined] at left
      simp [Ty.peel] at right
      cases left
      obtain ⟨_, rfl⟩ := right
      simp at refined

/-- A lossless edge keeps a record's field names, so the members of `LosslessSubtypesOf(𝑆)`,
for a record comparison of `𝑆`, lack every field it lacks. -/
theorem record_kind_empty_if_comparison_type_lacks_field {shape : Ty}
    {required comparison : List (String × Ty)} {name : String} {field : Ty}
    (hasComparison : comparisonType shape = .record comparison)
    (demanded : (name, field) ∈ required)
    (absent : name ∉ comparison.map Prod.fst) :
    ContainedIn (.intersection (.losslessSubtypesOf shape) (.subtypesOf (.record required)))
      (.candidates []) := by
  intro candidate member
  cases member with
  | intersection left right =>
      cases left with
      | losslessSubtypesOf same =>
          cases right with
          | subtypesOf below =>
              exfalso
              obtain ⟨fields, actual, peeled, read⟩ :=
                record_below_has_required_field below demanded
              have keeps := same.2
              rw [forgetsNothing_peel, peeled] at keeps
              obtain ⟨shapeFields, shapePeeled⟩ :=
                forgetsNothing_record_right (Ty.peel_fst_not_refined shape) keeps
              rw [shapePeeled, forgetsNothing, forgetsNoField_iff] at keeps
              obtain ⟨kept, found, _⟩ := keeps (name, actual) (lookupBy_mem read)
              rw [← comparisonType_peel shape, shapePeeled] at hasComparison
              simp only [comparisonType, Ty.record.injEq] at hasComparison
              subst comparison
              exact absent (List.mem_map_of_mem
                (List.mem_mergeSort.mpr (comparisonTypeFields_mem (lookupBy_mem found))))

def TypeKind.HasComparisonType (kind : TypeKind) (comparison : Ty) : Prop :=
  (∃ d, Admits kind d) ∧ ∀ d, Admits kind d → comparisonType d = comparison

def TypeKind.finiteComparisonType (kind : TypeKind) (cover : List Ty) : Option Ty :=
  match (cover.filter (admitsCheck kind)).map comparisonType with
  | first :: rest => if rest.all (· == first) then some first else none
  | [] => none

theorem TypeKind.finiteComparisonType_iff {kind : TypeKind} {cover : List Ty}
    (covered : kind.finiteCover = some cover) (comparison : Ty) :
    kind.finiteComparisonType cover = some comparison ↔ kind.HasComparisonType comparison := by
  have members : ∀ c, c ∈ (cover.filter (admitsCheck kind)).map comparisonType ↔
      ∃ d, Admits kind d ∧ comparisonType d = c := by
    intro c
    simp [List.mem_map, finite_members covered]
  unfold finiteComparisonType HasComparisonType
  generalize hcs : (cover.filter (admitsCheck kind)).map comparisonType = cs at members ⊢
  cases cs with
  | nil =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨⟨d, hd⟩, _⟩
      exact List.not_mem_nil ((members _).mpr ⟨d, hd, rfl⟩)
  | cons first rest =>
      have firstMem := (members first).mp List.mem_cons_self
      have restUniform :
          rest.all (· == first) = true ↔ ∀ c ∈ rest, c = first := by
        simp [List.all_eq_true]
      change (if rest.all (· == first) then some first else none) = some comparison ↔ _
      by_cases uniform : rest.all (· == first) = true
      · rw [if_pos uniform]
        constructor
        · intro eq
          cases eq
          obtain ⟨d, hd, _⟩ := firstMem
          refine ⟨⟨d, hd⟩, ?_⟩
          intro d hd
          have inComparisons := (members _).mpr ⟨d, hd, rfl⟩
          rcases List.mem_cons.mp inComparisons with eq | tail
          · exact eq
          · exact (restUniform.mp uniform) _ tail
        · intro ⟨_, all⟩
          obtain ⟨d, hd, hfirst⟩ := firstMem
          exact congrArg some (hfirst.symm.trans (all d hd))
      · rw [if_neg uniform]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, all⟩
        apply uniform
        apply restUniform.mpr
        intro c hc
        obtain ⟨d, hd, hfirst⟩ := firstMem
        obtain ⟨e, he, hother⟩ := (members c).mp (List.mem_cons_of_mem first hc)
        exact hother.symm.trans ((all e he).trans ((all d hd).symm.trans hfirst))

/-- A witness read satisfies a target when every possible witness choice satisfies it. -/
def WitnessReadAdmits (source : TypeKind) (read : Ty → Ty) (target : TypeKind) : Prop :=
  ∀ d, Admits source d → Admits target (read d)

theorem witness_read_identity (source target : TypeKind) :
    WitnessReadAdmits source id target ↔ ContainedIn source target :=
  Iff.rfl

theorem finite_witness_read (ds : List Ty) (read : Ty → Ty) (target : TypeKind) :
    WitnessReadAdmits (.candidates ds) read target ↔ ContainedIn (.candidates (ds.map read)) target := by
  constructor
  · intro reads d hd
    cases hd with
    | candidates hm =>
        obtain ⟨w, member, rfl⟩ := List.mem_map.mp hm
        exact reads w (.candidates member)
  · intro contained d hd
    cases hd with
    | candidates hm => exact contained _ (.candidates (List.mem_map_of_mem hm))

theorem refined_witness_excludes_dense_ranges (n : Nat) (predicates : List Predicate) :
    ¬ Admits (.union .uintRanges (.candidates [.base .int]))
      (.refined (.uintRange n) predicates) := by
  intro h
  cases h with
  | unionLeft dense => cases dense
  | unionRight named => cases named with | candidates h => simp at h

theorem dependent_witness_comparison_type {outer : TypeKind} {d comparison : Ty}
    (known : outer.HasComparisonType comparison) (chosen : Admits outer d) :
    (TypeKind.candidates [d]).HasComparisonType comparison := by
  refine ⟨⟨d, .candidates (by simp)⟩, ?_⟩
  intro inner admitted
  cases admitted with
  | candidates member =>
      have eq : inner = d := by simpa using member
      subst inner
      exact known.2 d chosen

end CclFormal
