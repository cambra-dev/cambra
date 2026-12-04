import CclFormal.KindQueriesAreSound

namespace CclFormal

inductive RangeTest where
  | constant (value : Bool)
  | atMost (bound : Nat)
  | listed (lengths : List Nat)
  | either (lhs rhs : RangeTest)
  | both (lhs rhs : RangeTest)

def RangeTest.accepts : RangeTest → Nat → Bool
  | .constant value, _ => value
  | .atMost bound, n => decide (n ≤ bound)
  | .listed lengths, n => lengths.contains n
  | .either lhs rhs, n => lhs.accepts n || rhs.accepts n
  | .both lhs rhs, n => lhs.accepts n && rhs.accepts n

def RangeTest.cuts : RangeTest → List Nat
  | .constant _ => []
  | .atMost bound => [bound + 1]
  | .listed lengths => lengths.flatMap (fun n => [n, n + 1])
  | .either lhs rhs | .both lhs rhs => lhs.cuts ++ rhs.cuts

theorem RangeTest.accepts_eq_between_cuts (test : RangeTest) (m n : Nat) (ordered : m ≤ n)
    (sameCuts : ∀ c ∈ test.cuts, c ≤ n → c ≤ m) : test.accepts m = test.accepts n := by
  induction test with
  | constant => rfl
  | atMost bound =>
      have limits : m ≤ bound ↔ n ≤ bound := by
        constructor
        · intro hm
          by_cases hn : n ≤ bound
          · exact hn
          · have h := sameCuts (bound + 1) (by simp [cuts]) (by omega)
            omega
        · exact Nat.le_trans ordered
      simp [accepts, limits]
  | listed lengths =>
      have members : m ∈ lengths ↔ n ∈ lengths := by
        constructor
        · intro hm
          by_cases eq : m = n
          · simpa [← eq] using hm
          · have mem : m + 1 ∈ (RangeTest.listed lengths).cuts := by
              simp only [cuts, List.mem_flatMap]
              exact ⟨m, hm, by simp⟩
            have h := sameCuts (m + 1) mem (by omega)
            omega
        · intro hn
          have mem : n ∈ (RangeTest.listed lengths).cuts := by
            simp only [cuts, List.mem_flatMap]
            exact ⟨n, hn, by simp⟩
          have eq := Nat.le_antisymm ordered (sameCuts n mem (Nat.le_refl _))
          simpa [eq] using hn
      simp [accepts, members, List.contains_eq_mem]
  | either a b ha hb =>
      simp only [accepts]
      rw [ha (fun c hc => sameCuts c (List.mem_append_left _ hc)),
        hb (fun c hc => sameCuts c (List.mem_append_right _ hc))]
  | both a b ha hb =>
      simp only [accepts]
      rw [ha (fun c hc => sameCuts c (List.mem_append_left _ hc)),
        hb (fun c hc => sameCuts c (List.mem_append_right _ hc))]

private def rangeRepresentative (n : Nat) : List Nat → Nat
  | [] => 0
  | cut :: rest =>
      if cut ≤ n then max cut (rangeRepresentative n rest) else rangeRepresentative n rest

private theorem rangeRepresentative_bounds (n : Nat) (cuts : List Nat) :
    rangeRepresentative n cuts ≤ n ∧
    ∀ c ∈ cuts, c ≤ n → c ≤ rangeRepresentative n cuts := by
  induction cuts with
  | nil => simp [rangeRepresentative]
  | cons cut rest ih =>
      by_cases active : cut ≤ n
      · simp only [rangeRepresentative, if_pos active]
        refine ⟨Nat.max_le.mpr ⟨active, ih.1⟩, ?_⟩
        intro c hc hn
        rcases List.mem_cons.mp hc with rfl | member
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih.2 c member hn) (Nat.le_max_right _ _)
      · simp only [rangeRepresentative, if_neg active]
        refine ⟨ih.1, ?_⟩
        intro c hc hn
        rcases List.mem_cons.mp hc with rfl | member
        · contradiction
        · exact ih.2 c member hn

private theorem rangeRepresentative_mem (n : Nat) (cuts : List Nat) :
    rangeRepresentative n cuts ∈ 0 :: cuts := by
  induction cuts with
  | nil => simp [rangeRepresentative]
  | cons cut rest ih =>
      have keepRest : rangeRepresentative n rest ∈ 0 :: cut :: rest := by
        rcases List.mem_cons.mp ih with zero | member
        · exact List.mem_cons.mpr (.inl zero)
        · exact List.mem_cons.mpr (.inr (List.mem_cons_of_mem _ member))
      by_cases active : cut ≤ n
      · simp only [rangeRepresentative, if_pos active]
        by_cases ordered : cut ≤ rangeRepresentative n rest
        · rwa [Nat.max_eq_right ordered]
        · rw [Nat.max_eq_left (by omega)]
          simp
      · simpa [rangeRepresentative, active] using keepRest

def RangeTest.containedIn (source target : RangeTest) : Bool :=
  (0 :: (source.cuts ++ target.cuts)).all fun n => !source.accepts n || target.accepts n

theorem RangeTest.containedIn_iff (source target : RangeTest) :
    source.containedIn target = true ↔
      ∀ n, source.accepts n = true → target.accepts n = true := by
  simp only [containedIn, List.all_eq_true]
  constructor
  · intro h n hs
    let cuts := source.cuts ++ target.cuts
    let r := rangeRepresentative n cuts
    have bounds := rangeRepresentative_bounds n cuts
    have sourceEq := source.accepts_eq_between_cuts r n bounds.1
      (fun c hc => bounds.2 c (List.mem_append_left _ hc))
    have targetEq := target.accepts_eq_between_cuts r n bounds.1
      (fun c hc => bounds.2 c (List.mem_append_right _ hc))
    have answer := h r (rangeRepresentative_mem n cuts)
    rw [sourceEq, targetEq, hs] at answer
    simpa using answer
  · intro h n _
    cases hs : source.accepts n
    · simp
    · simpa using h n hs

private def rangeLength : Ty → Option Nat
  | .uintRange n => some n
  | _ => none

private def rangeSubtypeTest : Ty → Option RangeTest
  | .uintRange n => some (.atMost n)
  | .base b => some (.constant (b == .uint))
  | _ => none

/-- The ranges above a lower bound: none above a type that is not a range. A range bound is left
untranslated. -/
private def rangeLowerTest : Ty → Option RangeTest
  | .uintRange _ | .refined .. => none
  | _ => some (.constant false)

def TypeKind.rangeTest : TypeKind → Option RangeTest
  | .everyType | .uintRanges => some (.constant true)
  | .candidates ds => some (.listed (ds.filterMap rangeLength))
  | .subtypesOf bound | .losslessSubtypesOf bound => rangeSubtypeTest bound
  | .losslessSupertypesOf bound => rangeLowerTest bound
  | .union a b =>
      match a.rangeTest, b.rangeTest with
      | some lhs, some rhs => some (.either lhs rhs)
      | _, _ => none
  | .intersection a b =>
      match a.rangeTest, b.rangeTest with
      | some lhs, some rhs => some (.both lhs rhs)
      | _, _ => none

theorem TypeKind.rangeTest_accepts {kind : TypeKind} {test : RangeTest}
    (translated : kind.rangeTest = some test) (n : Nat) :
    test.accepts n = admitsCheck kind (.uintRange n) := by
  induction kind generalizing test with
  | candidates ds =>
      cases translated
      have isRange (d : Ty) : rangeLength d = some n ↔ d = .uintRange n := by
        cases d <;> simp [rangeLength]
      apply Bool.eq_iff_iff.mpr
      simp only [RangeTest.accepts, admitsCheck, List.contains_eq_mem, decide_eq_true_eq,
        List.any_eq_true, List.mem_filterMap, Ty.beq_iff, isRange]
      constructor <;> rintro ⟨d, member, eq⟩ <;> exact ⟨d, member, eq.symm⟩
  | subtypesOf bound =>
      cases bound <;> simp [rangeTest, rangeSubtypeTest] at translated
      · subst test
        rename_i b
        cases b <;> simp [RangeTest.accepts, admitsCheck, subtypeCheck, Ty.peel]
      · subst test
        simp [RangeTest.accepts, admitsCheck, subtypeCheck]
  | losslessSubtypesOf bound =>
      cases bound <;> simp [rangeTest, rangeSubtypeTest] at translated
      · subst test
        rename_i b
        cases b <;> simp [RangeTest.accepts, admitsCheck, losslessCheck, subtypeCheck,
          forgetsNothing, Ty.isStructured, Ty.peel]
      · subst test
        simp [RangeTest.accepts, admitsCheck, losslessCheck, subtypeCheck, forgetsNothing,
          Ty.isStructured]
  | losslessSupertypesOf bound =>
      cases bound <;> simp [rangeTest, rangeLowerTest] at translated <;> subst test <;>
        simp [RangeTest.accepts, admitsCheck, losslessCheck, subtypeCheck, Ty.peel]
  | union a b ha hb =>
      cases ea : a.rangeTest <;> cases eb : b.rangeTest <;>
        simp [rangeTest, ea, eb] at translated
      subst test
      simp [RangeTest.accepts, admitsCheck, ha ea, hb eb]
  | intersection a b ha hb =>
      cases ea : a.rangeTest <;> cases eb : b.rangeTest <;>
        simp [rangeTest, ea, eb] at translated
      subst test
      simp [RangeTest.accepts, admitsCheck, ha ea, hb eb]
  | _ => cases translated <;> simp [RangeTest.accepts, admitsCheck]

theorem TypeKind.rangeContainment_iff {source target : TypeKind} {a b : RangeTest}
    (sa : source.rangeTest = some a) (tb : target.rangeTest = some b) :
    a.containedIn b = true ↔ ContainedIn (.intersection .uintRanges source) target := by
  rw [RangeTest.containedIn_iff]
  simp only [rangeTest_accepts sa, rangeTest_accepts tb, admitsCheck_iff_admits]
  constructor
  · intro h d hd
    cases hd with
    | intersection range member =>
        cases range with
        | uintRanges => exact h _ member
  · intro h n hn
    exact h _ (.intersection .uintRanges hn)

end CclFormal
