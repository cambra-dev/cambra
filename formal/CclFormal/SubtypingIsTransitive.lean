import CclFormal.SubtypeCheckDecidesSubtyping

/-!
# Transitivity of the concrete subtype relation

`Subtyping` is transitive over any three types, in every theory (`subtyping_trans`). The semantic
part composes by `Theory.Within.trans`. The structural part composes on the peeled types
(`StructurallyBelow.peel_iff`), shape by shape, and each frame's components compose by
transitivity at a smaller size (`structurallyBelow_trans_aux`).

Refinements reference their binders by index (`Predicate.piBound`), so the relation carries no
environments, and two α-variant function types are the same term. The statement quantifies over the
three types alone (see `src/ccl/design/type-inference.md`, "Scoped inference variables: stored
fragments close against a telescope").
-/

namespace CclFormal

variable {T : Theory}

/-- De Morgan for a decidable conjunction (no Mathlib in this development). -/
theorem not_and_or' {a b : Prop} [Decidable a] (h : ¬(a ∧ b)) : ¬a ∨ ¬b := by
  by_cases ha : a
  · exact Or.inr fun hb => h ⟨ha, hb⟩
  · exact Or.inl ha

theorem one_le_sizeOf (t : Ty) : 1 ≤ sizeOf t := by
  cases t <;> simp <;> omega

/-- Bundled induction hypothesis: structural transitivity for anything smaller. -/
def StructuralTransIH (T : Theory) (n : Nat) : Prop :=
  ∀ (a b c : Ty), sizeOf a + sizeOf b + sizeOf c ≤ n →
    StructurallyBelow T a b → StructurallyBelow T b c → StructurallyBelow T a c

/-- The positional half of every tuple chain: the middle tuple lists at least the positions the
last one does, so each position of the outer pair composes through the middle one. -/
theorem positions_trans {n : Nat} (IH : StructuralTransIH T n) {as bs cs : List Ty}
    (hsz : sizeOf as + sizeOf bs + sizeOf cs ≤ n)
    (hlen2 : cs.length ≤ bs.length)
    (hpt1 : ∀ (i : Nat) t0 t1, as[i]? = some t0 → bs[i]? = some t1 → StructurallyBelow T t0 t1)
    (hpt2 : ∀ (i : Nat) t0 t1, bs[i]? = some t0 → cs[i]? = some t1 → StructurallyBelow T t0 t1) :
    ∀ (i : Nat) t0 t1, as[i]? = some t0 → cs[i]? = some t1 → StructurallyBelow T t0 t1 := by
  intro i t0 t1 h0 h1'
  have hi1 : i < cs.length := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h1'
    exact hlt
  have hi2 : i < bs.length := Nat.lt_of_lt_of_le hi1 hlen2
  have hb : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi2
  have s0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
  have sm := List.sizeOf_lt_of_mem (List.getElem_mem hi2)
  have s1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1')
  exact IH t0 bs[i] t1 (by omega) (hpt1 i t0 bs[i] h0 hb) (hpt2 i bs[i] t1 hb h1')

/-- The structural edge out of a leaf of the `Int` chain goes to another, on unrefined types. -/
theorem StructurallyBelow.inIntChain_right {y z : Ty} (h : StructurallyBelow T y z)
    (hy : inIntChain y = true) (hz : z.isRefined = false) : inIntChain z = true := by
  cases h <;> simp_all [inIntChain, Ty.isRefined]

/-- One step of structural transitivity on unrefined types, every component edge composing by the
hypothesis. -/
theorem unrefined_trans {n : Nat} (IH : StructuralTransIH T n) {x y z : Ty}
    (hsz : sizeOf x + sizeOf y + sizeOf z ≤ n + 1)
    (hx : x.isRefined = false) (hy : y.isRefined = false) (hz : z.isRefined = false)
    (h1 : StructurallyBelow T x y) (h2 : StructurallyBelow T y z) : StructurallyBelow T x z := by
  cases h1 with
  | refinedL _ => simp [Ty.isRefined] at hx
  | refinedR _ => simp [Ty.isRefined] at hy
  | chain ha hb => exact .chain ha (h2.inIntChain_right hb hz)
  | base b =>
      cases h2 with
      | base _ => exact .base b
      | chain ha hc => exact .chain ha hc
      | refinedR _ => simp [Ty.isRefined] at hz
  | dataSource s =>
      cases h2 with
      | dataSource _ => exact .dataSource s
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | txn =>
      cases h2 with
      | txn => exact .txn
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @fnCompute n0 n1 k0 k1 d0 c0 d1 c1 hok1 hnd1 hd1 hwd1 hc1 hwc1 =>
      cases h2 with
      | @fnCompute _ n2 _ k2 _ _ d2 c2 hok2 hnd2 hd2 hwd2 hc2 hwc2 =>
          simp only [Ty.fn.sizeOf_spec] at hsz
          refine .fnCompute (kindOk_trans hok1 hok2) ?_
            (IH d2 d1 d0 (by omega) hd2 hd1) (hwd2.trans hwd1)
            (IH c0 c1 c2 (by omega) hc1 hc2) (hwc1.trans hwc2)
          rintro ⟨rfl, rfl⟩
          cases k1 <;> simp_all [kindOk]
      | fnData =>
          cases k0 <;> simp_all [kindOk]
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @fnData n0 n1 d0 c0 d1 c1 hd1 hwd1 hd1' hwd1' hc1 hwc1 =>
      cases h2 with
      | fnCompute hok2 hnd2 =>
          rename_i k2 _ _ _ _
          cases k2 <;> simp_all [kindOk]
      | @fnData _ n2 _ _ d2 c2 hd2 hwd2 hd2' hwd2' hc2 hwc2 =>
          simp only [Ty.fn.sizeOf_spec] at hsz
          exact .fnData (IH d2 d1 d0 (by omega) hd2 hd1) (hwd2.trans hwd1)
            (IH d0 d1 d2 (by omega) hd1' hd2') (hwd1'.trans hwd2')
            (IH c0 c1 c2 (by omega) hc1 hc2) (hwc1.trans hwc2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @tuple a b hlen1 hpt1 =>
      cases h2 with
      | @tuple _ c hlen2 hpt2 =>
          simp only [Ty.tuple.sizeOf_spec] at hsz
          exact .tuple (hlen1.trans hlen2) (positions_trans IH (by omega) (by omega) hpt1 hpt2)
      | @tupleOpen _ c hlen2 hpt2 =>
          simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec] at hsz
          exact .tupleOpen (by omega) (positions_trans IH (by omega) hlen2 hpt1 hpt2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @tupleOpen a b hlen1 hpt1 =>
      cases h2 with
      | @openTuple _ c hlen2 hpt2 =>
          simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec] at hsz
          exact .tupleOpen (by omega) (positions_trans IH (by omega) hlen2 hpt1 hpt2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @openTuple a b hlen1 hpt1 =>
      cases h2 with
      | @openTuple _ c hlen2 hpt2 =>
          simp only [Ty.openTuple.sizeOf_spec] at hsz
          exact .openTuple (by omega) (positions_trans IH (by omega) hlen2 hpt1 hpt2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @record a b hsome1 hsub1 =>
      cases h2 with
      | @record _ c hsome2 hsub2 =>
          simp only [Ty.record.sizeOf_spec] at hsz
          refine .record (fun n t2 hm => ?_) (fun n t0 t2 hm hl0 => ?_)
          · obtain ⟨t1, hl1⟩ := Option.isSome_iff_exists.mp (hsome2 n t2 hm)
            exact hsome1 n t1 (lookupBy_mem hl1)
          · obtain ⟨t1, hl1⟩ := Option.isSome_iff_exists.mp (hsome2 n t2 hm)
            have s0 := lookupBy_sizeOf hl0
            have s1 := lookupBy_sizeOf hl1
            have s2 : sizeOf t2 < sizeOf c := by
              have h' := List.sizeOf_lt_of_mem hm
              rw [Prod.mk.sizeOf_spec] at h'
              omega
            exact IH t0 t1 t2 (by omega) (hsub1 n t0 t1 (lookupBy_mem hl1) hl0)
              (hsub2 n t1 t2 hm hl1)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
  | @variant a b hsome1 hsub1 hw1 =>
      cases h2 with
      | @variant _ c hsome2 hsub2 hw2 =>
          simp only [Ty.variant.sizeOf_spec] at hsz
          have step : ∀ k t0, (k, t0) ∈ a → ∃ t1, lookupBy b k = some t1 ∧ (k, t1) ∈ b :=
            fun k t0 hm => by
              obtain ⟨t1, hl1⟩ := Option.isSome_iff_exists.mp (hsome1 k t0 hm)
              exact ⟨t1, hl1, lookupBy_mem hl1⟩
          refine .variant (fun k t0 hm => ?_) (fun k t0 t2 hm hl2 => ?_)
            (fun k t0 t2 hm hl2 => ?_)
          · obtain ⟨t1, -, hm1⟩ := step k t0 hm
            exact hsome2 k t1 hm1
          · obtain ⟨t1, hl1, hm1⟩ := step k t0 hm
            have s0 : sizeOf t0 < sizeOf a := by
              have h' := List.sizeOf_lt_of_mem hm
              rw [Prod.mk.sizeOf_spec] at h'
              omega
            have s1 := lookupBy_sizeOf hl1
            have s2 := lookupBy_sizeOf hl2
            exact IH t0 t1 t2 (by omega) (hsub1 k t0 t1 hm hl1) (hsub2 k t1 t2 hm1 hl2)
          · obtain ⟨t1, hl1, hm1⟩ := step k t0 hm
            exact (hw1 k t0 t1 hm hl1).trans (hw2 k t1 t2 hm1 hl2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz

/-- Fuel-bounded structural transitivity. -/
theorem structurallyBelow_trans_aux : (n : Nat) → StructuralTransIH T n
  | 0 => fun a _ _ hsz _ _ => by have := one_le_sizeOf a; omega
  | n + 1 => fun x y z hsz h1 h2 => by
      rw [StructurallyBelow.peel_iff] at h1 h2 ⊢
      have := Ty.peel_fst_sizeOf_le x
      have := Ty.peel_fst_sizeOf_le y
      have := Ty.peel_fst_sizeOf_le z
      exact unrefined_trans (structurallyBelow_trans_aux n) (by omega)
        (Ty.peel_fst_not_refined x) (Ty.peel_fst_not_refined y) (Ty.peel_fst_not_refined z) h1 h2

theorem StructurallyBelow.trans {x y z : Ty} (h1 : StructurallyBelow T x y)
    (h2 : StructurallyBelow T y z) : StructurallyBelow T x z :=
  structurallyBelow_trans_aux _ x y z (Nat.le_refl _) h1 h2

/-- **Transitivity**: any chain of types composes. -/
theorem subtyping_trans {x y z : Ty} (h1 : Subtyping T x y) (h2 : Subtyping T y z) :
    Subtyping T x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## Claim order is not observable

`Type::Refinement` layers carry refinements whose order is an artifact of arrival, while the model
represents the refinements as a `List Predicate` so that `Ty.beq` stays propositional equality. The
relation reads a refinement list only as a conjunction (`Predicate.allHold`), which this section
proves rather than asserts: a list may be replaced by any list it is propositionally equivalent to
on either side of the relation. Reordering, duplicating, and widening by an entailed member are
instances (`PropEntails.of_subset`).
-/

theorem Theory.inBase_refined {p : T.Point} {b : Ty} {ps qs : List Predicate} :
    T.inBase p (.refined b ps) ↔ T.inBase p (.refined b qs) := by
  simp [Theory.inBase, Ty.leaves]

/-- A refinement layer's list replaced by one that entails it: the structural part reads no list. -/
theorem StructurallyBelow.refined_left {b z : Ty} {ps qs : List Predicate}
    (h : StructurallyBelow T (.refined b ps) z) : StructurallyBelow T (.refined b qs) z :=
  (StructurallyBelow.peel_iff (x := .refined b qs)).mpr
    ((StructurallyBelow.peel_iff (x := .refined b ps)).mp h)

theorem StructurallyBelow.refined_right {x b : Ty} {ps qs : List Predicate}
    (h : StructurallyBelow T x (.refined b ps)) : StructurallyBelow T x (.refined b qs) :=
  (StructurallyBelow.peel_iff (y := .refined b qs)).mpr
    ((StructurallyBelow.peel_iff (y := .refined b ps)).mp h)

/-- Strengthening the **supplied** refinements preserves the relation. -/
theorem subtyping_refinements_left {b z : Ty} {ps qs : List Predicate}
    (hsupp : PropEntails qs ps) (h : Subtyping T (.refined b ps) z) :
    Subtyping T (.refined b qs) z := by
  refine ⟨h.1.refined_left, fun p hp hq => h.2 p (Theory.inBase_refined.mp hp) ?_⟩
  rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, Bool.and_eq_true] at hq ⊢
  exact ⟨hsupp _ hq.1, hq.2⟩

/-- Weakening the **demanded** refinements preserves the relation. -/
theorem subtyping_refinements_right {x b : Ty} {ps qs : List Predicate}
    (hdem : PropEntails ps qs) (h : Subtyping T x (.refined b ps)) :
    Subtyping T x (.refined b qs) := by
  refine ⟨h.1.refined_right, fun p hp hX => ?_⟩
  obtain ⟨hy, hr⟩ := h.2 p hp hX
  refine ⟨Theory.inBase_refined.mp hy, ?_⟩
  rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, Bool.and_eq_true] at hr ⊢
  exact ⟨hdem _ hr.1, hr.2⟩

/-- **Claim order is not observable**: two propositionally equivalent refinement lists are
interchangeable on either side of the relation, so the arrival order two bounds happened to meet in
cannot reach typing. -/
theorem subtyping_refinements_perm {b z : Ty} {ps qs : List Predicate}
    (hequiv : propEquiv ps qs = true) :
    Subtyping T (.refined b ps) z ↔ Subtyping T (.refined b qs) z := by
  have hv := propEquiv_iff.mp hequiv
  exact ⟨subtyping_refinements_left fun v h => (hv v) ▸ h,
         subtyping_refinements_left fun v h => (hv v).symm ▸ h⟩

/-- The same, in demand position. -/
theorem subtyping_refinements_perm_right {x b : Ty} {ps qs : List Predicate}
    (hequiv : propEquiv ps qs = true) :
    Subtyping T x (.refined b ps) ↔ Subtyping T x (.refined b qs) := by
  have hv := propEquiv_iff.mp hequiv
  exact ⟨subtyping_refinements_right fun v h => (hv v).symm ▸ h,
         subtyping_refinements_right fun v h => (hv v) ▸ h⟩

end CclFormal
