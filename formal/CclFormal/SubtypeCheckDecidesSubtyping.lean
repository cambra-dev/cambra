import CclFormal.SubtypeChecker

/-!
# `subtypeCheck` decides `Subtyping`: soundness, completeness, the instance

`subtypeCheck_iff_subtyping` proves the executable checker decides exactly the declarative relation
in a theory `T`, given answers `ask` that decide `T` (`Theory.Decides`). The deficit the checker
tries first is sound in every theory (`CoherentEntails_of_deficit_eq_nil`), so it never accepts what
`T` refuses, and `ask` covers what it leaves. The relation is therefore decidable in every theory
whose questions are, and every `#guard` in `SubtypeChecker.lean` is a fact about
`Subtyping Theory.free` (`freeAsk_decides`), not just about the checker.
-/

namespace CclFormal

variable {T : Theory} {ask : Ask}

theorem kindOkBool_iff {k0 k1 : FunKind} : kindOkBool k0 k1 = true ↔ kindOk k0 k1 := by
  cases k0 <;> cases k1 <;> simp [kindOkBool, kindOk]

theorem subtypeSeq_iff :
    ∀ a b, subtypeSeq ask a b = true ↔
      (b.length ≤ a.length ∧
        ∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
          subtypeCheck ask t0 t1 = true)
  | a, [] => by simp [subtypeSeq]
  | [], _ :: _ => by simp [subtypeSeq]
  | t0 :: a, t1 :: b => by
      simp only [subtypeSeq, Bool.and_eq_true, subtypeSeq_iff a b,
        List.length_cons]
      constructor
      · rintro ⟨h0, hlen, hrest⟩
        refine ⟨Nat.succ_le_succ hlen, ?_⟩
        intro i u0 u1 hu0 hu1
        match i with
        | 0 =>
            simp at hu0 hu1
            subst hu0; subst hu1
            exact h0
        | j + 1 =>
            simp at hu0 hu1
            exact hrest j u0 u1 hu0 hu1
      · intro ⟨hlen, hall⟩
        refine ⟨hall 0 t0 t1 (by simp) (by simp),
          Nat.le_of_succ_le_succ hlen, ?_⟩
        intro j u0 u1 h0 h1
        exact hall (j + 1) u0 u1 (by simpa using h0) (by simpa using h1)

theorem subtypeFields_iff (a : List (String × Ty)) :
    ∀ b, subtypeFields ask a b = true ↔
      ((∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) ∧
        ∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 →
          subtypeCheck ask t0 t1 = true)
  | [] => by simp [subtypeFields]
  | (n1, t1) :: rest => by
      simp only [subtypeFields, Bool.and_eq_true, subtypeFields_iff a rest]
      cases hlk : lookupBy a n1 with
      | none =>
          simp only [Bool.false_eq_true, false_and]
          constructor
          · exact fun h => h.elim
          · rintro ⟨hsome, _⟩
            have := hsome n1 t1 (List.mem_cons_self ..)
            rw [hlk] at this
            exact absurd this (by simp)
      | some t0 =>
          constructor
          · rintro ⟨h0, hsome, hsub⟩
            constructor
            · intro n u hm
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 h2
                subst h1
                rw [hlk]; rfl
              · exact hsome n u hmem
            · intro n u0 u1 hm hl
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 h2
                subst h1; subst h2
                rw [hlk] at hl
                injection hl with h
                subst h
                exact h0
              · exact hsub n u0 u1 hmem hl
          · rintro ⟨hsome, hsub⟩
            exact ⟨hsub n1 t0 t1 (List.mem_cons_self ..) hlk,
              fun n u hm => hsome n u (List.mem_cons_of_mem _ hm),
              fun n u0 u1 hm hl => hsub n u0 u1 (List.mem_cons_of_mem _ hm) hl⟩

theorem subtypeTags_iff (b : List (FieldKey × Ty)) :
    ∀ a, subtypeTags ask b a = true ↔
      ((∀ k t0, (k, t0) ∈ a → (lookupBy b k).isSome) ∧
        ∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 →
          subtypeCheck ask t0 t1 = true)
  | [] => by simp [subtypeTags]
  | (k0, t0) :: rest => by
      simp only [subtypeTags, Bool.and_eq_true, subtypeTags_iff b rest]
      cases hlk : lookupBy b k0 with
      | none =>
          simp only [Bool.false_eq_true, false_and]
          constructor
          · exact fun h => h.elim
          · rintro ⟨hsome, _⟩
            have := hsome k0 t0 (List.mem_cons_self ..)
            rw [hlk] at this
            exact absurd this (by simp)
      | some t1 =>
          constructor
          · rintro ⟨h0, hsome, hsub⟩
            constructor
            · intro k u hm
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 h2
                subst h1
                rw [hlk]; rfl
              · exact hsome k u hmem
            · intro k u0 u1 hm hl
              rcases List.mem_cons.mp hm with heq | hmem
              · injection heq with h1 h2
                subst h1; subst h2
                rw [hlk] at hl
                injection hl with h
                subst h
                exact h0
              · exact hsub k u0 u1 hmem hl
          · rintro ⟨hsome, hsub⟩
            exact ⟨hsub k0 t0 t1 (List.mem_cons_self ..) hlk,
              fun k u hm => hsome k u (List.mem_cons_of_mem _ hm),
              fun k u0 u1 hm hl => hsub k u0 u1 (List.mem_cons_of_mem _ hm) hl⟩

/-- **Soundness**: an accepting run of the checker is a derivation. -/
theorem subtyping_of_subtypeCheck (hask : T.Decides ask) :
    ∀ (lhs rhs : Ty),
      subtypeCheck ask lhs rhs = true → Subtyping T lhs rhs
  | lhs, rhs, h => by
    rw [subtypeCheck.eq_def] at h
    split at h
    -- Leaves.
    · exact eq_of_beq h ▸ Subtyping.base _
    · exact Subtyping.uintRange (of_decide_eq_true h)
    · exact Subtyping.uintRangeInt _
    · exact eq_of_beq h ▸ Subtyping.dataSource _
    · exact Subtyping.txn
    -- Function edge.
    · rename_i n0 k0 d0 c0 n1 k1 d1 c1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hok, hdom⟩, hcod⟩ := h
      have hcodS := subtyping_of_subtypeCheck hask c0 c1 hcod
      split at hdom
      · -- data-data: invariant domains.
        rename_i hdd
        rw [Bool.and_eq_true] at hdd
        have hk0 : k0 = .data := by simpa using hdd.1
        have hk1 : k1 = .data := by simpa using hdd.2
        subst hk0; subst hk1
        rw [Bool.and_eq_true] at hdom
        exact Subtyping.fnData
          (subtyping_of_subtypeCheck hask d1 d0 hdom.1)
          (subtyping_of_subtypeCheck hask d0 d1 hdom.2) hcodS
      · rename_i hdd
        have hnd : ¬(k0 = .data ∧ k1 = .data) := by
          rintro ⟨rfl, rfl⟩
          exact hdd (by simp)
        exact Subtyping.fnCompute (kindOkBool_iff.mp hok) hnd
          (subtyping_of_subtypeCheck hask d1 d0 hdom) hcodS
    -- Closed tuples: equal widths, then position by position.
    · rename_i a b
      rw [Bool.and_eq_true] at h
      obtain ⟨-, hpt⟩ := (subtypeSeq_iff a b).mp h.2
      refine Subtyping.tuple (by simpa using h.1) fun i t0 t1 h0 h1 => ?_
      have hm0 := List.mem_of_getElem? h0
      have hm1 := List.mem_of_getElem? h1
      have hs0 := List.sizeOf_lt_of_mem hm0
      have hs1 := List.sizeOf_lt_of_mem hm1
      exact subtyping_of_subtypeCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- A closed tuple below an open one.
    · rename_i a b
      obtain ⟨hlen, hpt⟩ := (subtypeSeq_iff a b).mp h
      refine Subtyping.tupleOpen hlen fun i t0 t1 h0 h1 => ?_
      have hm0 := List.mem_of_getElem? h0
      have hm1 := List.mem_of_getElem? h1
      have hs0 := List.sizeOf_lt_of_mem hm0
      have hs1 := List.sizeOf_lt_of_mem hm1
      exact subtyping_of_subtypeCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- Two open tuples.
    · rename_i a b
      obtain ⟨hlen, hpt⟩ := (subtypeSeq_iff a b).mp h
      refine Subtyping.openTuple hlen fun i t0 t1 h0 h1 => ?_
      have hm0 := List.mem_of_getElem? h0
      have hm1 := List.mem_of_getElem? h1
      have hs0 := List.sizeOf_lt_of_mem hm0
      have hs1 := List.sizeOf_lt_of_mem hm1
      exact subtyping_of_subtypeCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- Record.
    · rename_i a b
      obtain ⟨hsome, hsub⟩ := (subtypeFields_iff a b).mp h
      refine Subtyping.record hsome fun n t0 t1 hm hlk => ?_
      have hs0 := lookupBy_sizeOf hlk
      have hs1 : sizeOf t1 < sizeOf b := by
        have h' := List.sizeOf_lt_of_mem hm
        rw [Prod.mk.sizeOf_spec] at h'
        omega
      exact subtyping_of_subtypeCheck hask t0 t1 (hsub n t0 t1 hm hlk)
    -- Variant.
    · rename_i a b
      obtain ⟨hsome, hsub⟩ := (subtypeTags_iff b a).mp h
      refine Subtyping.variant hsome fun k t0 t1 hm hlk => ?_
      have hs1 := lookupBy_sizeOf hlk
      have hs0 : sizeOf t0 < sizeOf a := by
        have h' := List.sizeOf_lt_of_mem hm
        rw [Prod.mk.sizeOf_spec] at h'
        omega
      exact subtyping_of_subtypeCheck hask t0 t1 (hsub k t0 t1 hm hlk)
    -- Refinement arm / mismatch catch-all. `lhs`/`rhs` stay un-substituted
    -- here (the catch-all pins no constructors), which is exactly what
    -- `Subtyping.refined`'s generic conclusion wants.
    · split at h
      · exact absurd h (by simp)
      · rename_i hne
        have hguard : lhs.peel.2 ≠ [] ∨ rhs.peel.2 ≠ [] := by
          cases hl : lhs.peel.2 with
          | nil =>
              cases hr : rhs.peel.2 with
              | nil => exact absurd ⟨hl, hr⟩ hne
              | cons _ _ => exact .inr (by simp)
          | cons _ _ => exact .inl (by simp)
        split at h
        · rename_i hrd
          exact Subtyping.refinedRange rfl rfl hguard hrd ((hask.2 _ _ _ _ hrd).mp h)
        · rw [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨hent, hbase⟩ := h
          have hlt := Ty.peel_sum_lt lhs rhs hne
          refine Subtyping.refined rfl rfl hguard ?_
            (subtyping_of_subtypeCheck hask lhs.peel.1 rhs.peel.1 hbase)
          rcases hent with hdef | hent
          · exact Theory.Entails.of_coherent
              (CoherentEntails_of_deficit_eq_nil (by simpa using hdef))
          · exact (hask.1 _ _ _).mp hent
termination_by lhs rhs _ => sizeOf lhs + sizeOf rhs
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals first
    | omega
    | (simp at hsz; omega)

/-- **Completeness**: a derivation makes the checker accept. -/
theorem subtypeCheck_of_subtyping (hask : T.Decides ask) {lhs rhs : Ty}
    (h : Subtyping T lhs rhs) : subtypeCheck ask lhs rhs = true := by
  induction h with
  | base b => simp [subtypeCheck]
  | uintRange h => simp [subtypeCheck, h]
  | uintRangeInt n => simp [subtypeCheck]
  | dataSource s => simp [subtypeCheck]
  | txn => simp [subtypeCheck]
  | @fnCompute n0 n1 k0 k1 d0 c0 d1 c1 hok hnd hdom hcod ihdom ihcod =>
      have hdd : (k0 == FunKind.data && k1 == FunKind.data) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hk : k0 = .data
        · subst hk
          refine .inr ?_
          rw [Bool.eq_false_iff]
          intro hp
          exact hnd ⟨rfl, by simpa using hp⟩
        · exact .inl (by simpa using hk)
      simp only [subtypeCheck]
      simp [hdd, kindOkBool_iff.mpr hok, ihdom, ihcod]
  | @fnData n0 n1 d0 c0 d1 c1 hdom1 hdom2 hcod ih1 ih2 ihcod =>
      simp only [subtypeCheck]
      simp [kindOkBool, ih1, ih2, ihcod]
  | tuple hlen hpt ihpt =>
      simp only [subtypeCheck, Bool.and_eq_true]
      exact ⟨by simpa using hlen, (subtypeSeq_iff _ _).mpr ⟨Nat.le_of_eq hlen.symm, ihpt⟩⟩
  | tupleOpen hlen hpt ihpt =>
      simp only [subtypeCheck]
      exact (subtypeSeq_iff _ _).mpr ⟨hlen, ihpt⟩
  | openTuple hlen hpt ihpt =>
      simp only [subtypeCheck]
      exact (subtypeSeq_iff _ _).mpr ⟨hlen, ihpt⟩
  | record hsome hsub ihsub =>
      simp only [subtypeCheck]
      exact (subtypeFields_iff _ _).mpr ⟨hsome, ihsub⟩
  | variant hsome hsub ihsub =>
      simp only [subtypeCheck]
      exact (subtypeTags_iff _ _).mpr ⟨hsome, ihsub⟩
  | @refined lhs rhs lb lrefs rb rrefs hpl hpr hguard hent hbase ihbase =>
      -- The conclusion's sides are generic; every non-catch-all checker arm
      -- has both sides peeling to `(·, [])`, refuting the guard, and the
      -- catch-all's else-branch is supplied by the premises.
      rw [subtypeCheck.eq_def]
      split
      all_goals try
        (simp only [Ty.peel, Prod.mk.injEq] at hpl hpr
         obtain ⟨-, hl2⟩ := hpl
         obtain ⟨-, hr2⟩ := hpr
         subst hl2; subst hr2
         rcases hguard with hg | hg <;> exact absurd rfl hg)
      -- The catch-all: the dite's condition is false by the guard, and two bases one is below
      -- the other make no range demand.
      have hb : lhs.peel.1 = lb := by rw [hpl]
      have hb' : rhs.peel.1 = rb := by rw [hpr]
      have hnrd : rangeDemand lhs.peel.1 rhs.peel.1 = false := by
        rw [hb, hb']
        refine hbase.rangeDemand_eq_false ?_ ?_
        · rw [← hb]; exact Ty.peel_fst_not_refined lhs
        · rw [← hb']; exact Ty.peel_fst_not_refined rhs
      rw [dif_neg, if_neg (by simp [hnrd])]
      · simp only [Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨.inr ?_, ?_⟩
        · rw [hpl, hpr]
          exact (hask.1 _ _ _).mpr hent
        · rw [hb, hb']
          exact ihbase
      · rintro ⟨hl, hr⟩
        rw [hpl] at hl
        rw [hpr] at hr
        simp at hl hr
        subst hl; subst hr
        rcases hguard with hg | hg <;> exact absurd rfl hg
  | @refinedRange lhs rhs lb lrefs rb rrefs hpl hpr hguard hrd hent =>
      rw [subtypeCheck.eq_def]
      split
      all_goals try
        (simp only [Ty.peel, Prod.mk.injEq] at hpl hpr
         obtain ⟨-, hl2⟩ := hpl
         obtain ⟨-, hr2⟩ := hpr
         subst hl2; subst hr2
         rcases hguard with hg | hg <;> exact absurd rfl hg)
      have hrd' : rangeDemand lhs.peel.1 rhs.peel.1 = true := by rw [hpl, hpr]; exact hrd
      rw [dif_neg, if_pos hrd']
      · rw [hpl, hpr]
        exact (hask.2 _ _ _ _ hrd).mpr hent
      · rintro ⟨hl, hr⟩
        rw [hpl] at hl
        rw [hpr] at hr
        simp at hl hr
        subst hl; subst hr
        rcases hguard with hg | hg <;> exact absurd rfl hg

/-- The checker decides exactly the relation. -/
theorem subtypeCheck_iff_subtyping (hask : T.Decides ask) (lhs rhs : Ty) :
    subtypeCheck ask lhs rhs = true ↔ Subtyping T lhs rhs :=
  ⟨subtyping_of_subtypeCheck hask lhs rhs, subtypeCheck_of_subtyping hask⟩

/-- **The concrete subtype relation is decidable** in a theory whose two questions are. -/
def Subtyping.decide (hask : T.Decides ask) (lhs rhs : Ty) : Decidable (Subtyping T lhs rhs) :=
  decidable_of_iff _ (subtypeCheck_iff_subtyping hask lhs rhs)

instance (lhs rhs : Ty) : Decidable (Subtyping Theory.free lhs rhs) :=
  Subtyping.decide freeAsk_decides lhs rhs

end CclFormal
