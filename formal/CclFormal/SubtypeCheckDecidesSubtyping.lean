import CclFormal.SubtypeChecker

/-!
# `subtypeCheck` decides `Subtyping`: soundness, completeness, the instance

`subtypeCheck_iff_subtyping` proves the executable checker decides exactly the declarative relation
in a theory `T`, given answers `ask` that decide `T` (`Theory.Decides`). `structCheck` decides
`StructurallyBelow` (`structCheck_iff`). Where the structural part holds, a point in the lhs's
leaves is in the rhs's exactly where it satisfies the range demands
(`StructurallyBelow.inLeaves_iff`), so `Within` is the entailment `withinCheck` asks
(`StructurallyBelow.within_iff_entails`). The deficit the checker tries first is sound in every
theory (`Theory.entails_deficit_iff`), so it never accepts what `T` refuses, and `ask` covers
what it leaves. The relation is therefore decidable in every theory whose question is, and every
`#guard` in `SubtypeChecker.lean` is a fact about `Subtyping Theory.free` (`freeAsk_decides`), not
just about the checker.
-/

namespace CclFormal

variable {T : Theory} {ask : Ask}

theorem kindOkBool_iff {k0 k1 : FunKind} : kindOkBool k0 k1 = true ↔ kindOk k0 k1 := by
  cases k0 <;> cases k1 <;> simp [kindOkBool, kindOk]

/-! ## Refinement layers -/

theorem Ty.leaves_peel (π : Path) : (t : Ty) → t.leaves π = t.peel.1.leaves π
  | .refined b _ => by simp only [Ty.leaves, Ty.peel]; exact Ty.leaves_peel π b
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .tuple _ | .openTuple _ | .record _
  | .variant _ => rfl

/-- A field's leaves are among its record's. -/
theorem Ty.leaves_sub_leavesFields {π : Path} {n : String} {t : Ty} :
    {a : List (String × Ty)} → (n, t) ∈ a → ∀ e ∈ t.leaves (π ++ [.name n]),
      e ∈ Ty.leavesFields π a
  | (m, u) :: a, hm, e, he => by
      simp only [Ty.leavesFields, List.mem_append]
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with h1 h2
        subst h1; subst h2
        exact .inl he
      · exact .inr (Ty.leaves_sub_leavesFields hmem e he)

theorem rangeDemandsAt_refined_left (π : Path) (b : Ty) (ps : List Predicate) (y : Ty) :
    rangeDemandsAt π (.refined b ps) y = rangeDemandsAt π b y := by
  rw [rangeDemandsAt.eq_def]

theorem rangeDemandsAt_refined_right (π : Path) (b : Ty) (ps : List Predicate) :
    (x : Ty) → rangeDemandsAt π x (.refined b ps) = rangeDemandsAt π x b
  | .refined b' ps' => by
      rw [rangeDemandsAt_refined_left, rangeDemandsAt_refined_left]
      exact rangeDemandsAt_refined_right π b ps b'
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .tuple _ | .openTuple _ | .record _
  | .variant _ => by rw [rangeDemandsAt.eq_def]

theorem structCheck_refined_left (b : Ty) (ps : List Predicate) (y : Ty) :
    structCheck ask (.refined b ps) y = structCheck ask b y := by
  rw [structCheck.eq_def]

theorem structCheck_refined_right (b : Ty) (ps : List Predicate) :
    (x : Ty) → structCheck ask x (.refined b ps) = structCheck ask x b
  | .refined b' ps' => by
      rw [structCheck_refined_left, structCheck_refined_left]
      exact structCheck_refined_right b ps b'
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .tuple _ | .openTuple _ | .record _
  | .variant _ => by rw [structCheck.eq_def]

/-! ## The structural part -/

theorem structSeq_iff :
    ∀ a b, structSeq ask a b = true ↔
      (b.length ≤ a.length ∧
        ∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
          structCheck ask t0 t1 = true)
  | a, [] => by simp [structSeq]
  | [], _ :: _ => by simp [structSeq]
  | t0 :: a, t1 :: b => by
      simp only [structSeq, Bool.and_eq_true, structSeq_iff a b, List.length_cons]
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
        refine ⟨hall 0 t0 t1 (by simp) (by simp), Nat.le_of_succ_le_succ hlen, ?_⟩
        intro j u0 u1 h0 h1
        exact hall (j + 1) u0 u1 (by simpa using h0) (by simpa using h1)

theorem structFields_iff (a : List (String × Ty)) :
    ∀ b, structFields ask a b = true ↔
      ((∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) ∧
        ∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 →
          structCheck ask t0 t1 = true)
  | [] => by simp [structFields]
  | (n1, t1) :: rest => by
      simp only [structFields, Bool.and_eq_true, structFields_iff a rest]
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

/-! ## The semantic part -/

/-- `withinCheck` decides the entailment it asks: the deficit's demands are entailed, and `ask`
decides the rest. -/
theorem withinCheck_iff (hask : T.Decides ask) (x y : Ty) :
    withinCheck ask x y = true ↔
      T.Entails x (x.liftedRefinements []) (y.liftedRefinements [] ++ rangeDemandsAt [] x y) := by
  unfold withinCheck
  simp only [Bool.or_eq_true, List.isEmpty_iff]
  constructor
  · rintro (hd | ha)
    · refine Theory.entails_deficit_iff.mp fun p _ _ => ?_
      rw [hd]
      rfl
    · exact Theory.entails_deficit_iff.mp ((hask _ _ _).mp ha)
  · intro h
    exact .inr ((hask _ _ _).mpr (Theory.entails_deficit_iff.mpr h))

/-- Where `x` is structurally below `y` at the path `π`, a point in `x`'s leaves there is in `y`'s
exactly where it satisfies the range demands of `y` on `x`. -/
theorem StructurallyBelow.inLeaves_iff {x y : Ty} (h : StructurallyBelow T x y) :
    ∀ (π : Path) (p : T.Point), (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
      ((∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2) ↔
        Predicate.allHold (T.atom p) (rangeDemandsAt π x y) = true) := by
  induction h with
  | base b =>
      intro π p hx
      rw [rangeDemandsAt.eq_def]
      cases b <;> exact ⟨fun _ => rfl, fun _ => hx⟩
  | @chain a b ha hb =>
      intro π p hx
      match a, b, ha, hb with
      | .base .int, .base .int, _, _ =>
          rw [rangeDemandsAt.eq_def]
          exact ⟨fun _ => rfl, fun _ => hx⟩
      | .base .int, .uintRange n, _, _ =>
          have hp : T.prim p π .int := hx _ (List.mem_singleton_self _)
          rw [rangeDemandsAt.eq_def]
          simp only [Ty.leaves, List.mem_singleton, forall_eq, rangeBoundAt]
          exact (T.allHold_rangeBound_iff p hp n).symm
      | .uintRange m, .base .int, _, _ =>
          have hm : T.below p π m := hx _ (List.mem_singleton_self _)
          rw [rangeDemandsAt.eq_def]
          simp only [Ty.leaves, List.mem_singleton, forall_eq]
          exact ⟨fun _ => rfl, fun _ => T.below_int hm⟩
      | .uintRange m, .uintRange n, _, _ =>
          have hm : T.below p π m := hx _ (List.mem_singleton_self _)
          rw [rangeDemandsAt.eq_def]
          simp only [Ty.leaves, List.mem_singleton, forall_eq]
          split
          · rename_i hnm
            exact (T.allHold_rangeBound_iff p (T.below_int hm) n).symm
          · rename_i hnm
            exact ⟨fun _ => rfl, fun _ => T.below_mono hm (by omega)⟩
  | dataSource s =>
      intro π p hx
      rw [rangeDemandsAt.eq_def]
      exact ⟨fun _ => rfl, fun _ => hx⟩
  | txn =>
      intro π p hx
      rw [rangeDemandsAt.eq_def]
      exact ⟨fun _ => rfl, fun _ => hx⟩
  | fnCompute =>
      intro π p _
      rw [rangeDemandsAt.eq_def]
      refine ⟨fun _ => rfl, fun _ e he => ?_⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | fnData =>
      intro π p _
      rw [rangeDemandsAt.eq_def]
      refine ⟨fun _ => rfl, fun _ e he => ?_⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | variant =>
      intro π p _
      rw [rangeDemandsAt.eq_def]
      refine ⟨fun _ => rfl, fun _ e he => ?_⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | @tuple a b hlen _ ih =>
      intro π p hx
      have := inLeavesSeq_iff a b 0 (by omega) (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
      rw [rangeDemandsAt.eq_def]
      exact this
  | @tupleOpen a b hlen _ ih =>
      intro π p hx
      have := inLeavesSeq_iff a b 0 hlen (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
      rw [rangeDemandsAt.eq_def]
      exact this
  | @openTuple a b hlen _ ih =>
      intro π p hx
      have := inLeavesSeq_iff a b 0 hlen (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
      rw [rangeDemandsAt.eq_def]
      exact this
  | @record a b hsome _ ih =>
      intro π p hx
      have := inLeavesFields_iff a b hsome (fun n t0 t1 hm hl => ih n t0 t1 hm hl) π p hx
      rw [rangeDemandsAt.eq_def]
      exact this
  | @refinedL b ps y _ ih =>
      intro π p hx
      rw [rangeDemandsAt_refined_left]
      exact ih π p hx
  | @refinedR x b ps _ ih =>
      intro π p hx
      rw [rangeDemandsAt_refined_right]
      exact ih π p hx
where
  /-- Positions from `i` on: the per-position statement, summed. -/
  inLeavesSeq_iff (a b : List Ty) (i : Nat) (hlen : b.length ≤ a.length)
      (ih : ∀ (j : Nat) t0 t1, a[j]? = some t0 → b[j]? = some t1 →
        ∀ (π : Path) (p : T.Point), (∀ e ∈ t0.leaves π, T.inLeaf p e.1 e.2) →
          ((∀ e ∈ t1.leaves π, T.inLeaf p e.1 e.2) ↔
            Predicate.allHold (T.atom p) (rangeDemandsAt π t0 t1) = true))
      (π : Path) (p : T.Point) (hx : ∀ e ∈ Ty.leavesSeq π i a, T.inLeaf p e.1 e.2) :
      (∀ e ∈ Ty.leavesSeq π i b, T.inLeaf p e.1 e.2) ↔
        Predicate.allHold (T.atom p) (rangeDemandsSeq π i a b) = true := by
    match a, b with
    | _, [] =>
        rw [rangeDemandsSeq.eq_def]
        simp only [Ty.leavesSeq, List.not_mem_nil, false_implies, implies_true, true_iff]
        try split
        all_goals rfl
    | [], _ :: _ => simp at hlen
    | t0 :: a', t1 :: b' =>
        rw [rangeDemandsSeq.eq_def]
        simp only [Ty.leavesSeq, List.mem_append, or_imp, forall_and,
          Predicate.allHold_append, Bool.and_eq_true] at hx ⊢
        refine and_congr (ih 0 t0 t1 rfl rfl _ p hx.1) ?_
        exact inLeavesSeq_iff a' b' (i + 1) (by simp at hlen; omega)
          (fun j u0 u1 h0 h1 => ih (j + 1) u0 u1 h0 h1) π p hx.2
  /-- Fields: each field `b` lists is the lhs's find-first field of its name. -/
  inLeavesFields_iff (a b : List (String × Ty))
      (hsome : ∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome)
      (ih : ∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 →
        ∀ (π : Path) (p : T.Point), (∀ e ∈ t0.leaves π, T.inLeaf p e.1 e.2) →
          ((∀ e ∈ t1.leaves π, T.inLeaf p e.1 e.2) ↔
            Predicate.allHold (T.atom p) (rangeDemandsAt π t0 t1) = true))
      (π : Path) (p : T.Point) (hx : ∀ e ∈ Ty.leavesFields π a, T.inLeaf p e.1 e.2) :
      (∀ e ∈ Ty.leavesFields π b, T.inLeaf p e.1 e.2) ↔
        Predicate.allHold (T.atom p) (rangeDemandsFields π a b) = true := by
    match b with
    | [] =>
        rw [rangeDemandsFields.eq_def]
        simp [Ty.leavesFields, Predicate.allHold]
    | (n, t1) :: rest =>
        obtain ⟨t0, hlk⟩ := Option.isSome_iff_exists.mp (hsome n t1 (List.mem_cons_self ..))
        have hx0 : ∀ e ∈ t0.leaves (π ++ [.name n]), T.inLeaf p e.1 e.2 :=
          fun e he => hx e (Ty.leaves_sub_leavesFields (lookupBy_mem hlk) e he)
        rw [rangeDemandsFields.eq_def]
        simp only [Ty.leavesFields, List.mem_append, or_imp, forall_and,
          Predicate.allHold_append, Bool.and_eq_true]
        split
        · rename_i u0 hu0
          rw [hlk] at hu0
          injection hu0 with hu0
          subst hu0
          refine and_congr (ih n t0 t1 (List.mem_cons_self ..) hlk _ p hx0) ?_
          exact inLeavesFields_iff a rest (fun m u hm => hsome m u (List.mem_cons_of_mem _ hm))
            (fun m u0 u1 hm hl => ih m u0 u1 (List.mem_cons_of_mem _ hm) hl) π p hx
        · rename_i hnone
          rw [hlk] at hnone
          exact absurd hnone (by simp)

/-- Where `x` is structurally below `y`, `Within x y` is the entailment `withinCheck` asks. -/
theorem StructurallyBelow.within_iff_entails {x y : Ty} (h : StructurallyBelow T x y) :
    T.Within x y ↔
      T.Entails x (x.liftedRefinements []) (y.liftedRefinements [] ++ rangeDemandsAt [] x y) := by
  constructor
  · intro hw p hp hH
    obtain ⟨hy, hHy⟩ := hw p hp hH
    rw [Predicate.allHold_append, hHy, (h.inLeaves_iff [] p hp).mp hy]
    rfl
  · intro he p hp hH
    have := he p hp hH
    rw [Predicate.allHold_append, Bool.and_eq_true] at this
    exact ⟨(h.inLeaves_iff [] p hp).mpr this.2, this.1⟩

/-! ## The checker decides the relation -/

theorem subtypeCheck_eq (x y : Ty) :
    subtypeCheck ask x y = (structCheck ask x y && withinCheck ask x y) := by
  rw [subtypeCheck.eq_def]

/-- A frame's edge from its structural derivation and an accepting semantic check. -/
theorem subtyping_of_parts (hask : T.Decides ask) {x y : Ty} (hs : StructurallyBelow T x y)
    (hw : withinCheck ask x y = true) : Subtyping T x y :=
  ⟨hs, hs.within_iff_entails.mpr ((withinCheck_iff hask x y).mp hw)⟩

theorem withinCheck_of_subtyping (hask : T.Decides ask) {x y : Ty} (h : Subtyping T x y) :
    withinCheck ask x y = true :=
  (withinCheck_iff hask x y).mpr (h.1.within_iff_entails.mp h.2)

/-- **Soundness** of the structural walk: an accepting run is a derivation. -/
theorem structurallyBelow_of_structCheck (hask : T.Decides ask) :
    ∀ (lhs rhs : Ty), structCheck ask lhs rhs = true → StructurallyBelow T lhs rhs
  | lhs, rhs, h => by
    rw [structCheck.eq_def] at h
    split at h
    -- Refinement layers, the lhs's first.
    · exact .refinedL (structurallyBelow_of_structCheck hask _ _ h)
    · exact .refinedR (structurallyBelow_of_structCheck hask _ _ h)
    -- Leaves.
    · exact eq_of_beq h ▸ .base _
    · exact .chain rfl rfl
    · exact .chain rfl rfl
    · exact .chain rfl rfl
    · exact eq_of_beq h ▸ .dataSource _
    · exact .txn
    -- Function edge: each component is a frame.
    · rename_i n0 k0 d0 c0 n1 k1 d1 c1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hok, hdom⟩, hcod⟩ := h
      rw [subtypeCheck_eq, Bool.and_eq_true] at hcod
      have hc := subtyping_of_parts hask
        (structurallyBelow_of_structCheck hask c0 c1 hcod.1) hcod.2
      split at hdom
      · -- data-data: invariant domains.
        rename_i hdd
        rw [Bool.and_eq_true] at hdd
        have hk0 : k0 = .data := by simpa using hdd.1
        have hk1 : k1 = .data := by simpa using hdd.2
        subst hk0; subst hk1
        rw [Bool.and_eq_true, subtypeCheck_eq, subtypeCheck_eq, Bool.and_eq_true,
          Bool.and_eq_true] at hdom
        have h1 := subtyping_of_parts hask
          (structurallyBelow_of_structCheck hask d1 d0 hdom.1.1) hdom.1.2
        have h2 := subtyping_of_parts hask
          (structurallyBelow_of_structCheck hask d0 d1 hdom.2.1) hdom.2.2
        exact .fnData h1.1 h1.2 h2.1 h2.2 hc.1 hc.2
      · rename_i hdd
        have hnd : ¬(k0 = .data ∧ k1 = .data) := by
          rintro ⟨rfl, rfl⟩
          exact hdd (by simp)
        rw [subtypeCheck_eq, Bool.and_eq_true] at hdom
        have h1 := subtyping_of_parts hask
          (structurallyBelow_of_structCheck hask d1 d0 hdom.1) hdom.2
        exact .fnCompute (kindOkBool_iff.mp hok) hnd h1.1 h1.2 hc.1 hc.2
    -- Closed tuples: equal widths, then position by position.
    · rename_i a b
      rw [Bool.and_eq_true] at h
      obtain ⟨-, hpt⟩ := (structSeq_iff a b).mp h.2
      refine .tuple (by simpa using h.1) fun i t0 t1 h0 h1 => ?_
      have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
      have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
      exact structurallyBelow_of_structCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- A closed tuple below an open one.
    · rename_i a b
      obtain ⟨hlen, hpt⟩ := (structSeq_iff a b).mp h
      refine .tupleOpen hlen fun i t0 t1 h0 h1 => ?_
      have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
      have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
      exact structurallyBelow_of_structCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- Two open tuples.
    · rename_i a b
      obtain ⟨hlen, hpt⟩ := (structSeq_iff a b).mp h
      refine .openTuple hlen fun i t0 t1 h0 h1 => ?_
      have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
      have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
      exact structurallyBelow_of_structCheck hask t0 t1 (hpt i t0 t1 h0 h1)
    -- Record.
    · rename_i a b
      obtain ⟨hsome, hsub⟩ := (structFields_iff a b).mp h
      refine .record hsome fun n t0 t1 hm hlk => ?_
      have hs0 := lookupBy_sizeOf hlk
      have hs1 : sizeOf t1 < sizeOf b := by
        have h' := List.sizeOf_lt_of_mem hm
        rw [Prod.mk.sizeOf_spec] at h'
        omega
      exact structurallyBelow_of_structCheck hask t0 t1 (hsub n t0 t1 hm hlk)
    -- Variant: each payload is a frame.
    · rename_i a b
      obtain ⟨hsome, hsub⟩ := (subtypeTags_iff b a).mp h
      have hpay : ∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → Subtyping T t0 t1 := by
        intro k t0 t1 hm hlk
        have hs1 := lookupBy_sizeOf hlk
        have hs0 : sizeOf t0 < sizeOf a := by
          have h' := List.sizeOf_lt_of_mem hm
          rw [Prod.mk.sizeOf_spec] at h'
          omega
        have hk := hsub k t0 t1 hm hlk
        rw [subtypeCheck_eq, Bool.and_eq_true] at hk
        exact subtyping_of_parts hask (structurallyBelow_of_structCheck hask t0 t1 hk.1) hk.2
      exact .variant hsome (fun k t0 t1 hm hlk => (hpay k t0 t1 hm hlk).1)
        (fun k t0 t1 hm hlk => (hpay k t0 t1 hm hlk).2)
    -- Mismatch.
    · exact absurd h (by simp)
termination_by lhs rhs _ => sizeOf lhs + sizeOf rhs
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals omega

/-- **Completeness** of the structural walk: a derivation makes it accept. -/
theorem structCheck_of_structurallyBelow (hask : T.Decides ask) {lhs rhs : Ty}
    (h : StructurallyBelow T lhs rhs) : structCheck ask lhs rhs = true := by
  induction h with
  | base b =>
      rw [structCheck.eq_def]
      simp
  | @chain a b ha hb =>
      match a, b, ha, hb with
      | .base .int, .base .int, _, _ | .base .int, .uintRange _, _, _
      | .uintRange _, .base .int, _, _ | .uintRange _, .uintRange _, _, _ =>
          rw [structCheck.eq_def] <;> simp
  | dataSource s =>
      rw [structCheck.eq_def]
      simp
  | txn => rw [structCheck.eq_def]
  | @fnCompute n0 n1 k0 k1 d0 c0 d1 c1 hok hnd hd hwd hc hwc ihd ihc =>
      have hdd : (k0 == FunKind.data && k1 == FunKind.data) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hk : k0 = .data
        · subst hk
          refine .inr ?_
          rw [Bool.eq_false_iff]
          intro hp
          exact hnd ⟨rfl, by simpa using hp⟩
        · exact .inl (by simpa using hk)
      rw [structCheck.eq_def]
      simp [hdd, kindOkBool_iff.mpr hok, subtypeCheck_eq, ihd, ihc,
        withinCheck_of_subtyping hask ⟨hd, hwd⟩, withinCheck_of_subtyping hask ⟨hc, hwc⟩]
  | @fnData n0 n1 d0 c0 d1 c1 h1 hw1 h2 hw2 hc hwc ih1 ih2 ihc =>
      rw [structCheck.eq_def]
      simp [kindOkBool, subtypeCheck_eq, ih1, ih2, ihc,
        withinCheck_of_subtyping hask ⟨h1, hw1⟩, withinCheck_of_subtyping hask ⟨h2, hw2⟩,
        withinCheck_of_subtyping hask ⟨hc, hwc⟩]
  | tuple hlen _ ih =>
      rw [structCheck.eq_def]
      simp only [Bool.and_eq_true]
      exact ⟨by simpa using hlen, (structSeq_iff _ _).mpr ⟨Nat.le_of_eq hlen.symm, ih⟩⟩
  | tupleOpen hlen _ ih =>
      rw [structCheck.eq_def]
      exact (structSeq_iff _ _).mpr ⟨hlen, ih⟩
  | openTuple hlen _ ih =>
      rw [structCheck.eq_def]
      exact (structSeq_iff _ _).mpr ⟨hlen, ih⟩
  | record hsome _ ih =>
      rw [structCheck.eq_def]
      exact (structFields_iff _ _).mpr ⟨hsome, ih⟩
  | variant hsome hs hw ih =>
      rw [structCheck.eq_def]
      refine (subtypeTags_iff _ _).mpr ⟨hsome, fun k t0 t1 hm hl => ?_⟩
      rw [subtypeCheck_eq, ih k t0 t1 hm hl,
        withinCheck_of_subtyping hask ⟨hs k t0 t1 hm hl, hw k t0 t1 hm hl⟩]
      rfl
  | refinedL _ ih =>
      rw [structCheck_refined_left]
      exact ih
  | refinedR _ ih =>
      rw [structCheck_refined_right]
      exact ih

theorem structCheck_iff (hask : T.Decides ask) (lhs rhs : Ty) :
    structCheck ask lhs rhs = true ↔ StructurallyBelow T lhs rhs :=
  ⟨structurallyBelow_of_structCheck hask lhs rhs, structCheck_of_structurallyBelow hask⟩

/-- The checker decides exactly the relation. -/
theorem subtypeCheck_iff_subtyping (hask : T.Decides ask) (lhs rhs : Ty) :
    subtypeCheck ask lhs rhs = true ↔ Subtyping T lhs rhs := by
  rw [subtypeCheck_eq, Bool.and_eq_true, structCheck_iff hask]
  exact ⟨fun h => subtyping_of_parts hask h.1 h.2,
    fun h => ⟨h.1, withinCheck_of_subtyping hask h⟩⟩

/-- **Soundness**: an accepting run of the checker is a derivation. -/
theorem subtyping_of_subtypeCheck (hask : T.Decides ask) (lhs rhs : Ty)
    (h : subtypeCheck ask lhs rhs = true) : Subtyping T lhs rhs :=
  (subtypeCheck_iff_subtyping hask lhs rhs).mp h

/-- **Completeness**: a derivation makes the checker accept. -/
theorem subtypeCheck_of_subtyping (hask : T.Decides ask) {lhs rhs : Ty}
    (h : Subtyping T lhs rhs) : subtypeCheck ask lhs rhs = true :=
  (subtypeCheck_iff_subtyping hask lhs rhs).mpr h

/-- **The concrete subtype relation is decidable** in a theory whose question is. -/
def Subtyping.decide (hask : T.Decides ask) (lhs rhs : Ty) : Decidable (Subtyping T lhs rhs) :=
  decidable_of_iff _ (subtypeCheck_iff_subtyping hask lhs rhs)

instance (lhs rhs : Ty) : Decidable (Subtyping Theory.free lhs rhs) :=
  Subtyping.decide freeAsk_decides lhs rhs

end CclFormal
