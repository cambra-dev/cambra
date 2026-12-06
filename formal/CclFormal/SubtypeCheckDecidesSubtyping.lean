import CclFormal.SubtypeChecker

/-!
# `subtypeCheck` decides `Subtyping`: soundness, completeness, the instance

`subtypeCheck_iff_subtyping` proves the executable checker decides exactly the declarative relation
in a theory `T`, in every context, given answers `ask` that decide `T` (`Theory.Decides`).
`structCheck` decides `StructurallyBelow` at every mode (`structCheck_iff`). Where the structural part holds, a point in the lhs's
leaves is in the rhs's exactly where it satisfies the range demands
(`StructurallyBelow.inLeaves_iff`), so `Within` is the entailment `withinCheck` asks
(`StructurallyBelow.within_iff_entails`). The deficit the checker tries first is sound in every
theory (`Theory.entails_deficit_iff`), so it never accepts what `T` refuses, and `ask` covers
what it leaves. The relation is therefore decidable in every theory whose question is, and every
`#guard` in `SubtypeChecker.lean` is a fact about `Subtyping Theory.free` (`freeAsk_decides`), not
just about the checker.
-/

namespace CclFormal

variable {T : Theory} {ask : Ask} {Δ : List Binder} {m : Option Path}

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

theorem rangeDemandsAt_peel_left (π : Path) : (x y : Ty) →
    rangeDemandsAt π x y = rangeDemandsAt π x.peel.1 y
  | .refined b ps, y => by
      rw [rangeDemandsAt_refined_left]
      exact rangeDemandsAt_peel_left π b y
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ | .fn .., _ | .tuple _, _
  | .openTuple _, _ | .record _, _ | .variant _, _ => rfl

theorem rangeDemandsAt_peel_right (π : Path) (x : Ty) : (y : Ty) →
    rangeDemandsAt π x y = rangeDemandsAt π x y.peel.1
  | .refined b ps => by
      rw [rangeDemandsAt_refined_right]
      exact rangeDemandsAt_peel_right π x b
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .tuple _ | .openTuple _ | .record _
  | .variant _ => rfl

/-- The range demands read only the two sides' peeled shapes. -/
theorem rangeDemandsAt_peel (π : Path) (x y : Ty) :
    rangeDemandsAt π x y = rangeDemandsAt π x.peel.1 y.peel.1 := by
  rw [rangeDemandsAt_peel_left, rangeDemandsAt_peel_right]

theorem Ty.sizeOf_le_of_peel {x c : Ty} (h : x.peel.1 = c) : sizeOf c ≤ sizeOf x :=
  h ▸ Ty.peel_fst_sizeOf_le x

theorem structCheck_of_leaf {x y : Ty} (hx : x.peel.1.isProduct = false) :
    structCheck ask Δ m x y = leafCheck ask Δ x.peel.1 y.peel.1 := by
  rw [structCheck.eq_def, if_neg (by simp [hx])]

theorem structCheck_of_product {x y : Ty} (hx : x.peel.1.isProduct = true) :
    structCheck ask Δ m x y = productCheck ask Δ m x x.peel.1 y.peel.1 := by
  rw [structCheck.eq_def, if_pos hx]

/-- A structural edge between two sides that are no products, from one between their peels. -/
theorem StructurallyBelow.of_peels {x y a b : Ty} (hx : x.peel.1 = a) (hy : y.peel.1 = b)
    (ha : a.isProduct = false) (hb : b.isProduct = false) (h : StructurallyBelow T Δ m a b) :
    StructurallyBelow T Δ m x y := by
  subst hx hy
  exact .of_peel_left ha (.of_peel_right hb h)

/-! ## The structural part -/

theorem structSeq_iff (x : Ty) :
    ∀ i a b, structSeq ask Δ m x i a b = true ↔
      (b.length ≤ a.length ∧
        ∀ (j : Nat) t0 t1, a[j]? = some t0 → b[j]? = some t1 →
          structCheck ask (positionContext Δ x m (i + j)) (partMode m (.idx (i + j))) t0 t1 = true)
  | i, a, [] => by simp [structSeq]
  | i, [], _ :: _ => by simp [structSeq]
  | i, t0 :: a, t1 :: b => by
      simp only [structSeq, Bool.and_eq_true, structSeq_iff x (i + 1) a b, List.length_cons]
      constructor
      · rintro ⟨h0, hlen, hrest⟩
        refine ⟨Nat.succ_le_succ hlen, ?_⟩
        intro j u0 u1 hu0 hu1
        match j with
        | 0 =>
            simp at hu0 hu1
            subst hu0; subst hu1
            exact h0
        | j + 1 =>
            simp at hu0 hu1
            have := hrest j u0 u1 hu0 hu1
            rwa [show i + 1 + j = i + (j + 1) by omega] at this
      · intro ⟨hlen, hall⟩
        refine ⟨hall 0 t0 t1 (by simp) (by simp), Nat.le_of_succ_le_succ hlen, ?_⟩
        intro j u0 u1 h0 h1
        have := hall (j + 1) u0 u1 (by simpa using h0) (by simpa using h1)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-- The positions from the first. -/
theorem structSeq_zero_iff (x : Ty) (a b : List Ty) :
    structSeq ask Δ m x 0 a b = true ↔
      (b.length ≤ a.length ∧
        ∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
          structCheck ask (positionContext Δ x m i) (partMode m (.idx i)) t0 t1 = true) := by
  rw [structSeq_iff x 0 a b]
  simp only [Nat.zero_add]

theorem structFields_iff (x : Ty) (a : List (String × Ty)) :
    ∀ b, structFields ask Δ m x a b = true ↔
      ((∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) ∧
        ∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 →
          structCheck ask (partsContext Δ x m) (partMode m (.name n)) t0 t1 = true)
  | [] => by simp [structFields]
  | (n1, t1) :: rest => by
      simp only [structFields, Bool.and_eq_true, structFields_iff x a rest]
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
    ∀ a, subtypeTags ask Δ b a = true ↔
      ((∀ k t0, (k, t0) ∈ a → (lookupBy b k).isSome) ∧
        ∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 →
          subtypeCheck ask Δ t0 t1 = true)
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

/-- An accepting `withinCheck` is the entailment it asks, for an `ask` that answers `true` only where
`T` entails: the deficit's demands are entailed, and `ask` proves the rest. -/
theorem withinCheck_sound (hask : T.Answers ask) {x y : Ty} (h : withinCheck ask Δ x y = true) :
    T.Entails Δ x (x.liftedRefinements []) (y.liftedRefinements [] ++ rangeDemandsAt [] x y) := by
  unfold withinCheck at h
  simp only [Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with hd | ha
  · refine Theory.entails_deficit_iff.mp fun p _ _ _ => ?_
    rw [hd]
    rfl
  · exact Theory.entails_deficit_iff.mp (hask _ _ _ _ ha)

/-- `withinCheck` decides the entailment it asks: the deficit's demands are entailed, and `ask`
decides the rest. -/
theorem withinCheck_iff (hask : T.Decides ask) (x y : Ty) :
    withinCheck ask Δ x y = true ↔
      T.Entails Δ x (x.liftedRefinements []) (y.liftedRefinements [] ++ rangeDemandsAt [] x y) := by
  refine ⟨withinCheck_sound hask.answers, fun h => ?_⟩
  unfold withinCheck
  simp only [Bool.or_eq_true, List.isEmpty_iff]
  exact .inr ((hask _ _ _ _).mpr (Theory.entails_deficit_iff.mpr h))

/-- Where `x` is structurally below `y` at the path `π`, a point in `x`'s leaves there is in `y`'s
exactly where it satisfies the range demands of `y` on `x`. -/
theorem StructurallyBelow.inLeaves_iff {x y : Ty} (h : StructurallyBelow T Δ m x y) :
    ∀ (π : Path) (p : T.Point), (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
      ((∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2) ↔
        Predicate.allHold (T.atom p) (rangeDemandsAt π x y) = true) := by
  induction h with
  | base b =>
      intro π p hx
      rw [rangeDemandsAt.eq_def]
      cases b <;> exact ⟨fun _ => rfl, fun _ => hx⟩
  | @chain _ _ a b ha hb =>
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
  | @tuple _ _ x y a b hx' hy' hlen _ ih =>
      intro π p hx
      rw [Ty.leaves_peel, hx'] at hx
      rw [Ty.leaves_peel π y, hy', rangeDemandsAt_peel, hx', hy', rangeDemandsAt.eq_def]
      exact inLeavesSeq_iff a b 0 (by omega) (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
  | @tupleOpen _ _ x y a b hx' hy' hlen _ ih =>
      intro π p hx
      rw [Ty.leaves_peel, hx'] at hx
      rw [Ty.leaves_peel π y, hy', rangeDemandsAt_peel, hx', hy', rangeDemandsAt.eq_def]
      exact inLeavesSeq_iff a b 0 hlen (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
  | @openTuple _ _ x y a b hx' hy' hlen _ ih =>
      intro π p hx
      rw [Ty.leaves_peel, hx'] at hx
      rw [Ty.leaves_peel π y, hy', rangeDemandsAt_peel, hx', hy', rangeDemandsAt.eq_def]
      exact inLeavesSeq_iff a b 0 hlen (fun i t0 t1 h0 h1 => ih i t0 t1 h0 h1) π p hx
  | @record _ _ x y a b hx' hy' hsome _ ih =>
      intro π p hx
      rw [Ty.leaves_peel, hx'] at hx
      rw [Ty.leaves_peel π y, hy', rangeDemandsAt_peel, hx', hy', rangeDemandsAt.eq_def]
      exact inLeavesFields_iff a b hsome (fun n t0 t1 hm hl => ih n t0 t1 hm hl) π p hx
  | @refinedL _ _ b ps y _ _ ih =>
      intro π p hx
      rw [rangeDemandsAt_refined_left]
      exact ih π p hx
  | @refinedR _ _ x b ps _ _ ih =>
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
theorem StructurallyBelow.within_iff_entails {x y : Ty} (h : StructurallyBelow T Δ m x y) :
    T.Within Δ x y ↔
      T.Entails Δ x (x.liftedRefinements []) (y.liftedRefinements [] ++ rangeDemandsAt [] x y) := by
  simp only [Theory.Entails, Theory.Within, Ty.refinementsIn, List.map_append,
    rangeDemandsAt_relocate, Predicate.allHold_append, Bool.and_eq_true]
  constructor
  · intro hw p hΔ hp hH
    obtain ⟨hy, hHy⟩ := hw p hΔ hp hH
    exact ⟨hHy, (h.inLeaves_iff [] p hp).mp hy⟩
  · intro he p hΔ hp hH
    have := he p hΔ hp hH
    exact ⟨(h.inLeaves_iff [] p hp).mpr this.2, this.1⟩

/-! ## The checker decides the relation -/

theorem subtypeCheck_eq (x y : Ty) :
    subtypeCheck ask Δ x y = (structCheck ask Δ none x y && withinCheck ask Δ x y) := by
  rw [subtypeCheck.eq_def]

/-- An edge from its structural derivation and an accepting semantic check, for an `ask` that answers
`true` only where `T` entails. -/
theorem subtyping_of_parts (hask : T.Answers ask) {x y : Ty}
    (hs : StructurallyBelow T Δ none x y) (hw : withinCheck ask Δ x y = true) :
    Subtyping T Δ x y :=
  ⟨hs, hs.within_iff_entails.mpr (withinCheck_sound hask hw)⟩

theorem withinCheck_of_subtyping (hask : T.Decides ask) {x y : Ty} (h : Subtyping T Δ x y) :
    withinCheck ask Δ x y = true :=
  (withinCheck_iff hask x y).mpr (h.1.within_iff_entails.mp h.2)

/-- **Soundness** of the structural walk: an accepting run is a derivation. It needs only that each
`true` the checker is told is an entailment of the theory (`Theory.Answers`): a refusal never makes
the checker accept. -/
theorem structurallyBelow_of_structCheck (hask : T.Answers ask) :
    ∀ (Δ : List Binder) (m : Option Path) (lhs rhs : Ty), structCheck ask Δ m lhs rhs = true →
      StructurallyBelow T Δ m lhs rhs
  | Δ, m, lhs, rhs, h => by
    by_cases hprod : lhs.peel.1.isProduct = true
    · rw [structCheck_of_product hprod] at h
      rw [productCheck.eq_def] at h
      split at h
      -- Closed tuples: equal widths, then position by position.
      · rename_i a b hx hy
        have hsl : 1 + sizeOf a ≤ sizeOf lhs := by simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf b ≤ sizeOf rhs := by simpa using Ty.sizeOf_le_of_peel hy
        rw [Bool.and_eq_true] at h
        obtain ⟨-, hpt⟩ := (structSeq_zero_iff lhs a b).mp h.2
        refine .tuple hx hy (by simpa using h.1) fun i t0 t1 h0 h1 => ?_
        have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
        have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
        exact structurallyBelow_of_structCheck hask _ _ t0 t1 (hpt i t0 t1 h0 h1)
      -- A closed tuple below an open one.
      · rename_i a b hx hy
        have hsl : 1 + sizeOf a ≤ sizeOf lhs := by simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf b ≤ sizeOf rhs := by simpa using Ty.sizeOf_le_of_peel hy
        obtain ⟨hlen, hpt⟩ := (structSeq_zero_iff lhs a b).mp h
        refine .tupleOpen hx hy hlen fun i t0 t1 h0 h1 => ?_
        have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
        have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
        exact structurallyBelow_of_structCheck hask _ _ t0 t1 (hpt i t0 t1 h0 h1)
      -- Two open tuples.
      · rename_i a b hx hy
        have hsl : 1 + sizeOf a ≤ sizeOf lhs := by simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf b ≤ sizeOf rhs := by simpa using Ty.sizeOf_le_of_peel hy
        obtain ⟨hlen, hpt⟩ := (structSeq_zero_iff lhs a b).mp h
        refine .openTuple hx hy hlen fun i t0 t1 h0 h1 => ?_
        have hs0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
        have hs1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
        exact structurallyBelow_of_structCheck hask _ _ t0 t1 (hpt i t0 t1 h0 h1)
      -- Record.
      · rename_i a b hx hy
        have hsl : 1 + sizeOf a ≤ sizeOf lhs := by simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf b ≤ sizeOf rhs := by simpa using Ty.sizeOf_le_of_peel hy
        obtain ⟨hsome, hsub⟩ := (structFields_iff lhs a b).mp h
        refine .record hx hy hsome fun n t0 t1 hm hlk => ?_
        have hs0 := lookupBy_sizeOf hlk
        have hs1 : sizeOf t1 < sizeOf b := by
          have h' := List.sizeOf_lt_of_mem hm
          rw [Prod.mk.sizeOf_spec] at h'
          omega
        exact structurallyBelow_of_structCheck hask _ _ t0 t1 (hsub n t0 t1 hm hlk)
      -- Mismatch.
      · exact absurd h (by simp)
    · have hprod' : lhs.peel.1.isProduct = false := by simpa using hprod
      rw [structCheck_of_leaf hprod', leafCheck.eq_def] at h
      split at h
      -- Leaves.
      · rename_i a b hx hy
        exact .of_peels hx hy rfl rfl (eq_of_beq h ▸ .base _)
      · rename_i hx hy
        exact .of_peels hx hy rfl rfl (.chain rfl rfl)
      · rename_i hx hy
        exact .of_peels hx hy rfl rfl (.chain rfl rfl)
      · rename_i hx hy
        exact .of_peels hx hy rfl rfl (.chain rfl rfl)
      · rename_i a b hx hy
        exact .of_peels hx hy rfl rfl (eq_of_beq h ▸ .dataSource _)
      · rename_i hx hy
        exact .of_peels hx hy rfl rfl .txn
      -- Function edge: each component is an edge of its own.
      · rename_i n0 k0 d0 c0 n1 k1 d1 c1 hx hy
        have hsl : 1 + sizeOf n0 + sizeOf k0 + sizeOf d0 + sizeOf c0 ≤ sizeOf lhs := by
          simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf n1 + sizeOf k1 + sizeOf d1 + sizeOf c1 ≤ sizeOf rhs := by
          simpa using Ty.sizeOf_le_of_peel hy
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨⟨hok, hdom⟩, hcod⟩ := h
        rw [subtypeCheck_eq, Bool.and_eq_true] at hcod
        have hc := subtyping_of_parts hask
          (structurallyBelow_of_structCheck hask _ _ c0 c1 hcod.1) hcod.2
        refine .of_peels hx hy rfl rfl ?_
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
            (structurallyBelow_of_structCheck hask _ _ d1 d0 hdom.1.1) hdom.1.2
          have h2 := subtyping_of_parts hask
            (structurallyBelow_of_structCheck hask _ _ d0 d1 hdom.2.1) hdom.2.2
          exact .fnData h1.1 h1.2 h2.1 h2.2 hc.1 hc.2
        · rename_i hdd
          have hnd : ¬(k0 = .data ∧ k1 = .data) := by
            rintro ⟨rfl, rfl⟩
            exact hdd (by simp)
          rw [subtypeCheck_eq, Bool.and_eq_true] at hdom
          have h1 := subtyping_of_parts hask
            (structurallyBelow_of_structCheck hask _ _ d1 d0 hdom.1) hdom.2
          exact .fnCompute (kindOkBool_iff.mp hok) hnd h1.1 h1.2 hc.1 hc.2
      -- Variant: each payload is an edge of its own.
      · rename_i a b hx hy
        have hsl : 1 + sizeOf a ≤ sizeOf lhs := by simpa using Ty.sizeOf_le_of_peel hx
        have hsr : 1 + sizeOf b ≤ sizeOf rhs := by simpa using Ty.sizeOf_le_of_peel hy
        obtain ⟨hsome, hsub⟩ := (subtypeTags_iff b a).mp h
        have hpay : ∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → Subtyping T Δ t0 t1 := by
          intro k t0 t1 hm hlk
          have hs1 := lookupBy_sizeOf hlk
          have hs0 : sizeOf t0 < sizeOf a := by
            have h' := List.sizeOf_lt_of_mem hm
            rw [Prod.mk.sizeOf_spec] at h'
            omega
          have hk := hsub k t0 t1 hm hlk
          rw [subtypeCheck_eq, Bool.and_eq_true] at hk
          exact subtyping_of_parts hask
            (structurallyBelow_of_structCheck hask _ _ t0 t1 hk.1) hk.2
        exact .of_peels hx hy rfl rfl (.variant hsome (fun k t0 t1 hm hlk => (hpay k t0 t1 hm hlk).1)
          (fun k t0 t1 hm hlk => (hpay k t0 t1 hm hlk).2))
      -- Mismatch.
      · exact absurd h (by simp)
termination_by _ _ lhs rhs _ => sizeOf lhs + sizeOf rhs
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- **Completeness** of the structural walk: a derivation makes it accept. -/
theorem structCheck_of_structurallyBelow (hask : T.Decides ask) {lhs rhs : Ty}
    (h : StructurallyBelow T Δ m lhs rhs) : structCheck ask Δ m lhs rhs = true := by
  induction h with
  | base b =>
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      simp [Ty.peel]
  | @chain _ _ a b ha hb =>
      rw [structCheck_of_leaf (Ty.isProduct_peel_of_inIntChain ha)]
      match a, b, ha, hb with
      | .base .int, .base .int, _, _ | .base .int, .uintRange _, _, _
      | .uintRange _, .base .int, _, _ | .uintRange _, .uintRange _, _, _ =>
          rw [leafCheck.eq_def] <;> simp [Ty.peel]
  | dataSource s =>
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      simp [Ty.peel]
  | txn =>
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      simp [Ty.peel]
  | @fnCompute _ _ n0 n1 k0 k1 d0 c0 d1 c1 hok hnd hd hwd hc hwc ihd ihc =>
      have hdd : (k0 == FunKind.data && k1 == FunKind.data) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hk : k0 = .data
        · subst hk
          refine .inr ?_
          rw [Bool.eq_false_iff]
          intro hp
          exact hnd ⟨rfl, by simpa using hp⟩
        · exact .inl (by simpa using hk)
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      simp [Ty.peel, hdd, kindOkBool_iff.mpr hok, subtypeCheck_eq, ihd, ihc,
        withinCheck_of_subtyping hask ⟨hd, hwd⟩, withinCheck_of_subtyping hask ⟨hc, hwc⟩]
  | @fnData _ _ n0 n1 d0 c0 d1 c1 h1 hw1 h2 hw2 hc hwc ih1 ih2 ihc =>
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      simp [Ty.peel, kindOkBool, subtypeCheck_eq, ih1, ih2, ihc,
        withinCheck_of_subtyping hask ⟨h1, hw1⟩, withinCheck_of_subtyping hask ⟨h2, hw2⟩,
        withinCheck_of_subtyping hask ⟨hc, hwc⟩]
  | @tuple _ _ x y a b hx hy hlen _ ih =>
      rw [structCheck_of_product (by rw [hx]; rfl), hx, hy, productCheck.eq_def]
      simp only [Bool.and_eq_true]
      exact ⟨by simpa using hlen, (structSeq_zero_iff x _ _).mpr ⟨Nat.le_of_eq hlen.symm, ih⟩⟩
  | @tupleOpen _ _ x y a b hx hy hlen _ ih =>
      rw [structCheck_of_product (by rw [hx]; rfl), hx, hy, productCheck.eq_def]
      exact (structSeq_zero_iff x _ _).mpr ⟨hlen, ih⟩
  | @openTuple _ _ x y a b hx hy hlen _ ih =>
      rw [structCheck_of_product (by rw [hx]; rfl), hx, hy, productCheck.eq_def]
      exact (structSeq_zero_iff x _ _).mpr ⟨hlen, ih⟩
  | @record _ _ x y a b hx hy hsome _ ih =>
      rw [structCheck_of_product (by rw [hx]; rfl), hx, hy, productCheck.eq_def]
      exact (structFields_iff x _ _).mpr ⟨hsome, ih⟩
  | variant hsome hs hw ih =>
      rw [structCheck_of_leaf rfl, leafCheck.eq_def]
      refine (subtypeTags_iff _ _).mpr ⟨hsome, fun k t0 t1 hm hl => ?_⟩
      rw [subtypeCheck_eq, ih k t0 t1 hm hl,
        withinCheck_of_subtyping hask ⟨hs k t0 t1 hm hl, hw k t0 t1 hm hl⟩]
      rfl
  | refinedL hp _ ih =>
      rw [structCheck_of_leaf hp] at ih
      rw [structCheck_of_leaf (x := .refined _ _) hp]
      exact ih
  | refinedR hp hsub ih =>
      have hx := hsub.isProduct_peel
      rw [hp] at hx
      rw [structCheck_of_leaf hx] at ih ⊢
      exact ih

theorem structCheck_iff (hask : T.Decides ask) (lhs rhs : Ty) :
    structCheck ask Δ m lhs rhs = true ↔ StructurallyBelow T Δ m lhs rhs :=
  ⟨structurallyBelow_of_structCheck hask.answers Δ m lhs rhs, structCheck_of_structurallyBelow hask⟩

/-- The checker decides exactly the relation. -/
theorem subtypeCheck_iff_subtyping (hask : T.Decides ask) (lhs rhs : Ty) :
    subtypeCheck ask Δ lhs rhs = true ↔ Subtyping T Δ lhs rhs := by
  rw [subtypeCheck_eq, Bool.and_eq_true, structCheck_iff hask]
  exact ⟨fun h => subtyping_of_parts hask.answers h.1 h.2,
    fun h => ⟨h.1, withinCheck_of_subtyping hask h⟩⟩

/-- **Soundness**: an accepting run of the checker is a derivation, for an `ask` that answers `true`
only where `T` entails (`Theory.Answers`). -/
theorem subtyping_of_subtypeCheck (hask : T.Answers ask) (lhs rhs : Ty)
    (h : subtypeCheck ask Δ lhs rhs = true) : Subtyping T Δ lhs rhs := by
  rw [subtypeCheck_eq, Bool.and_eq_true] at h
  exact subtyping_of_parts hask (structurallyBelow_of_structCheck hask Δ none lhs rhs h.1) h.2

/-- **Completeness**: a derivation makes the checker accept. -/
theorem subtypeCheck_of_subtyping (hask : T.Decides ask) {lhs rhs : Ty}
    (h : Subtyping T Δ lhs rhs) : subtypeCheck ask Δ lhs rhs = true :=
  (subtypeCheck_iff_subtyping hask lhs rhs).mpr h

/-- **The concrete subtype relation is decidable** in a theory whose question is. -/
def Subtyping.decide (hask : T.Decides ask) (lhs rhs : Ty) : Decidable (Subtyping T Δ lhs rhs) :=
  decidable_of_iff _ (subtypeCheck_iff_subtyping hask lhs rhs)

instance (Δ : List Binder) (lhs rhs : Ty) : Decidable (Subtyping Theory.free Δ lhs rhs) :=
  Subtyping.decide freeAsk_decides lhs rhs

end CclFormal
