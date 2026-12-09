import CclFormal.SubtypeCheckDecidesSubtyping

/-!
# Transitivity of the concrete subtype relation

`Subtyping` is transitive over any three types with any binders' domains, in every theory
(`subtyping_trans`). The semantic part composes by `Theory.Within.trans`. The structural part
composes on the peeled types (`StructurallyBelow.peel_iff`), shape by shape, and each frame's
components compose by transitivity at a smaller size (`structurallyBelow_trans_aux`). Of three
functions, the first codomain edge holds with the binder in the second function's domain and the
second with it in the third's. The third's domain is within the second's, so the first edge narrows
to it (`StructurallyBelow.narrow`) and the two compose there.

Refinements reference their binders by index (`Predicate.piBound`), so the relation carries the
binders' domains and no environment of names, and two α-variant function types are the same term
(see `src/ccl/design/type-inference.md`, "Scoped inference variables: a stored bound closes
against a telescope").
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

/-- Bundled induction hypothesis: structural transitivity for anything smaller, in every context
and at every mode. Where the edges are edges of their own, the first's lhs is within its rhs, so the
second's parts, judged with the middle type as their root, hold with the first's lhs as root. -/
def StructuralTransIH (T : Theory) (n : Nat) : Prop :=
  ∀ (Δ : List Binder) (m : Option Path) (a b c : Ty), sizeOf a + sizeOf b + sizeOf c ≤ n →
    StructurallyBelow T Δ m a b → StructurallyBelow T Δ m b c → (m = none → T.Within Δ a b) →
    StructurallyBelow T Δ m a c

theorem partMode_ne_none (m : Option Path) (k : FieldKey) : partMode m k ≠ none := by
  simp [partMode]

/-- The parts of a product edge whose rhs is the lhs of another: every point of the first's parts'
context is one of the second's. -/
theorem inBinders_partsContext_of_within {Δ : List Binder} {x y : Ty} :
    (m : Option Path) → (m = none → T.Within Δ x y) →
      ∀ p, T.inBinders p (partsContext Δ x m) → T.inBinders p (partsContext Δ y m)
  | none, hw => Theory.inBinders_root_of_within (hw rfl)
  | some _, _ => fun _ h => h

/-- A part of the second edge, judged with the middle type as root, holds with the first's lhs. -/
theorem StructurallyBelow.narrow_parts {Δ : List Binder} {m : Option Path} {x y : Ty}
    (hw : m = none → T.Within Δ x y) {m' : Option Path} {t0 t1 : Ty}
    (h : StructurallyBelow T (partsContext Δ y m) m' t0 t1) :
    StructurallyBelow T (partsContext Δ x m) m' t0 t1 :=
  h.narrow ((Binder.SameShape.refl Δ).partsContext y x m) (inBinders_partsContext_of_within m hw)

theorem StructurallyBelow.narrow_position {Δ : List Binder} {m : Option Path} {x y : Ty}
    (hw : m = none → T.Within Δ x y) (i : Nat) {m' : Option Path} {t0 t1 : Ty}
    (h : StructurallyBelow T (positionContext Δ y m i) m' t0 t1) :
    StructurallyBelow T (positionContext Δ x m i) m' t0 t1 :=
  h.narrow ((Binder.SameShape.refl Δ).positionContext y x m i) fun p hp =>
    (inBinders_positionAliases _ _ i).mpr
      (inBinders_partsContext_of_within m hw p ((inBinders_positionAliases _ _ i).mp hp))

/-- The positional half of every tuple chain: the middle tuple lists at least the positions the
last one does, so each position of the outer pair composes through the middle one. -/
theorem positions_trans {n : Nat} (IH : StructuralTransIH T n) {Δ : List Binder} {m : Option Path}
    {x : Ty} {as bs cs : List Ty} (hsz : sizeOf as + sizeOf bs + sizeOf cs ≤ n)
    (hlen2 : cs.length ≤ bs.length)
    (hpt1 : ∀ (i : Nat) t0 t1, as[i]? = some t0 → bs[i]? = some t1 →
      StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1)
    (hpt2 : ∀ (i : Nat) t0 t1, bs[i]? = some t0 → cs[i]? = some t1 →
      StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1) :
    ∀ (i : Nat) t0 t1, as[i]? = some t0 → cs[i]? = some t1 →
      StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1 := by
  intro i t0 t1 h0 h1'
  have hi1 : i < cs.length := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h1'
    exact hlt
  have hi2 : i < bs.length := Nat.lt_of_lt_of_le hi1 hlen2
  have hb : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi2
  have s0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h0)
  have sm := List.sizeOf_lt_of_mem (List.getElem_mem hi2)
  have s1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1')
  exact IH _ _ t0 bs[i] t1 (by omega) (hpt1 i t0 bs[i] h0 hb) (hpt2 i bs[i] t1 hb h1')
    (fun h => absurd h (partMode_ne_none m _))

/-! ## Inverting a structural edge out of a product -/

theorem StructurallyBelow.inv_tuple {Δ : List Binder} {m : Option Path} {y z : Ty} {b : List Ty}
    (h : StructurallyBelow T Δ m y z) (hy : y.peel.1 = .tuple b) :
    (∃ c, z.peel.1 = .tuple c ∧ b.length = c.length ∧
      ∀ (i : Nat) t0 t1, b[i]? = some t0 → c[i]? = some t1 →
        StructurallyBelow T (positionContext Δ y m i) (partMode m (.idx i)) t0 t1) ∨
    (∃ c, z.peel.1 = .openTuple c ∧ c.length ≤ b.length ∧
      ∀ (i : Nat) t0 t1, b[i]? = some t0 → c[i]? = some t1 →
        StructurallyBelow T (positionContext Δ y m i) (partMode m (.idx i)) t0 t1) := by
  have hp : y.peel.1.isProduct = true := by rw [hy]; rfl
  cases h with
  | tuple hy' hz hlen hpt => rw [hy] at hy'; cases hy'; exact .inl ⟨_, hz, hlen, hpt⟩
  | tupleOpen hy' hz hlen hpt => rw [hy] at hy'; cases hy'; exact .inr ⟨_, hz, hlen, hpt⟩
  | openTuple hy' => rw [hy] at hy'; cases hy'
  | record hy' => rw [hy] at hy'; cases hy'
  | chain ha => rw [Ty.isProduct_peel_of_inIntChain ha] at hp; cases hp
  | refinedL hpb => simp only [Ty.peel] at hp; rw [hpb] at hp; cases hp
  | refinedR hpb hsub => have := hsub.isProduct_peel; rw [hpb, hp] at this; cases this
  | _ => simp [Ty.peel, Ty.isProduct] at hp

theorem StructurallyBelow.inv_openTuple {Δ : List Binder} {m : Option Path} {y z : Ty}
    {b : List Ty} (h : StructurallyBelow T Δ m y z) (hy : y.peel.1 = .openTuple b) :
    ∃ c, z.peel.1 = .openTuple c ∧ c.length ≤ b.length ∧
      ∀ (i : Nat) t0 t1, b[i]? = some t0 → c[i]? = some t1 →
        StructurallyBelow T (positionContext Δ y m i) (partMode m (.idx i)) t0 t1 := by
  have hp : y.peel.1.isProduct = true := by rw [hy]; rfl
  cases h with
  | openTuple hy' hz hlen hpt => rw [hy] at hy'; cases hy'; exact ⟨_, hz, hlen, hpt⟩
  | tuple hy' => rw [hy] at hy'; cases hy'
  | tupleOpen hy' => rw [hy] at hy'; cases hy'
  | record hy' => rw [hy] at hy'; cases hy'
  | chain ha => rw [Ty.isProduct_peel_of_inIntChain ha] at hp; cases hp
  | refinedL hpb => simp only [Ty.peel] at hp; rw [hpb] at hp; cases hp
  | refinedR hpb hsub => have := hsub.isProduct_peel; rw [hpb, hp] at this; cases this
  | _ => simp [Ty.peel, Ty.isProduct] at hp

theorem StructurallyBelow.inv_record {Δ : List Binder} {m : Option Path} {y z : Ty}
    {b : List (String × Ty)} (h : StructurallyBelow T Δ m y z) (hy : y.peel.1 = .record b) :
    ∃ c, z.peel.1 = .record c ∧ (∀ n t1, (n, t1) ∈ c → (lookupBy b n).isSome) ∧
      ∀ n t0 t1, (n, t1) ∈ c → lookupBy b n = some t0 →
        StructurallyBelow T (partsContext Δ y m) (partMode m (.name n)) t0 t1 := by
  have hp : y.peel.1.isProduct = true := by rw [hy]; rfl
  cases h with
  | record hy' hz hsome hsub => rw [hy] at hy'; cases hy'; exact ⟨_, hz, hsome, hsub⟩
  | tuple hy' => rw [hy] at hy'; cases hy'
  | tupleOpen hy' => rw [hy] at hy'; cases hy'
  | openTuple hy' => rw [hy] at hy'; cases hy'
  | chain ha => rw [Ty.isProduct_peel_of_inIntChain ha] at hp; cases hp
  | refinedL hpb => simp only [Ty.peel] at hp; rw [hpb] at hp; cases hp
  | refinedR hpb hsub => have := hsub.isProduct_peel; rw [hpb, hp] at this; cases this
  | _ => simp [Ty.peel, Ty.isProduct] at hp

theorem Ty.sizeOf_le_of_peel' {x c : Ty} (h : x.peel.1 = c) : sizeOf c ≤ sizeOf x :=
  h ▸ Ty.peel_fst_sizeOf_le x

/-- One step of structural transitivity out of a product: the parts compose in the first edge's
context, the second's narrowed to it. -/
theorem product_trans {n : Nat} (IH : StructuralTransIH T n) {Δ : List Binder} {m : Option Path}
    {x y z : Ty} (hsz : sizeOf x + sizeOf y + sizeOf z ≤ n + 1)
    (hxp : x.peel.1.isProduct = true) (h1 : StructurallyBelow T Δ m x y)
    (h2 : StructurallyBelow T Δ m y z) (hw : m = none → T.Within Δ x y) :
    StructurallyBelow T Δ m x z := by
  cases h1 with
  | @tuple _ _ _ _ a b hx hy hlen1 hpt1 =>
      have sx := Ty.sizeOf_le_of_peel' hx
      have sy := Ty.sizeOf_le_of_peel' hy
      simp only [Ty.tuple.sizeOf_spec] at sx sy
      rcases h2.inv_tuple hy with ⟨c, hz, hlen2, hpt2⟩ | ⟨c, hz, hlen2, hpt2⟩
      · have sz := Ty.sizeOf_le_of_peel' hz
        simp only [Ty.tuple.sizeOf_spec] at sz
        exact .tuple hx hz (hlen1.trans hlen2) (positions_trans IH (by omega) (by omega) hpt1
          fun i t0 t1 h0 h1 => (hpt2 i t0 t1 h0 h1).narrow_position hw i)
      · have sz := Ty.sizeOf_le_of_peel' hz
        simp only [Ty.openTuple.sizeOf_spec] at sz
        exact .tupleOpen hx hz (by omega) (positions_trans IH (by omega) hlen2 hpt1
          fun i t0 t1 h0 h1 => (hpt2 i t0 t1 h0 h1).narrow_position hw i)
  | @tupleOpen _ _ _ _ a b hx hy hlen1 hpt1 =>
      have sx := Ty.sizeOf_le_of_peel' hx
      have sy := Ty.sizeOf_le_of_peel' hy
      simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec] at sx sy
      obtain ⟨c, hz, hlen2, hpt2⟩ := h2.inv_openTuple hy
      have sz := Ty.sizeOf_le_of_peel' hz
      simp only [Ty.openTuple.sizeOf_spec] at sz
      exact .tupleOpen hx hz (by omega) (positions_trans IH (by omega) hlen2 hpt1
        fun i t0 t1 h0 h1 => (hpt2 i t0 t1 h0 h1).narrow_position hw i)
  | @openTuple _ _ _ _ a b hx hy hlen1 hpt1 =>
      have sx := Ty.sizeOf_le_of_peel' hx
      have sy := Ty.sizeOf_le_of_peel' hy
      simp only [Ty.openTuple.sizeOf_spec] at sx sy
      obtain ⟨c, hz, hlen2, hpt2⟩ := h2.inv_openTuple hy
      have sz := Ty.sizeOf_le_of_peel' hz
      simp only [Ty.openTuple.sizeOf_spec] at sz
      exact .openTuple hx hz (by omega) (positions_trans IH (by omega) hlen2 hpt1
        fun i t0 t1 h0 h1 => (hpt2 i t0 t1 h0 h1).narrow_position hw i)
  | @record _ _ _ _ a b hx hy hsome1 hsub1 =>
      have sx := Ty.sizeOf_le_of_peel' hx
      have sy := Ty.sizeOf_le_of_peel' hy
      simp only [Ty.record.sizeOf_spec] at sx sy
      obtain ⟨c, hz, hsome2, hsub2⟩ := h2.inv_record hy
      have sz := Ty.sizeOf_le_of_peel' hz
      simp only [Ty.record.sizeOf_spec] at sz
      refine .record hx hz (fun n t2 hm => ?_) (fun n t0 t2 hm hl0 => ?_)
      · obtain ⟨t1, hl1⟩ := Option.isSome_iff_exists.mp (hsome2 n t2 hm)
        exact hsome1 n t1 (lookupBy_mem hl1)
      · obtain ⟨t1, hl1⟩ := Option.isSome_iff_exists.mp (hsome2 n t2 hm)
        have s0 := lookupBy_sizeOf hl0
        have s1 := lookupBy_sizeOf hl1
        have s2 : sizeOf t2 < sizeOf c := by
          have h' := List.sizeOf_lt_of_mem hm
          rw [Prod.mk.sizeOf_spec] at h'
          omega
        exact IH _ _ t0 t1 t2 (by omega) (hsub1 n t0 t1 (lookupBy_mem hl1) hl0)
          ((hsub2 n t1 t2 hm hl1).narrow_parts hw) (fun h => absurd h (partMode_ne_none m _))
  | chain ha => rw [Ty.isProduct_peel_of_inIntChain ha] at hxp; cases hxp
  | refinedL hpb => simp only [Ty.peel] at hxp; rw [hpb] at hxp; cases hxp
  | refinedR hpb hsub => have := hsub.isProduct_peel; rw [hpb, hxp] at this; cases this
  | _ => simp [Ty.peel, Ty.isProduct] at hxp

/-- The structural edge out of a leaf of the `Int` chain goes to another, on unrefined types. -/
theorem StructurallyBelow.inIntChain_right {Δ : List Binder} {m : Option Path} {y z : Ty}
    (h : StructurallyBelow T Δ m y z) (hy : inIntChain y = true) (hz : z.isRefined = false) :
    inIntChain z = true := by
  have hp := Ty.isProduct_peel_of_inIntChain hy
  cases h with
  | tuple hy' => rw [hy'] at hp; cases hp
  | tupleOpen hy' => rw [hy'] at hp; cases hp
  | openTuple hy' => rw [hy'] at hp; cases hp
  | record hy' => rw [hy'] at hp; cases hp
  | _ => simp_all [inIntChain, Ty.isRefined]

/-- One step of structural transitivity on unrefined types other than products, every component
edge composing by the hypothesis. -/
theorem unrefined_trans {n : Nat} (IH : StructuralTransIH T n) {Δ : List Binder}
    {m : Option Path} {x y z : Ty} (hsz : sizeOf x + sizeOf y + sizeOf z ≤ n + 1)
    (hx : x.isRefined = false) (hy : y.isRefined = false) (hz : z.isRefined = false)
    (hxp : x.isProduct = false) (h1 : StructurallyBelow T Δ m x y)
    (h2 : StructurallyBelow T Δ m y z) : StructurallyBelow T Δ m x z := by
  have hpx : x.peel.1 = x := by rw [Ty.peel_of_not_refined hx]
  cases h1 with
  | refinedL _ => simp [Ty.isRefined] at hx
  | refinedR _ => simp [Ty.isRefined] at hy
  | chain ha hb => exact .chain ha (h2.inIntChain_right hb hz)
  | tuple hx' => rw [hpx] at hx'; subst hx'; simp [Ty.isProduct] at hxp
  | tupleOpen hx' => rw [hpx] at hx'; subst hx'; simp [Ty.isProduct] at hxp
  | openTuple hx' => rw [hpx] at hx'; subst hx'; simp [Ty.isProduct] at hxp
  | record hx' => rw [hpx] at hx'; subst hx'; simp [Ty.isProduct] at hxp
  | base b =>
      cases h2 with
      | base _ => exact .base b
      | chain ha hc => exact .chain ha hc
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'
  | dataSource s =>
      cases h2 with
      | dataSource _ => exact .dataSource s
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'
  | txn =>
      cases h2 with
      | txn => exact .txn
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'
  | @fnCompute _ _ n0 n1 k0 k1 d0 c0 d1 c1 hok1 hnd1 hd1 hwd1 hc1 hwc1 =>
      cases h2 with
      | @fnCompute _ _ _ n2 _ k2 _ _ d2 c2 hok2 hnd2 hd2 hwd2 hc2 hwc2 =>
          simp only [Ty.fn.sizeOf_spec] at hsz
          -- The first codomain edge holds with the binder in `d1`; every point with it in `d2`
          -- has it in `d1`.
          have hs := (Binder.SameShape.refl Δ).dom d1 d2
          have hn := Theory.inBinders_dom_of_within hwd2
          refine .fnCompute (kindOk_trans hok1 hok2) ?_
            (IH Δ none d2 d1 d0 (by omega) hd2 hd1 fun _ => hwd2) (hwd2.trans hwd1)
            (IH _ none c0 c1 c2 (by omega) (hc1.narrow hs hn) hc2 fun _ => hwc1.narrow hs hn)
            ((hwc1.narrow hs hn).trans hwc2)
          rintro ⟨rfl, rfl⟩
          cases k1 <;> simp_all [kindOk]
      | fnData =>
          cases k0 <;> simp_all [kindOk]
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'
  | @fnData _ _ n0 n1 d0 c0 d1 c1 hd1 hwd1 hd1' hwd1' hc1 hwc1 =>
      cases h2 with
      | fnCompute hok2 hnd2 =>
          rename_i k2 _ _ _ _
          cases k2 <;> simp_all [kindOk]
      | @fnData _ _ _ n2 _ _ d2 c2 hd2 hwd2 hd2' hwd2' hc2 hwc2 =>
          simp only [Ty.fn.sizeOf_spec] at hsz
          have hs := (Binder.SameShape.refl Δ).dom d1 d2
          have hn := Theory.inBinders_dom_of_within hwd2
          exact .fnData (IH Δ none d2 d1 d0 (by omega) hd2 hd1 fun _ => hwd2) (hwd2.trans hwd1)
            (IH Δ none d0 d1 d2 (by omega) hd1' hd2' fun _ => hwd1') (hwd1'.trans hwd2')
            (IH _ none c0 c1 c2 (by omega) (hc1.narrow hs hn) hc2 fun _ => hwc1.narrow hs hn)
            ((hwc1.narrow hs hn).trans hwc2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'
  | @variant _ _ a b hsome1 hsub1 hw1 =>
      cases h2 with
      | @variant _ _ _ c hsome2 hsub2 hw2 =>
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
            exact IH Δ none t0 t1 t2 (by omega) (hsub1 k t0 t1 hm hl1) (hsub2 k t1 t2 hm1 hl2)
              fun _ => hw1 k t0 t1 hm hl1
          · obtain ⟨t1, hl1, hm1⟩ := step k t0 hm
            exact (hw1 k t0 t1 hm hl1).trans (hw2 k t1 t2 hm1 hl2)
      | chain ha _ => simp [inIntChain] at ha
      | refinedR _ => simp [Ty.isRefined] at hz
      | tuple hy' => simp [Ty.peel] at hy'
      | tupleOpen hy' => simp [Ty.peel] at hy'
      | openTuple hy' => simp [Ty.peel] at hy'
      | record hy' => simp [Ty.peel] at hy'

/-- Fuel-bounded structural transitivity. -/
theorem structurallyBelow_trans_aux : (n : Nat) → StructuralTransIH T n
  | 0 => fun _ _ a _ _ hsz _ _ _ => by have := one_le_sizeOf a; omega
  | n + 1 => fun Δ m x y z hsz h1 h2 hw => by
      by_cases hxp : x.peel.1.isProduct = true
      · exact product_trans (structurallyBelow_trans_aux n) hsz hxp h1 h2 hw
      · have hxp' : x.peel.1.isProduct = false := by simpa using hxp
        have hyp : y.peel.1.isProduct = false := h1.isProduct_peel ▸ hxp'
        have hzp : z.peel.1.isProduct = false := h2.isProduct_peel ▸ hyp
        rw [StructurallyBelow.peel_iff hxp' hyp] at h1
        rw [StructurallyBelow.peel_iff hyp hzp] at h2
        rw [StructurallyBelow.peel_iff hxp' hzp]
        have := Ty.peel_fst_sizeOf_le x
        have := Ty.peel_fst_sizeOf_le y
        have := Ty.peel_fst_sizeOf_le z
        exact unrefined_trans (structurallyBelow_trans_aux n) (by omega)
          (Ty.peel_fst_not_refined x) (Ty.peel_fst_not_refined y) (Ty.peel_fst_not_refined z)
          hxp' h1 h2

theorem StructurallyBelow.trans {Δ : List Binder} {m : Option Path} {x y z : Ty}
    (h1 : StructurallyBelow T Δ m x y) (h2 : StructurallyBelow T Δ m y z)
    (hw : m = none → T.Within Δ x y) : StructurallyBelow T Δ m x z :=
  structurallyBelow_trans_aux _ Δ m x y z (Nat.le_refl _) h1 h2 hw

/-- **Transitivity**: any chain of types composes, in every context. -/
theorem subtyping_trans {Δ : List Binder} {x y z : Ty} (h1 : Subtyping T Δ x y)
    (h2 : Subtyping T Δ y z) : Subtyping T Δ x z :=
  ⟨h1.1.trans h2.1 fun _ => h1.2, h1.2.trans h2.2⟩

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

/-- Entailment survives reading both lists in a context. -/
theorem PropEntails.relocate {qs ps : List Predicate} (h : PropEntails qs ps) (ρ : Nat → Loc)
    (v : Predicate → Bool) (hq : Predicate.allHold v (qs.map (·.relocate ρ)) = true) :
    Predicate.allHold v (ps.map (·.relocate ρ)) = true := by
  rw [Predicate.allHold_relocate] at hq ⊢
  exact h _ hq

/-- A type whose outer refinements entail another's is within it in every context. -/
theorem Theory.within_refined {Δ : List Binder} {b : Ty} {ps qs : List Predicate}
    (hsupp : PropEntails qs ps) : T.Within Δ (.refined b qs) (.refined b ps) := by
  intro p _ hp hq
  refine ⟨Theory.inBase_refined.mp hp, ?_⟩
  simp only [Ty.refinementsIn, Ty.liftedRefinements_refined_nil, List.map_append,
    Predicate.allHold_append, Bool.and_eq_true] at hq ⊢
  exact ⟨hsupp.relocate _ _ hq.1, hq.2⟩

/-- A refinement layer's list replaced by one that entails it. The structural part reads the list
only where the lhs is a product's root, and a root that entails the original holds no fewer
values' parts. -/
theorem StructurallyBelow.refined_left {Δ : List Binder} {m : Option Path} {b z : Ty}
    {ps qs : List Predicate} (hsupp : PropEntails qs ps)
    (h : StructurallyBelow T Δ m (.refined b ps) z) :
    StructurallyBelow T Δ m (.refined b qs) z := by
  by_cases hp : b.peel.1.isProduct = true
  · have hw : m = none → T.Within Δ (.refined b qs) (.refined b ps) :=
      fun _ => Theory.within_refined hsupp
    have hpq : (Ty.refined b qs).peel.1 = (Ty.refined b ps).peel.1 := rfl
    cases h with
    | tuple hx hy hlen hpt =>
        exact .tuple (hpq ▸ hx) hy hlen fun i t0 t1 h0 h1 => (hpt i t0 t1 h0 h1).narrow_position hw i
    | tupleOpen hx hy hlen hpt =>
        exact .tupleOpen (hpq ▸ hx) hy hlen fun i t0 t1 h0 h1 =>
          (hpt i t0 t1 h0 h1).narrow_position hw i
    | openTuple hx hy hlen hpt =>
        exact .openTuple (hpq ▸ hx) hy hlen fun i t0 t1 h0 h1 =>
          (hpt i t0 t1 h0 h1).narrow_position hw i
    | record hx hy hsome hsub =>
        exact .record (hpq ▸ hx) hy hsome fun n t0 t1 hm hl => (hsub n t0 t1 hm hl).narrow_parts hw
    | refinedL hpb => rw [hpb] at hp; cases hp
    | refinedR hpb hsub =>
        have := hsub.isProduct_peel
        simp only [Ty.peel] at this
        rw [hpb, hp] at this
        cases this
    | chain ha => simp [inIntChain] at ha
  · have hp' : b.peel.1.isProduct = false := by simpa using hp
    have hz : z.peel.1.isProduct = false := h.isProduct_peel ▸ hp'
    exact (StructurallyBelow.peel_iff (x := .refined b qs) hp' hz).mpr
      ((StructurallyBelow.peel_iff (x := .refined b ps) hp' hz).mp h)

/-- The structural part reads no rhs refinement list. -/
theorem StructurallyBelow.refined_right {Δ : List Binder} {m : Option Path} {x b : Ty}
    {ps qs : List Predicate} (h : StructurallyBelow T Δ m x (.refined b ps)) :
    StructurallyBelow T Δ m x (.refined b qs) := by
  have hpq : (Ty.refined b qs).peel.1 = (Ty.refined b ps).peel.1 := rfl
  by_cases hp : b.peel.1.isProduct = true
  · have hxp : x.peel.1.isProduct = true := by
      have := h.isProduct_peel
      simp only [Ty.peel] at this
      rw [this, hp]
    cases h with
    | tuple hx hy hlen hpt => exact .tuple hx (hpq ▸ hy) hlen hpt
    | tupleOpen hx hy hlen hpt => exact .tupleOpen hx (hpq ▸ hy) hlen hpt
    | openTuple hx hy hlen hpt => exact .openTuple hx (hpq ▸ hy) hlen hpt
    | record hx hy hsome hsub => exact .record hx (hpq ▸ hy) hsome hsub
    | refinedL hpb => simp only [Ty.peel] at hxp; rw [hpb] at hxp; cases hxp
    | refinedR hpb => rw [hpb] at hp; cases hp
    | chain _ hb => simp [inIntChain] at hb
  · have hp' : b.peel.1.isProduct = false := by simpa using hp
    have hx : x.peel.1.isProduct = false := by
      have := h.isProduct_peel
      simp only [Ty.peel] at this
      rw [this, hp']
    exact (StructurallyBelow.peel_iff (y := .refined b qs) hx hp').mpr
      ((StructurallyBelow.peel_iff (y := .refined b ps) hx hp').mp h)

/-- Strengthening the **supplied** refinements preserves the relation. -/
theorem subtyping_refinements_left {Δ : List Binder} {b z : Ty} {ps qs : List Predicate}
    (hsupp : PropEntails qs ps) (h : Subtyping T Δ (.refined b ps) z) :
    Subtyping T Δ (.refined b qs) z :=
  ⟨h.1.refined_left hsupp, (Theory.within_refined hsupp).trans h.2⟩

/-- Weakening the **demanded** refinements preserves the relation. -/
theorem subtyping_refinements_right {Δ : List Binder} {x b : Ty} {ps qs : List Predicate}
    (hdem : PropEntails ps qs) (h : Subtyping T Δ x (.refined b ps)) :
    Subtyping T Δ x (.refined b qs) :=
  ⟨h.1.refined_right, h.2.trans (Theory.within_refined hdem)⟩

/-- **Claim order is not observable**: two propositionally equivalent refinement lists are
interchangeable on either side of the relation, so the arrival order two bounds happened to meet in
cannot reach typing. -/
theorem subtyping_refinements_perm {Δ : List Binder} {b z : Ty} {ps qs : List Predicate}
    (hequiv : propEquiv ps qs = true) :
    Subtyping T Δ (.refined b ps) z ↔ Subtyping T Δ (.refined b qs) z := by
  have hv := propEquiv_iff.mp hequiv
  exact ⟨subtyping_refinements_left fun v h => (hv v) ▸ h,
         subtyping_refinements_left fun v h => (hv v).symm ▸ h⟩

/-- The same, in demand position. -/
theorem subtyping_refinements_perm_right {Δ : List Binder} {x b : Ty} {ps qs : List Predicate}
    (hequiv : propEquiv ps qs = true) :
    Subtyping T Δ x (.refined b ps) ↔ Subtyping T Δ x (.refined b qs) := by
  have hv := propEquiv_iff.mp hequiv
  exact ⟨subtyping_refinements_right fun v h => (hv v).symm ▸ h,
         subtyping_refinements_right fun v h => (hv v) ▸ h⟩

end CclFormal
