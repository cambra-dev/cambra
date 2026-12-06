import CclFormal.SubtypeCheckDecidesSubtyping

/-!
# Transitivity of the concrete subtype relation

`Subtyping` is transitive on well-formed types — stated directly, with no fragment restriction and
no environment side conditions, in every theory. Two refinement edges compose their entailments
through the middle base, which holds every point of the lhs base (`Theory.Entails.trans`); where
either edge is a range demand the composite is one too, or an entailment at the lhs base, and the
two edges' facts assemble it at the leaves.

The history is the point (see `src/ccl/design/type-inference.md`, "Scoped inference variables:
stored fragments close against a telescope"). With refinements referencing their binders by *name*,
chaining dependent codomains produced premises that viewed the middle type under different renames,
composing only through a reconciliation morphism — the σ-gap, the model analogue of `constrain.rs ::
bridge_holder_gap` — and transitivity was provable only for a canonical-spelling fragment under
identity-acting environments. With refinements closed into indices at construction
(`Predicate.piBound`), the relation carries no environments, two α-variant function types are the
same term, and the gap is not dissolved but never formed: this file's statement quantifies over
nothing but the three types.

Well-formedness is the one hypothesis, and only its refinements-non-emptiness is load-bearing here:
a degenerate `refined b []` is a distinct term that peels to its base, so the re-wrap step could not
restate it — and it is not a type (`Type::refined` never builds one; it is not even reflexive, since
`Subtyping.refined`'s guard demands a real layer).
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

/-- Shape inversion: a bare type below a function type is a function type. -/
theorem subtyping_fn_rhs_shape {x : Ty} {nm km dm cm}
    (h : Subtyping T x (.fn nm km dm cm)) (hx : x.peel.2 = []) :
    ∃ n0 k0 d0 c0, x = .fn n0 k0 d0 c0 := by
  cases h with
  | fnCompute _ _ _ _ => exact ⟨_, _, _, _, rfl⟩
  | fnData _ _ _ => exact ⟨_, _, _, _, rfl⟩
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      rw [hpl] at hx
      simp only [Ty.peel, Prod.mk.injEq] at hpr hx
      obtain ⟨-, hr⟩ := hpr
      subst hr
      rcases hg with hg | hg
      · exact absurd hx hg
      · exact absurd rfl hg

/-- Shape inversion: a bare type above a function type is a function type. -/
theorem subtyping_fn_lhs_shape {z : Ty} {nm km dm cm}
    (h : Subtyping T (.fn nm km dm cm) z) (hz : z.peel.2 = []) :
    ∃ n1 k1 d1 c1, z = .fn n1 k1 d1 c1 := by
  cases h with
  | fnCompute _ _ _ _ => exact ⟨_, _, _, _, rfl⟩
  | fnData _ _ _ => exact ⟨_, _, _, _, rfl⟩
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      rw [hpr] at hz
      simp only [Ty.peel, Prod.mk.injEq] at hpl hz
      obtain ⟨-, hl⟩ := hpl
      subst hl
      rcases hg with hg | hg
      · exact absurd rfl hg
      · exact absurd hz hg

/-- Bundled induction hypothesis: transitivity for anything smaller. -/
def TransitivityIH (T : Theory) (n : Nat) : Prop :=
  ∀ (a b c : Ty), sizeOf a + sizeOf b + sizeOf c ≤ n →
    a.WellFormed → b.WellFormed → c.WellFormed → Subtyping T a b → Subtyping T b c →
      Subtyping T a c

/-- The function case, factored out so the three ways of concluding a
function edge are handled once. -/
theorem subtyping_trans_fn {n : Nat} {n0 k0 d0 c0 nm km dm cm : _} {z : Ty}
    (IH : TransitivityIH T n)
    (hbound : sizeOf (Ty.fn n0 k0 d0 c0) + sizeOf (Ty.fn nm km dm cm)
      + sizeOf z ≤ n + 1)
    (hx : Ty.WellFormed (.fn n0 k0 d0 c0)) (hy : Ty.WellFormed (.fn nm km dm cm))
    (hz : Ty.WellFormed z) (hzb : z.peel.2 = [])
    (h1 : Subtyping T (.fn n0 k0 d0 c0) (.fn nm km dm cm))
    (h2 : Subtyping T (.fn nm km dm cm) z) :
    Subtyping T (.fn n0 k0 d0 c0) z := by
  obtain ⟨n1, k1, d1, c1, rfl⟩ := subtyping_fn_lhs_shape h2 hzb
  have hdom_sz : sizeOf d1 + sizeOf dm + sizeOf d0 ≤ n := by
    simp only [Ty.fn.sizeOf_spec] at hbound
    omega
  have hcod_sz : sizeOf c0 + sizeOf cm + sizeOf c1 ≤ n := by
    simp only [Ty.fn.sizeOf_spec] at hbound
    omega
  cases h1 with
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      simp only [Ty.peel, Prod.mk.injEq] at hpl hpr
      obtain ⟨-, hl⟩ := hpl
      obtain ⟨-, hr⟩ := hpr
      subst hl; subst hr
      rcases hg with hg | hg <;> exact absurd rfl hg
  | fnCompute hok1 hnd1 hdom1 hcod1 =>
      cases h2 with
      | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
          simp only [Ty.peel, Prod.mk.injEq] at hpl hpr
          obtain ⟨-, hl⟩ := hpl
          obtain ⟨-, hr⟩ := hpr
          subst hl; subst hr
          rcases hg with hg | hg <;> exact absurd rfl hg
      | fnCompute hok2 hnd2 hdom2 hcod2 =>
          have hdom := IH d1 dm d0 hdom_sz hz.fn_domain hy.fn_domain hx.fn_domain
            hdom2 hdom1
          have hcod := IH c0 cm c1 hcod_sz hx.fn_codomain hy.fn_codomain hz.fn_codomain
            hcod1 hcod2
          refine Subtyping.fnCompute (kindOk_trans hok1 hok2) ?_ hdom hcod
          rintro ⟨rfl, rfl⟩
          have hkm : km ≠ FunKind.data := fun h => hnd1 ⟨rfl, h⟩
          cases km with
          | data => exact hkm rfl
          | compute => exact hok2
      | fnData _ _ _ =>
          have hk0 : k0 ≠ FunKind.data := fun h => hnd1 ⟨h, rfl⟩
          cases k0 with
          | data => exact absurd rfl hk0
          | compute => exact absurd hok1 (by simp [kindOk])
  | fnData hdom1a hdom1b hcod1 =>
      cases h2 with
      | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
          simp only [Ty.peel, Prod.mk.injEq] at hpl hpr
          obtain ⟨-, hl⟩ := hpl
          obtain ⟨-, hr⟩ := hpr
          subst hl; subst hr
          rcases hg with hg | hg <;> exact absurd rfl hg
      | fnCompute hok2 hnd2 hdom2 hcod2 =>
          have hdom := IH d1 dm d0 hdom_sz hz.fn_domain hy.fn_domain hx.fn_domain
            hdom2 hdom1a
          have hcod := IH c0 cm c1 hcod_sz hx.fn_codomain hy.fn_codomain hz.fn_codomain
            hcod1 hcod2
          refine Subtyping.fnCompute hok2 ?_ hdom hcod
          rintro ⟨-, rfl⟩
          exact hnd2 ⟨rfl, rfl⟩
      | fnData hdom2a hdom2b hcod2 =>
          have hdomA := IH d1 dm d0 hdom_sz hz.fn_domain hy.fn_domain hx.fn_domain
            hdom2a hdom1a
          have hdomB := IH d0 dm d1 (by omega) hx.fn_domain hy.fn_domain hz.fn_domain
            hdom1b hdom2b
          have hcod := IH c0 cm c1 hcod_sz hx.fn_codomain hy.fn_codomain hz.fn_codomain
            hcod1 hcod2
          exact Subtyping.fnData hdomA hdomB hcod

/-- The positional half of every tuple chain: the middle tuple lists at least the positions the
last one does, so each position of the outer pair composes through the middle one. -/
theorem subtyping_trans_positions {n : Nat} (IH : TransitivityIH T n) {as bs cs : List Ty}
    (hsz : sizeOf as + sizeOf bs + sizeOf cs ≤ n)
    (hwa : ∀ t ∈ as, t.WellFormed) (hwb : ∀ t ∈ bs, t.WellFormed) (hwc : ∀ t ∈ cs, t.WellFormed)
    (hlen2 : cs.length ≤ bs.length)
    (hpt1 : ∀ (i : Nat) t0 t1, as[i]? = some t0 → bs[i]? = some t1 → Subtyping T t0 t1)
    (hpt2 : ∀ (i : Nat) t0 t1, bs[i]? = some t0 → cs[i]? = some t1 → Subtyping T t0 t1) :
    ∀ (i : Nat) t0 t1, as[i]? = some t0 → cs[i]? = some t1 → Subtyping T t0 t1 := by
  intro i t0 t1 h0 h1'
  have hi1 : i < cs.length := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h1'
    exact hlt
  have hi2 : i < bs.length := Nat.lt_of_lt_of_le hi1 hlen2
  have hb : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi2
  have hm0 : t0 ∈ as := List.mem_of_getElem? h0
  have hmm : bs[i] ∈ bs := List.getElem_mem hi2
  have hm1 : t1 ∈ cs := List.mem_of_getElem? h1'
  have s0 := List.sizeOf_lt_of_mem hm0
  have sm := List.sizeOf_lt_of_mem hmm
  have s1 := List.sizeOf_lt_of_mem hm1
  exact IH t0 bs[i] t1 (by omega) (hwa _ hm0) (hwb _ hmm) (hwc _ hm1) (hpt1 i t0 bs[i] h0 hb)
    (hpt2 i bs[i] t1 hb h1')

/-! ## Range demands through a chain

A range demand relates two leaves, so a chain through one has leaves at every link. These three
lemmas read the leaves off: the outer pair of a chain either makes a range demand itself or is
already related by a leaf rule.
-/

/-- Two unrefined types a refinement rule relates are absurd: the rule's guard wants a layer. -/
theorem Subtyping.unrefined_guard {a b lb rb : Ty} {lrefs rrefs : List Predicate}
    (ha : a.isRefined = false) (hb : b.isRefined = false) (hpl : a.peel = (lb, lrefs))
    (hpr : b.peel = (rb, rrefs)) (hg : lrefs ≠ [] ∨ rrefs ≠ []) : False := by
  rw [Ty.peel_of_not_refined ha] at hpl
  rw [Ty.peel_of_not_refined hb] at hpr
  simp only [Prod.mk.injEq] at hpl hpr
  rcases hg with hg | hg
  · exact hg hpl.2.symm
  · exact hg hpr.2.symm

/-- A range demand of a base's supertype: the base makes the same demand, or is a range inside the
target. -/
theorem rangeDemand_below {a b c : Ty} (h : Subtyping T a b) (ha : a.isRefined = false)
    (hb : b.isRefined = false) (hd : rangeDemand b c = true) :
    rangeDemand a c = true ∨ Subtyping T a c := by
  cases h with
  | base _ => exact .inl hd
  | uintRange hmn =>
      rename_i m n
      cases c with
      | uintRange k =>
          by_cases hk : k < m
          · exact .inl (by simp [rangeDemand, hk])
          · exact .inr (.uintRange (by omega))
      | _ => simp [rangeDemand] at hd
  | uintRangeInt m =>
      cases c with
      | uintRange k =>
          by_cases hk : k < m
          · exact .inl (by simp [rangeDemand, hk])
          · exact .inr (.uintRange (by omega))
      | _ => simp [rangeDemand] at hd
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      exact (Subtyping.unrefined_guard ha hb hpl hpr hg).elim
  | _ => simp [rangeDemand] at hd

/-- A range demand into a base's subtype: the demand reaches the base's supertype, or the source is
already below it. -/
theorem rangeDemand_above {a b c : Ty} (hd : rangeDemand a b = true) (h : Subtyping T b c)
    (hb : b.isRefined = false) (hc : c.isRefined = false) :
    rangeDemand a c = true ∨ Subtyping T a c := by
  cases h with
  | uintRange hkn =>
      rename_i k n
      match a, hd with
      | .base .int, _ => exact .inl rfl
      | .uintRange m, hd =>
          have hkm : k < m := of_decide_eq_true hd
          by_cases hn : n < m
          · exact .inl (by simp [rangeDemand, hn])
          · exact .inr (.uintRange (by omega))
  | uintRangeInt _ =>
      match a, hd with
      | .base .int, _ => exact .inr (.base .int)
      | .uintRange m, _ => exact .inr (.uintRangeInt m)
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      exact (Subtyping.unrefined_guard hb hc hpl hpr hg).elim
  | base b' =>
      match a, b', hd with
      | .base .int, _, hd | .uintRange _, _, hd => simp [rangeDemand] at hd
  | _ =>
      match a, hd with
      | .base .int, hd | .uintRange _, hd => simp [rangeDemand] at hd

/-- Two range demands compose: each narrows to a smaller range. -/
theorem rangeDemand_trans {a b c : Ty} (h1 : rangeDemand a b = true)
    (h2 : rangeDemand b c = true) : rangeDemand a c = true := by
  match a, b, c, h1, h2 with
  | .base .int, .uintRange _, .uintRange _, _, _ => rfl
  | .uintRange m, .uintRange k, .uintRange n, h1, h2 =>
      have h1 : k < m := of_decide_eq_true h1
      have h2 : n < k := of_decide_eq_true h2
      exact decide_eq_true (Nat.lt_trans h2 h1)

/-- A composite that entails its outer range closes by `refinedRange` where the outer bases make a
range demand, and by `refined` where they are related. -/
theorem of_peel_or_at {x z : Ty} (hx : x.WellFormed) (hz : z.WellFormed)
    (hor : rangeDemand x.peel.1 z.peel.1 = true ∨ Subtyping T x.peel.1 z.peel.1)
    (hent : T.EntailsAt x.peel.1 z.peel.1 x.peel.2 z.peel.2) : Subtyping T x z := by
  rcases hor with hrd | hbase
  · exact Subtyping.of_peel_at hrd hent
  · exact Subtyping.of_peel hx hz hbase fun p hp hX => (hent p hp hX).2

/-- Fuel-bounded transitivity. -/
theorem subtyping_trans_aux : (n : Nat) → TransitivityIH T n
  | 0 => by
      intro x y z hn _ _ _ _ _
      have := one_le_sizeOf x
      have := one_le_sizeOf y
      have := one_le_sizeOf z
      omega
  | n + 1 => by
    intro x y z hn hx hy hz h1 h2
    have IH : TransitivityIH T n := subtyping_trans_aux n
    by_cases hbare : x.peel.2 = [] ∧ y.peel.2 = [] ∧ z.peel.2 = []
    · obtain ⟨hxb, hyb, hzb⟩ := hbare
      cases h1 with
      | base b =>
          cases h2 with
          | base _ => exact .base b
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | uintRange h12 =>
          cases h2 with
          | uintRange h23 => exact .uintRange (Nat.le_trans h12 h23)
          | uintRangeInt _ => exact .uintRangeInt _
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | uintRangeInt m =>
          cases h2 with
          | base _ => exact .uintRangeInt m
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | dataSource s =>
          cases h2 with
          | dataSource _ => exact .dataSource s
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | txn =>
          cases h2 with
          | txn => exact .txn
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | fnCompute a b c d' =>
          exact subtyping_trans_fn IH (by omega) hx hy hz hzb
            (.fnCompute a b c d') h2
      | fnData a b c =>
          exact subtyping_trans_fn IH (by omega) hx hy hz hzb
            (.fnData a b c) h2
      | tuple hlen1 hpt1 =>
          rename_i as bs
          cases h2 with
          | tuple hlen2 hpt2 =>
              rename_i cs
              simp only [Ty.tuple.sizeOf_spec] at hn
              exact Subtyping.tuple (hlen1.trans hlen2)
                (subtyping_trans_positions IH (by omega) (fun _ h => hx.tuple_mem h)
                  (fun _ h => hy.tuple_mem h) (fun _ h => hz.tuple_mem h)
                  (Nat.le_of_eq hlen2.symm) hpt1 hpt2)
          | tupleOpen hlen2 hpt2 =>
              rename_i cs
              simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec] at hn
              exact Subtyping.tupleOpen (Nat.le_trans hlen2 (Nat.le_of_eq hlen1.symm))
                (subtyping_trans_positions IH (by omega) (fun _ h => hx.tuple_mem h)
                  (fun _ h => hy.tuple_mem h) (fun _ h => hz.openTuple_mem h) hlen2 hpt1 hpt2)
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | tupleOpen hlen1 hpt1 =>
          rename_i as bs
          cases h2 with
          | openTuple hlen2 hpt2 =>
              rename_i cs
              simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec] at hn
              exact Subtyping.tupleOpen (Nat.le_trans hlen2 hlen1)
                (subtyping_trans_positions IH (by omega) (fun _ h => hx.tuple_mem h)
                  (fun _ h => hy.openTuple_mem h) (fun _ h => hz.openTuple_mem h) hlen2 hpt1
                  hpt2)
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | openTuple hlen1 hpt1 =>
          rename_i as bs
          cases h2 with
          | openTuple hlen2 hpt2 =>
              rename_i cs
              simp only [Ty.openTuple.sizeOf_spec] at hn
              exact Subtyping.openTuple (Nat.le_trans hlen2 hlen1)
                (subtyping_trans_positions IH (by omega) (fun _ h => hx.openTuple_mem h)
                  (fun _ h => hy.openTuple_mem h) (fun _ h => hz.openTuple_mem h) hlen2 hpt1
                  hpt2)
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | record hsome1 hsub1 =>
          cases h2 with
          | record hsome2 hsub2 =>
              rename_i as bs cs
              refine Subtyping.record (fun nkey t1 hm => ?_) (fun nkey t0 t1 hm hlk => ?_)
              · have h2s := hsome2 nkey t1 hm
                obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp h2s
                exact hsome1 nkey tm (lookupBy_mem htm)
              · have h2s := hsome2 nkey t1 hm
                obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp h2s
                have hmm : (nkey, tm) ∈ bs := lookupBy_mem htm
                have hm0 : (nkey, t0) ∈ as := lookupBy_mem hlk
                have s0 := List.sizeOf_lt_of_mem hm0
                have sm := List.sizeOf_lt_of_mem hmm
                have s1 := List.sizeOf_lt_of_mem hm
                refine IH t0 tm t1 ?_ (hx.record_mem hm0) (hy.record_mem hmm)
                  (hz.record_mem hm) (hsub1 nkey t0 tm hmm hlk)
                  (hsub2 nkey tm t1 hm htm)
                simp only [Ty.record.sizeOf_spec] at hn
                simp only [Prod.mk.sizeOf_spec] at s0 sm s1
                omega
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | variant hsome1 hsub1 =>
          cases h2 with
          | variant hsome2 hsub2 =>
              rename_i as bs cs
              refine Subtyping.variant (fun key t0 hm => ?_) (fun key t0 t1 hm hlk => ?_)
              · have h1s := hsome1 key t0 hm
                obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp h1s
                exact hsome2 key tm (lookupBy_mem htm)
              · have h1s := hsome1 key t0 hm
                obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp h1s
                have hmm : (key, tm) ∈ bs := lookupBy_mem htm
                have hm1 : (key, t1) ∈ cs := lookupBy_mem hlk
                have s0 := List.sizeOf_lt_of_mem hm
                have sm := List.sizeOf_lt_of_mem hmm
                have s1 := List.sizeOf_lt_of_mem hm1
                refine IH t0 tm t1 ?_ (hx.variant_mem hm) (hy.variant_mem hmm)
                  (hz.variant_mem hm1) (hsub1 key t0 tm hm htm)
                  (hsub2 key tm t1 hmm hlk)
                simp only [Ty.variant.sizeOf_spec] at hn
                simp only [Prod.mk.sizeOf_spec] at s0 sm s1
                omega
          | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
              rw [hpr] at hzb
              simp only [Ty.peel, Prod.mk.injEq] at hpl hzb
              obtain ⟨-, hl⟩ := hpl
              subst hl
              rcases hg with hg | hg
              · exact absurd rfl hg
              · exact absurd hzb hg
      | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
          rw [hpl] at hxb
          rw [hpr] at hyb
          simp at hxb hyb
          rcases hg with hg | hg
          · exact absurd hxb hg
          · exact absurd hyb hg
    · -- Some side carries a refinement layer: peel all three and compose the two edges. Each edge
      -- either relates its bases and entails its refinements, or makes a range demand and
      -- entails the range with the refinements; a composite with a range demand in it entails the
      -- outer range, and its outer bases make the demand or relate already.
      have hux := Ty.peel_fst_not_refined x
      have huy := Ty.peel_fst_not_refined y
      have huz := Ty.peel_fst_not_refined z
      rcases subtyping_peel_inv h1 with ⟨he1, hs1⟩ | ⟨hd1, he1⟩ <;>
        rcases subtyping_peel_inv h2 with ⟨he2, hs2⟩ | ⟨hd2, he2⟩
      · have hlt : sizeOf x.peel.1 + sizeOf y.peel.1 + sizeOf z.peel.1
            < sizeOf x + sizeOf y + sizeOf z := by
          have hax := Ty.peel_fst_sizeOf_le x
          have hay := Ty.peel_fst_sizeOf_le y
          have haz := Ty.peel_fst_sizeOf_le z
          rcases not_and_or' hbare with h' | h'
          · have := Ty.peel_fst_sizeOf_lt x h'; omega
          · rcases not_and_or' h' with h'' | h''
            · have := Ty.peel_fst_sizeOf_lt y h''; omega
            · have := Ty.peel_fst_sizeOf_lt z h''; omega
        have hbase := IH x.peel.1 y.peel.1 z.peel.1 (by omega)
          hx.peel_fst hy.peel_fst hz.peel_fst hs1 hs2
        exact Subtyping.of_peel hx hz hbase
          (he1.trans (fun _ hp => hs1.inBase_mono hux huy hp) he2)
      · exact of_peel_or_at hx hz (rangeDemand_below hs1 hux huy hd2)
          fun p hp hX => he2 p (hs1.inBase_mono hux huy hp) (he1 p hp hX)
      · exact of_peel_or_at hx hz (rangeDemand_above hd1 hs2 huy huz)
          fun p hp hX =>
            have ⟨hpy, hY⟩ := he1 p hp hX
            ⟨hs2.inBase_mono huy huz hpy, he2 p hpy hY⟩
      · exact Subtyping.of_peel_at (rangeDemand_trans hd1 hd2)
          fun p hp hX =>
            have ⟨hpy, hY⟩ := he1 p hp hX
            he2 p hpy hY

/-- **Transitivity**, with no fragment restriction: any chain of well-formed
types composes. The former canonical-fragment statement and its six identity-acting environments are
subsumed — closing into indices leaves the
relation nothing to reconcile. -/
theorem subtyping_trans {x y z : Ty} (hx : x.WellFormed) (hy : y.WellFormed) (hz : z.WellFormed)
    (h1 : Subtyping T x y) (h2 : Subtyping T y z) : Subtyping T x z :=
  subtyping_trans_aux (sizeOf x + sizeOf y + sizeOf z) x y z (Nat.le_refl _)
    hx hy hz h1 h2

/-! ## Claim order is not observable

`Type::Refinement` layers carry refinements whose order is an artifact of arrival, while the model
represents the refinements as a `List Predicate` so that `Ty.beq` stays propositional equality. The
relation reads a refinement list only as a conjunction (`Predicate.allHold`), which this section
proves rather than asserts: a list may be replaced by any list it is propositionally equivalent to
on either side of the relation. Reordering, duplicating, and widening by an entailed member are
instances (`PropEntails.of_subset`).
-/

/-- Strengthening the **supplied** refinements preserves the relation. -/
theorem subtyping_refinements_left {b z : Ty} {ps qs : List Predicate}
    (hne : qs ≠ []) (hsupp : PropEntails qs ps)
    (h : Subtyping T (.refined b ps) z) : Subtyping T (.refined b qs) z := by
  have hlift : ∀ (p : T.Point), Predicate.allHold (T.atom p) (qs ++ b.peel.2) = true →
      Predicate.allHold (T.atom p) (ps ++ b.peel.2) = true := by
    intro p hq
    rw [Predicate.allHold_append, Bool.and_eq_true] at hq ⊢
    exact ⟨hsupp _ hq.1, hq.2⟩
  have hguard : (Ty.refined b qs).peel.2 ≠ [] ∨ z.peel.2 ≠ [] := .inl (by simp [Ty.peel, hne])
  rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨hrd, hent⟩
  · exact .refined rfl rfl hguard (fun p hp hq => hent p hp (hlift p hq)) hbase
  · exact .refinedRange rfl rfl hguard hrd (fun p hp hq => hent p hp (hlift p hq))

/-- Weakening the **demanded** refinements preserves the relation. -/
theorem subtyping_refinements_right {x b : Ty} {ps qs : List Predicate}
    (hne : qs ≠ []) (hdem : PropEntails ps qs)
    (h : Subtyping T x (.refined b ps)) : Subtyping T x (.refined b qs) := by
  have hlift : ∀ (p : T.Point), Predicate.allHold (T.atom p) (ps ++ b.peel.2) = true →
      Predicate.allHold (T.atom p) (qs ++ b.peel.2) = true := by
    intro p hq
    rw [Predicate.allHold_append, Bool.and_eq_true] at hq ⊢
    exact ⟨hdem _ hq.1, hq.2⟩
  have hguard : x.peel.2 ≠ [] ∨ (Ty.refined b qs).peel.2 ≠ [] := .inr (by simp [Ty.peel, hne])
  rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨hrd, hent⟩
  · exact .refined rfl rfl hguard (fun p hp hX => hlift p (hent p hp hX)) hbase
  · exact .refinedRange rfl rfl hguard hrd fun p hp hX =>
      have ⟨hr, hD⟩ := hent p hp hX
      ⟨hr, hlift p hD⟩

/-- **Claim order is not observable**: two propositionally equivalent refinement lists are
interchangeable on either side of the relation, so the arrival order two bounds happened to meet in
cannot reach typing. -/
theorem subtyping_refinements_perm {b z : Ty} {ps qs : List Predicate}
    (hne : qs ≠ []) (hequiv : propEquiv ps qs = true) :
    Subtyping T (.refined b ps) z ↔ Subtyping T (.refined b qs) z := by
  have hv := propEquiv_iff.mp hequiv
  have hpne : ps ≠ [] := fun h => hne ((propEquiv_nil_iff hequiv).mp h)
  exact ⟨subtyping_refinements_left hne fun v h => (hv v) ▸ h,
         subtyping_refinements_left hpne fun v h => (hv v).symm ▸ h⟩

/-- The same, in demand position. -/
theorem subtyping_refinements_perm_right {x b : Ty} {ps qs : List Predicate}
    (hne : qs ≠ []) (hequiv : propEquiv ps qs = true) :
    Subtyping T x (.refined b ps) ↔ Subtyping T x (.refined b qs) := by
  have hv := propEquiv_iff.mp hequiv
  have hpne : ps ≠ [] := fun h => hne ((propEquiv_nil_iff hequiv).mp h)
  exact ⟨subtyping_refinements_right hne fun v h => (hv v).symm ▸ h,
         subtyping_refinements_right hpne fun v h => (hv v) ▸ h⟩

end CclFormal
