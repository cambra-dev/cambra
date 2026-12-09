import CclFormal.Subtyping

/-!
# Reflexivity of the concrete subtype relation

`constrain_go` opens with a trivial-equality short-circuit (`lhs == rhs` under identity morphisms →
`Ok`). The model deliberately has no such rule; `Subtyping.refl` proves it *derivable* — which is
the faithfulness condition for omitting it. The proof goes through only for `Ty.WellFormed`
(uniquely-keyed) types: on a duplicate-keyed record the short-circuit and the find-first record arm
genuinely disagree, so the hypothesis is the model naming a builder invariant the Rust leaves
implicit.

Well-formedness is the only hypothesis. A refinement's binding is its index, so the relation
transports nothing between the two sides and the proof is a structural recursion: each head
constructor relates to itself from its children, and a refinement layer is passed over on both
sides, and a codomain relates to itself with the binder in its own domain. The semantic part
relates every type to itself (`Theory.Within.refl`). Under a
name-spelled representation the same proof carries identity-acting morphisms through every rule and
needs their preservation under the codomain extension.
-/

namespace CclFormal

variable {T : Theory}

/-- Every well-formed type is structurally below itself, in every context and at every mode. A
product relates to itself by its product rule, its refinement layers on both sides. -/
theorem StructurallyBelow.refl {Δ : List Binder} {m : Option Path} (t : Ty) (hwf : t.WellFormed) :
    StructurallyBelow T Δ m t t := by
  by_cases hprod : t.peel.1.isProduct = true
  · have hwp := hwf.peel_fst
    have hle := Ty.peel_fst_sizeOf_le t
    generalize hq : t.peel.1 = q at hprod hwp hle
    match q, hprod, hwp with
    | .tuple ts, _, .tuple hts =>
        refine .tuple hq hq rfl fun i t0 t1 h0 h1 => ?_
        rw [h0] at h1
        injection h1 with h
        subst h
        have hm : t0 ∈ ts := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact StructurallyBelow.refl t0 (hts t0 hm)
    | .openTuple ts, _, .openTuple hts =>
        refine .openTuple hq hq (Nat.le_refl _) fun i t0 t1 h0 h1 => ?_
        rw [h0] at h1
        injection h1 with h
        subst h
        have hm : t0 ∈ ts := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact StructurallyBelow.refl t0 (hts t0 hm)
    | .record fs, _, .record hnd hf =>
        refine .record hq hq (fun n t1 hm => ?_) (fun n t0 t1 hm hlk => ?_)
        · rw [lookupBy_of_mem_nodup hnd hm]; rfl
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          have hsz : sizeOf t1 < sizeOf fs := by
            have h' := List.sizeOf_lt_of_mem hm
            rw [Prod.mk.sizeOf_spec] at h'
            omega
          exact StructurallyBelow.refl t1 (hf (n, t1) hm)
  · have hnp : t.peel.1.isProduct = false := by simpa using hprod
    match t, hwf with
    | .base b, _ => exact .base b
    | .uintRange _, _ => exact .chain rfl rfl
    | .dataSource s, _ => exact .dataSource s
    | .txn, _ => exact .txn
    | .fn n k d c, .fn hd hc =>
        have hcod := StructurallyBelow.refl (Δ := .dom d :: Δ) (m := none) c hc
        have hdom := StructurallyBelow.refl (Δ := Δ) (m := none) d hd
        cases k with
        | data => exact .fnData hdom (.refl d) hdom (.refl d) hcod (.refl c)
        | compute =>
            exact .fnCompute trivial (fun h => nomatch h.1) hdom (.refl d) hcod (.refl c)
    | .tuple _, _ => simp [Ty.peel, Ty.isProduct] at hnp
    | .openTuple _, _ => simp [Ty.peel, Ty.isProduct] at hnp
    | .record _, _ => simp [Ty.peel, Ty.isProduct] at hnp
    | .variant tags, .variant hnd ht =>
        refine .variant (fun k t0 hm => ?_) (fun k t0 t1 hm hlk => ?_)
          (fun k t0 t1 hm hlk => ?_)
        · rw [lookupBy_of_mem_nodup hnd hm]; rfl
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          have hsz : sizeOf t0 < sizeOf tags := by
            have h' := List.sizeOf_lt_of_mem hm
            rw [Prod.mk.sizeOf_spec] at h'
            omega
          exact StructurallyBelow.refl t0 (ht (k, t0) hm)
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          exact .refl t0
    | .refined b ps, .refined _ _ hb =>
        have hnb : b.peel.1.isProduct = false := by simpa [Ty.peel] using hnp
        exact .refinedL hnb (.refinedR hnb (StructurallyBelow.refl b hb))
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try simp at hle hsz ⊢
  all_goals omega

/-- **Reflexivity is derivable** (for uniquely-keyed types): the model needs
no analog of `constrain_go`'s trivial-equality short-circuit. -/
theorem Subtyping.refl {Δ : List Binder} (t : Ty) (hwf : t.WellFormed) : Subtyping T Δ t t :=
  ⟨StructurallyBelow.refl t hwf, .refl t⟩

end CclFormal
