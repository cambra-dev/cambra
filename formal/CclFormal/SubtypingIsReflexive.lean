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
sides. The semantic part relates every type to itself (`Theory.Within.refl`). Under a
name-spelled representation the same proof carries identity-acting morphisms through every rule and
needs their preservation under the codomain extension.
-/

namespace CclFormal

variable {T : Theory}

/-- Every well-formed type is structurally below itself. -/
theorem StructurallyBelow.refl : (t : Ty) → t.WellFormed → StructurallyBelow T t t
  | .base b, _ => .base b
  | .uintRange _, _ => .chain rfl rfl
  | .dataSource s, _ => .dataSource s
  | .txn, _ => .txn
  | .fn n k d c, hwf => by
      cases hwf with
      | fn hd hc =>
        have hcod := StructurallyBelow.refl c hc
        have hdom := StructurallyBelow.refl d hd
        cases k with
        | data => exact .fnData hdom (.refl d) hdom (.refl d) hcod (.refl c)
        | compute =>
            exact .fnCompute trivial (fun h => nomatch h.1) hdom (.refl d) hcod (.refl c)
  | .tuple ts, hwf => by
      cases hwf with
      | tuple hts =>
        refine .tuple rfl fun i t0 t1 h0 h1 => ?_
        rw [h0] at h1
        injection h1 with h
        subst h
        have hm : t0 ∈ ts := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact StructurallyBelow.refl t0 (hts t0 hm)
  | .openTuple ts, hwf => by
      cases hwf with
      | openTuple hts =>
        refine .openTuple (Nat.le_refl _) fun i t0 t1 h0 h1 => ?_
        rw [h0] at h1
        injection h1 with h
        subst h
        have hm : t0 ∈ ts := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact StructurallyBelow.refl t0 (hts t0 hm)
  | .record fs, hwf => by
      cases hwf with
      | record hnd hf =>
        refine .record (fun n t1 hm => ?_) (fun n t0 t1 hm hlk => ?_)
        · rw [lookupBy_of_mem_nodup hnd hm]; rfl
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          exact StructurallyBelow.refl t1 (hf (n, t1) hm)
  | .variant tags, hwf => by
      cases hwf with
      | variant hnd ht =>
        refine .variant (fun k t0 hm => ?_) (fun k t0 t1 hm hlk => ?_)
          (fun k t0 t1 hm hlk => ?_)
        · rw [lookupBy_of_mem_nodup hnd hm]; rfl
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          exact StructurallyBelow.refl t0 (ht (k, t0) hm)
        · rw [lookupBy_of_mem_nodup hnd hm] at hlk
          injection hlk with h
          subst h
          exact .refl t0
  | .refined b ps, hwf => by
      cases hwf with
      | refined _ _ hb => exact .refinedL (.refinedR (StructurallyBelow.refl b hb))
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; try simp at this; omega)
    | (simp at hsz; omega)

/-- **Reflexivity is derivable** (for uniquely-keyed types): the model needs
no analog of `constrain_go`'s trivial-equality short-circuit. -/
theorem Subtyping.refl (t : Ty) (hwf : t.WellFormed) : Subtyping T t t :=
  ⟨StructurallyBelow.refl t hwf, .refl t⟩

end CclFormal
