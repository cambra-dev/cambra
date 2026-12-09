import CclFormal.MaterializedMergeIsABound
import CclFormal.SubtypingIsTransitive

/-!
# The materialized merge is the least bound, over types

`bounds_merge` varies the subtype-bound direction independently of merge polarity.
`merge_is_least_type` specializes their equality: a well-formed type `u` bounding two successfully
materialized concrete operands in a context `Δ` also bounds their materialized merge there. This
does not assert that the merge bounds those operands.

Leastness has two hypotheses. `u` reads only its own paths, at its root and at every frame
(`OwnReads`). The merge satisfies `MergeExact`:

- The merge is exact, in every context, at its root and at every frame it reaches.
- It carries its codomains at every position it reaches (`CarriesAt`).
- At every positive product merge it reaches, the parts both operands carry hold no function or
  variant (`JoinsFrameFree`).

A frame is related by a full bound, so the structural part of a bound (`sbounds`) takes the frames'
hypotheses too. With the bound below a negative merge of two `compute` slots, each side's codomain
bound is judged with the binder in that side's domain, and the merged codomain with the binder in
the merged domain; `CarriesAt` asks that a bound under the first remain one under the second. With
the bound above a positive merge of two products, each operand's parts are judged with the operand
as their context's root, and the merge's with the merge, which holds more values; a part's edge
moves to the merge's context where the part holds no function or variant (`sbounds_record`).
`MergeIsExact.lean` proves exactness at every negative merge, derives it at a positive one from a
hypothesis on each product the merge joins, and proves the carry-over where no operand's codomain
holds a function or variant (`carriesThrough_of_codomainsCarry`).

`coalesce_wellFormed` establishes candidate-pool well-formedness, and a `#guard` evaluates the
sample's leastness line. See `formal/design.md`, "Bound and leastness hypotheses" and "Checked
samples and their limits".
-/

namespace CclFormal
namespace CompactTy

variable {T : Theory} {Δ : List Binder} {m : Option Path}

/-! ## The side a bound sits on -/

/-- `u` bounds `t` from above or from below, the side a parameter: `bounds T Δ true u t` is
`Subtyping t u` and `bounds T Δ false u t` is `Subtyping u t`. In both, `u` is the bound and `t` the
type it bounds.

The bound's side is independent of the merge's polarity. A positive merge's least bound is an upper
one and a negative merge's is a lower one, so leastness is the diagonal. The off-diagonal is what a
`data` function's domain needs: a domain flips the polarity and the bound's side together, and a
`data` domain is invariant, so it is bounded on both sides. -/
def bounds (T : Theory) (Δ : List Binder) (above : Bool) (u t : Ty) : Prop :=
  if above then Subtyping T Δ t u else Subtyping T Δ u t

theorem bounds_true {u t : Ty} (h : Subtyping T Δ t u) : bounds T Δ true u t := by
  simpa [bounds] using h

theorem bounds_false {u t : Ty} (h : Subtyping T Δ u t) : bounds T Δ false u t := by
  simpa [bounds] using h

theorem of_bounds_true {u t : Ty} (h : bounds T Δ true u t) : Subtyping T Δ t u := by
  simpa [bounds] using h

theorem of_bounds_false {u t : Ty} (h : bounds T Δ false u t) : Subtyping T Δ u t := by
  simpa [bounds] using h

/-- The structural part of `bounds`, at the mode `m`: the shapes no theory reads. -/
def sbounds (T : Theory) (Δ : List Binder) (m : Option Path) (above : Bool) (u t : Ty) : Prop :=
  if above then StructurallyBelow T Δ m t u else StructurallyBelow T Δ m u t

/-- The semantic part of `bounds`: every value of the lower type, read at the root, is one of the
upper's. -/
def wbounds (T : Theory) (Δ : List Binder) (above : Bool) (u t : Ty) : Prop :=
  if above then T.Within Δ t u else T.Within Δ u t

theorem bounds_iff {above : Bool} {u t : Ty} :
    bounds T Δ above u t ↔ sbounds T Δ none above u t ∧ wbounds T Δ above u t := by
  cases above <;> simp [bounds, sbounds, wbounds, Subtyping]

/-- The lower side of a bound: the type it bounds where it sits above, and the bound where it sits
below. A product edge judges its parts with its lower side as their context's root. -/
def lowerOf (above : Bool) (u t : Ty) : Ty := if above then t else u

/-- The structural part passes over refinement layers on both sides of an edge between types other
than products. -/
theorem sbounds_peel_iff {above : Bool} {u t : Ty} (ht : t.peel.1.isProduct = false) :
    sbounds T Δ m above u t ↔ sbounds T Δ m above u.peel.1 t.peel.1 := by
  have hpeeled : ∀ {x y : Ty}, StructurallyBelow T Δ m x.peel.1 y.peel.1 →
      x.peel.1.isProduct = y.peel.1.isProduct := fun h => by
    have := h.isProduct_peel
    rwa [Ty.peel_peel, Ty.peel_peel] at this
  cases above <;> simp only [sbounds, Bool.false_eq_true, if_false, if_true]
  · exact ⟨fun h => (StructurallyBelow.peel_iff (by rw [h.isProduct_peel]; exact ht) ht).mp h,
      fun h => (StructurallyBelow.peel_iff (by rw [hpeeled h]; exact ht) ht).mpr h⟩
  · exact ⟨fun h => (StructurallyBelow.peel_iff ht (by rw [← h.isProduct_peel]; exact ht)).mp h,
      fun h => (StructurallyBelow.peel_iff ht (by rw [← hpeeled h]; exact ht)).mpr h⟩

/-- A materialized product's bare shape, under its rows' refinements and its slot's. -/
theorem peel_attach_withRows {base : Ty} (h : base.isRefined = false) (L : List (List Predicate))
    (c : Option (List Predicate)) : (attachRefinements (withRows L base) c).peel.1 = base := by
  rw [withRows, attachRefinements_attachRefinements h, peel_attachRefinements h]

/-! ## A product's parts

A product edge relates its parts in the context its lhs roots (`partsContext`, `positionContext`),
one context per key. Inside an enclosing product's edge the context reads no lhs of its own. -/

/-- The context a product edge with lhs `x` at mode `m` judges its part at `k` in. -/
def keyContext (Δ : List Binder) (x : Ty) (m : Option Path) : FieldKey → List Binder
  | .idx i => positionContext Δ x m i
  | .name _ => partsContext Δ x m

/-- Inside an enclosing product's edge, a part's context does not depend on the lhs. -/
theorem keyContext_some (Δ : List Binder) (x x' : Ty) (σ : Path) (k : FieldKey) :
    keyContext Δ x (some σ) k = keyContext Δ x' (some σ) k := by
  cases k <;> rfl

/-- A part judged under a lhs is judged under any lhs within it. -/
theorem narrow_key {x y : Ty} (hw : m = none → T.Within Δ x y) (k : FieldKey) {m' : Option Path}
    {t0 t1 : Ty} (h : StructurallyBelow T (keyContext Δ y m k) m' t0 t1) :
    StructurallyBelow T (keyContext Δ x m k) m' t0 t1 := by
  cases k with
  | idx i => exact h.narrow_position hw i
  | name _ => exact h.narrow_parts hw

theorem isProduct_of_productKind {t : Ty} (h : (productKind t).isSome = true) :
    t.isProduct = true := by
  cases t <;> simp_all [productKind, Ty.isProduct]

/-- The positional half of every tuple rule: each position the upper tuple lists resolves in the
lower one, related by `R`. -/
theorem positions_edge {ts bs : List Ty} {R : Nat → Ty → Ty → Prop} (hlen : bs.length ≤ ts.length)
    (hget : ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 → R i t0 t1) :
    ∀ (i : Nat) t, bs[i]? = some t → ∃ s, ts[i]? = some s ∧ R i s t := by
  intro i t hk
  have hi : i < bs.length := by
    rcases Nat.lt_or_ge i bs.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hk
      cases hk
  obtain ⟨s, hs⟩ : ∃ s, ts[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlen)⟩
  exact ⟨s, hs, hget i s t hs hk⟩

/-- A structural product edge, inverted: with one side's bare shape a product, both are, at the same
spelling, every field the upper type demands resolves below it in the lower one, judged in the
part's context, and the closure half holds. One statement for every product rule and for either
operand being the known one, since whether the product under discussion is the lower or the upper
type depends on the bound's side. -/
theorem product_edge {x y : Ty} (h : StructurallyBelow T Δ m x y)
    (hprod : (productKind x.peel.1).isSome = true ∨ (productKind y.peel.1).isSome = true) :
    ∃ k, productKind x.peel.1 = some k ∧ productKind y.peel.1 = some k ∧
      (∀ key t, productAt y.peel.1 key = some t → ∃ s, productAt x.peel.1 key = some s ∧
        StructurallyBelow T (keyContext Δ x m key) (partMode m key) s t) ∧
      ClosedBelow x.peel.1 y.peel.1 := by
  have hxp : x.peel.1.isProduct = true := by
    rcases hprod with hp | hp
    · exact isProduct_of_productKind hp
    · rw [h.isProduct_peel]
      exact isProduct_of_productKind hp
  cases h with
  | tuple hx hy hlen hget =>
    rename_i ts bs
    rw [hx, hy]
    refine ⟨.positional, rfl, rfl, ?_, fun _ => ⟨rfl, ?_⟩⟩
    · rintro (i | n) t hk
      · exact positions_edge (R := fun i s t =>
          StructurallyBelow T (keyContext Δ x m (.idx i)) (partMode m (.idx i)) s t)
          (Nat.le_of_eq hlen.symm) hget i t hk
      · simp [productAt] at hk
    · rintro (i | n) s hk
      · simp only [productAt] at hk ⊢
        have hi : i < ts.length := by
          rcases Nat.lt_or_ge i ts.length with hlt | hge
          · exact hlt
          · rw [List.getElem?_eq_none hge] at hk
            cases hk
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      · simp [productAt] at hk
  | tupleOpen hx hy hlen hget =>
    rw [hx, hy]
    refine ⟨.positional, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · exact positions_edge (R := fun i s t =>
        StructurallyBelow T (keyContext Δ x m (.idx i)) (partMode m (.idx i)) s t) hlen hget i t hk
    · simp [productAt] at hk
  | openTuple hx hy hlen hget =>
    rw [hx, hy]
    refine ⟨.positional, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · exact positions_edge (R := fun i s t =>
        StructurallyBelow T (keyContext Δ x m (.idx i)) (partMode m (.idx i)) s t) hlen hget i t hk
    · simp [productAt] at hk
  | record hx hy hpres hpay =>
    rw [hx, hy]
    refine ⟨.named, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · simp [productAt] at hk
    · simp only [productAt] at hk ⊢
      have hmem := mem_of_lookup hk
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres n t hmem)
      exact ⟨s, by rw [← lookupBy_eq_lookup]; exact hs, hpay n s t hmem hs⟩
  | refinedL hp _ =>
    simp only [Ty.peel] at hxp
    rw [hp] at hxp
    cases hxp
  | refinedR hp h' =>
    rw [h'.isProduct_peel, hp] at hxp
    cases hxp
  | chain ha _ =>
    rw [Ty.isProduct_peel_of_inIntChain ha] at hxp
    cases hxp
  | _ => simp [Ty.peel, Ty.isProduct] at hxp

/-- Construction: matching spellings, a field of the lower type below every field the upper one
demands in the part's context, and the closure half. `Ty.WellFormed` supplies the unique keys the
record rule's membership premise needs. -/
theorem product_of {x y : Ty} {k : KeyKind} (hx : productKind x.peel.1 = some k)
    (hy : productKind y.peel.1 = some k)
    (hndy : ∀ gs : List (String × Ty), y.peel.1 = .record gs → (gs.map (·.1)).Nodup)
    (hfields : ∀ key t, productAt y.peel.1 key = some t → ∃ s, productAt x.peel.1 key = some s ∧
      StructurallyBelow T (keyContext Δ x m key) (partMode m key) s t)
    (hcl : ClosedBelow x.peel.1 y.peel.1) :
    StructurallyBelow T Δ m x y := by
  cases k
  · -- The positional fields give the upper tuple's positions in the lower one.
    have hpos : ∀ {ts bs : List Ty},
        (∀ (i : Nat) (t : Ty), bs[i]? = some t → ∃ s, ts[i]? = some s ∧
          StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) s t) →
        bs.length ≤ ts.length ∧
          ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 →
            StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1 := by
      intro ts bs hf
      refine ⟨?_, fun i t0 t1 h0 h1 => ?_⟩
      · rcases Nat.lt_or_ge ts.length bs.length with hlt | hge
        · obtain ⟨t, ht⟩ : ∃ t, bs[ts.length]? = some t :=
            ⟨_, List.getElem?_eq_getElem hlt⟩
          obtain ⟨s, hs, -⟩ := hf ts.length t ht
          rw [List.getElem?_eq_none (Nat.le_refl _)] at hs
          cases hs
        · exact hge
      · obtain ⟨s, hs, hsub⟩ := hf i t1 h1
        rw [h0] at hs
        cases hs
        exact hsub
    obtain ⟨ts, hxe | hxe⟩ := productKind_positional hx <;>
      obtain ⟨bs, hye | hye⟩ := productKind_positional hy <;>
      rw [hxe, hye] at hfields hcl <;>
      obtain ⟨hlen, hget⟩ := hpos (ts := ts) (bs := bs) (fun i t ht =>
        hfields (.idx i) t (by simpa [productAt] using ht))
    · -- Two closed tuples: the closure half bounds the lower width by the upper one.
      obtain ⟨-, hkeys⟩ := hcl rfl
      have hle : ts.length ≤ bs.length := by
        rcases Nat.lt_or_ge bs.length ts.length with hlt | hge
        · have := hkeys (.idx bs.length) ts[bs.length]
            (by simp only [productAt]; exact List.getElem?_eq_getElem hlt)
          simp only [productAt, List.getElem?_eq_none (Nat.le_refl _)] at this
          cases this
        · exact hge
      exact .tuple hxe hye (by omega) hget
    · exact .tupleOpen hxe hye hlen hget
    · simp [ClosedBelow, productClosed] at hcl
    · exact .openTuple hxe hye hlen hget
  · obtain ⟨fs, hxe⟩ := productKind_named hx
    obtain ⟨gs, hye⟩ := productKind_named hy
    have hnd : (gs.map (·.1)).Nodup := hndy gs hye
    rw [hxe, hye] at hfields
    have hstep : ∀ n t1, (n, t1) ∈ gs → ∃ s, lookupBy fs n = some s ∧
        StructurallyBelow T (partsContext Δ x m) (partMode m (.name n)) s t1 := by
      intro n t1 hmem
      obtain ⟨s, hs, hsub⟩ := hfields (.name n) t1 (by
        rw [productAt, ← lookupBy_eq_lookup]
        exact lookupBy_of_mem_nodup hnd hmem)
      rw [productAt] at hs
      exact ⟨s, by rw [lookupBy_eq_lookup]; exact hs, hsub⟩
    exact .record hxe hye (fun n t1 hmem => by obtain ⟨s, hs, -⟩ := hstep n t1 hmem; simp [hs])
      (fun n t0 t1 hmem hlk => by
        obtain ⟨s, hs, hsub⟩ := hstep n t1 hmem
        rw [hlk] at hs
        cases hs
        exact hsub)

/-! ## Variants, read through the view

The dual reading: a variant's tags run with the edge rather than against it, so the quantifier is
over the lower type's tags and the upper type is the one that must resolve them. Each payload is
related in its own frame, structurally and semantically: `Subtyping`. -/

theorem isVariant_of_inIntChain {x : Ty} (h : inIntChain x = true) : isVariant x = false := by
  cases x with
  | base b => cases b <;> simp_all [inIntChain, isVariant]
  | _ => simp_all [inIntChain, isVariant]

/-- An unrefined type whose bare shape is a product is that product. -/
theorem eq_of_peel_of_not_refined {x p : Ty} (hx : x.isRefined = false) (h : x.peel.1 = p) :
    x = p := by
  rw [Ty.peel_of_not_refined hx] at h
  exact h

/-- A structural variant edge, inverted: with neither operand refined and one of them a variant,
both are, and every tag the lower type may produce the upper one accepts, with the payloads related
in their own frame. -/
theorem variant_edge {x y : Ty} (h : StructurallyBelow T Δ m x y) (hx : x.isRefined = false)
    (hy : y.isRefined = false) (hvar : isVariant x = true ∨ isVariant y = true) :
    isVariant x = true ∧ isVariant y = true ∧
      ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T Δ s t := by
  cases h with
  | variant hacc hpay hwin =>
    refine ⟨rfl, rfl, ?_⟩
    intro k s hk
    simp only [variantAt] at hk ⊢
    have hmem := mem_of_lookup hk
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hacc k s hmem)
    exact ⟨t, by rw [← lookupBy_eq_lookup]; exact ht, hpay k s t hmem ht, hwin k s t hmem ht⟩
  | refinedL => simp [Ty.isRefined] at hx
  | refinedR => simp [Ty.isRefined] at hy
  | chain ha hb =>
    rcases hvar with hv | hv
    · rw [isVariant_of_inIntChain ha] at hv
      cases hv
    · rw [isVariant_of_inIntChain hb] at hv
      cases hv
  | tuple hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hvar with hv | hv <;> simp [isVariant] at hv
  | tupleOpen hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hvar with hv | hv <;> simp [isVariant] at hv
  | openTuple hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hvar with hv | hv <;> simp [isVariant] at hv
  | record hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hvar with hv | hv <;> simp [isVariant] at hv
  | _ => rcases hvar with hv | hv <;> simp [isVariant] at hv

/-- Construction: a variant whose every tag the other accepts above it. `Ty.WellFormed`
supplies the unique tags the rule's membership premise needs, on the lower type this time. -/
theorem variant_of {x y : Ty} (hx : isVariant x = true) (hy : isVariant y = true)
    (hndx : ∀ tags : List (FieldKey × Ty), x = .variant tags → (tags.map (·.1)).Nodup)
    (htags : ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T Δ s t) :
      StructurallyBelow T Δ m x y := by
  obtain ⟨tx, rfl⟩ := isVariant_ex hx
  obtain ⟨ty, rfl⟩ := isVariant_ex hy
  have hnd : (tx.map (·.1)).Nodup := hndx tx rfl
  have hstep : ∀ k s, (k, s) ∈ tx → ∃ t, lookupBy ty k = some t ∧ Subtyping T Δ s t := by
    intro k s hmem
    obtain ⟨t, ht, hsub⟩ := htags k s (by
      rw [variantAt, ← lookupBy_eq_lookup]
      exact lookupBy_of_mem_nodup hnd hmem)
    rw [variantAt] at ht
    exact ⟨t, by rw [lookupBy_eq_lookup]; exact ht, hsub⟩
  have hpay : ∀ k s t, (k, s) ∈ tx → lookupBy ty k = some t → Subtyping T Δ s t := by
    intro k s t hmem hlk
    obtain ⟨t', ht, hsub⟩ := hstep k s hmem
    rw [hlk] at ht
    cases ht
    exact hsub
  exact .variant (fun k s hmem => by obtain ⟨t, ht, -⟩ := hstep k s hmem; simp [ht])
    (fun k s t hmem hlk => (hpay k s t hmem hlk).1) (fun k s t hmem hlk => (hpay k s t hmem hlk).2)

/-! ## Functions, read off the edge -/

/-- Whether a type is a function. -/
def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

theorem isFn_of_inIntChain {x : Ty} (h : inIntChain x = true) : isFn x = false := by
  cases x with
  | base b => cases b <;> simp_all [inIntChain, isFn]
  | _ => simp_all [inIntChain, isFn]

/-- A structural function edge, inverted: with neither operand refined and one of them a function,
both are, their kinds agree, the domain runs against the edge, a `data` domain runs both ways, and
the codomains run with it under the binder at the upper domain. -/
theorem fn_edge {x y : Ty} (h : StructurallyBelow T Δ m x y) (hx : x.isRefined = false)
    (hy : y.isRefined = false) (hfn : isFn x = true ∨ isFn y = true) :
    ∃ n0 n1 k d0 c0 d1 c1, x = .fn n0 k d0 c0 ∧ y = .fn n1 k d1 c1 ∧
      Subtyping T Δ d1 d0 ∧ (k = .data → Subtyping T Δ d0 d1) ∧
      Subtyping T (.dom d1 :: Δ) c0 c1 := by
  cases h with
  | fnCompute hk hnd hdom hdw hcod hcw =>
    rename_i n0 n1 k0 k1 d0 c0 d1 c1
    have hkk : k0 = k1 := by cases k0 <;> cases k1 <;> simp_all [kindOk]
    subst hkk
    exact ⟨n0, n1, k0, d0, c0, d1, c1, rfl, rfl, ⟨hdom, hdw⟩, fun h0 => absurd ⟨h0, h0⟩ hnd,
      ⟨hcod, hcw⟩⟩
  | fnData hdom hdw hinv hiw hcod hcw =>
    exact ⟨_, _, _, _, _, _, _, rfl, rfl, ⟨hdom, hdw⟩, fun _ => ⟨hinv, hiw⟩, ⟨hcod, hcw⟩⟩
  | refinedL => simp [Ty.isRefined] at hx
  | refinedR => simp [Ty.isRefined] at hy
  | chain ha hb =>
    rcases hfn with hf | hf
    · rw [isFn_of_inIntChain ha] at hf
      cases hf
    · rw [isFn_of_inIntChain hb] at hf
      cases hf
  | tuple hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hfn with hf | hf <;> simp [isFn] at hf
  | tupleOpen hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hfn with hf | hf <;> simp [isFn] at hf
  | openTuple hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hfn with hf | hf <;> simp [isFn] at hf
  | record hx' hy' =>
    obtain rfl := eq_of_peel_of_not_refined hx hx'
    obtain rfl := eq_of_peel_of_not_refined hy hy'
    rcases hfn with hf | hf <;> simp [isFn] at hf
  | _ => rcases hfn with hf | hf <;> simp [isFn] at hf

/-- Construction: the same edge, assembled. -/
theorem fn_of {n0 n1 : Option String} {k : FunKind} {d0 c0 d1 c1 : Ty}
    (hdom : Subtyping T Δ d1 d0) (hinv : k = .data → Subtyping T Δ d0 d1)
    (hcod : Subtyping T (.dom d1 :: Δ) c0 c1) :
    StructurallyBelow T Δ m (.fn n0 k d0 c0) (.fn n1 k d1 c1) := by
  cases k
  · exact .fnCompute trivial (by simp) hdom.1 hdom.2 hcod.1 hcod.2
  · exact .fnData hdom.1 hdom.2 (hinv rfl).1 (hinv rfl).2 hcod.1 hcod.2

/-! ## The merged position, slot by slot -/

theorem merge_atoms_slot (pol : Bool) (as bs : List Atom) (c₁ c₂ : Option (List Predicate))
    (has : as ≠ []) (hbs : bs ≠ []) :
    merge pol (.mk as none none none c₁ wd₁) (.mk bs none none none c₂ wd₂)
      = .mk (as ++ bs) none none none
        (mergeSlot pol true (widestRank as) c₁ true (widestRank bs) c₂)
        (mergeWidth pol wd₁ wd₂) := by
  rw [merge.eq_def]
  rcases as with _ | ⟨α, as⟩
  · exact absurd rfl has
  rcases bs with _ | ⟨β, bs⟩
  · exact absurd rfl hbs
  rfl

theorem merge_record_slot (pol : Bool) (ma mb : List (FieldKey × CompactTy))
    (La Lb : List (List Predicate)) (c₁ c₂ : Option (List Predicate)) :
    merge pol (.mk [] (some (ma, La)) none none c₁ wd₁) (.mk [] (some (mb, Lb)) none none c₂ wd₂)
      = .mk [] (some (if pol then intersectMap pol ma mb
          else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone),
          mergeRows pol
            (fun π => mapHasPath ma π && mapHasPath (if pol then intersectMap pol ma mb
              else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)) π)
            (fun π => mapHasPath mb π && mapHasPath (if pol then intersectMap pol ma mb
              else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)) π)
            La Lb))
        none none (mergeRefinements pol c₁ c₂) (mergeWidth pol wd₁ wd₂) := by
  rw [merge.eq_def]
  simp only [namesShape, widestRank, List.isEmpty_nil, Bool.not_true, Option.isSome_some,
    Option.isSome_none, Bool.or_false, Bool.or_true, mergeSlot_unranked, contributed_shaped,
    List.append_nil]

theorem merge_variant_slot (pol : Bool) (ma mb : List (FieldKey × CompactTy))
    (c₁ c₂ : Option (List Predicate)) :
    merge pol (.mk [] none (some ma) none c₁ wd₁) (.mk [] none (some mb) none c₂ wd₂)
      = .mk [] none (some (if pol then
            unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)
          else intersectMap pol ma mb)) none (mergeRefinements pol c₁ c₂)
        (mergeWidth pol wd₁ wd₂) := by
  rw [merge.eq_def]
  simp only [namesShape, widestRank, List.isEmpty_nil, Bool.not_true, Option.isSome_some,
    Option.isSome_none, Bool.or_false, Bool.or_true, mergeSlot_unranked, contributed_shaped,
    List.append_nil]

theorem merge_fn_slot (pol : Bool) (g₁ g₂ : KindMerge × MergeTree (CompactTy × CompactTy))
    (c₁ c₂ : Option (List Predicate)) :
    merge pol (.mk [] none none (some g₁) c₁ wd₁) (.mk [] none none (some g₂) c₂ wd₂)
      = .mk [] none none (some (mergeFun g₁ g₂)) (mergeRefinements pol c₁ c₂)
        (mergeWidth pol wd₁ wd₂) := by
  rw [merge.eq_def]
  simp only [namesShape, widestRank, List.isEmpty_nil, Bool.not_true, Option.isSome_some,
    Option.isSome_none, Bool.or_false, Bool.or_true, mergeSlot_unranked, contributed_shaped,
    List.append_nil]

/-- Materializing the merge forces both operands to the same shape. The merge
leaves a slot absent only when both operands do, so a slot only one of them
carries lands beside the other's and `combine` sees two contributions. -/
theorem merge_shape_agrees (pol : Bool) {as bs : List Atom}
    {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {va vb : Option (List (FieldKey × CompactTy))}
      {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {ca cb : Option (List Predicate)} {tm : Ty}
    (hm : coalesce pol (merge pol (.mk as ra va fa ca wda) (.mk bs rb vb fb cb wdb))
      = .ok (some tm)) :
    (ra = none ∧ rb = none ∧ va = none ∧ vb = none ∧ fa = none ∧ fb = none) ∨
    (as = [] ∧ bs = [] ∧ va = none ∧ vb = none ∧ fa = none ∧ fb = none) ∨
    (as = [] ∧ bs = [] ∧ ra = none ∧ rb = none ∧ fa = none ∧ fb = none) ∨
    (as = [] ∧ bs = [] ∧ ra = none ∧ rb = none ∧ va = none ∧ vb = none) := by
  obtain ⟨r, v, f, heq, hr, hv, hf⟩ := merge_slots pol as bs ra rb va vb fa fb ca cb
  rw [heq] at hm
  have hnil : as ++ bs = [] → as = [] ∧ bs = [] := by
    intro h
    exact ⟨List.append_eq_nil_iff.mp h |>.1, List.append_eq_nil_iff.mp h |>.2⟩
  rcases coalesce_shape pol hm with ⟨-, h2, h3, h4⟩ | ⟨h1, -, h3, h4⟩
    | ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h3, -⟩
  · exact Or.inl ⟨(hr.mp h2).1, (hr.mp h2).2, (hv.mp h3).1, (hv.mp h3).2,
      (hf.mp h4).1, (hf.mp h4).2⟩
  · exact Or.inr (Or.inl ⟨(hnil h1).1, (hnil h1).2, (hv.mp h3).1, (hv.mp h3).2,
      (hf.mp h4).1, (hf.mp h4).2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(hnil h1).1, (hnil h1).2, (hr.mp h2).1, (hr.mp h2).2,
      (hf.mp h4).1, (hf.mp h4).2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(hnil h1).1, (hnil h1).2, (hr.mp h2).1, (hr.mp h2).2,
      (hv.mp h3).1, (hv.mp h3).2⟩))

/-! ## Edges, on the bound's side

The edge inversions above are stated on `StructurallyBelow`, whose lower and upper types swap with
the bound's side. Restated on `sbounds`, the payload relation comes out the same on either side, and
only which of the two must resolve the other's keys flips. A product's fields are related
structurally, in the context the lower side roots (`lowerOf`). A variant's payloads and a function's
domain and codomain are each related as an edge of their own, by `bounds`. -/

theorem product_sbounds_edge (above : Bool) {P y : Ty} (h : sbounds T Δ m above y P)
    (hP : (productKind P.peel.1).isSome = true) :
    ∃ k, productKind P.peel.1 = some k ∧ productKind y.peel.1 = some k ∧
      (if above then
        ∀ key t, productAt y.peel.1 key = some t → (productAt P.peel.1 key).isSome = true
      else ∀ key s, productAt P.peel.1 key = some s → (productAt y.peel.1 key).isSome = true) ∧
      (∀ key s t, productAt P.peel.1 key = some s → productAt y.peel.1 key = some t →
        sbounds T (keyContext Δ (lowerOf above y P) m key) (partMode m key) above t s) ∧
      (if above then ClosedBelow P.peel.1 y.peel.1 else ClosedBelow y.peel.1 P.peel.1) := by
  cases above
  · obtain ⟨k, hky, hkP, hfields, hcl⟩ := product_edge (by simpa [sbounds] using h) (Or.inr hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [Bool.false_eq_true, if_false]
      intro key s hs
      obtain ⟨t, ht, -⟩ := hfields key s hs
      simp [ht]
    · intro key s t hs ht
      obtain ⟨t', ht', hsub⟩ := hfields key s hs
      rw [ht] at ht'
      cases ht'
      simpa [sbounds, lowerOf] using hsub
  · obtain ⟨k, hkP, hky, hfields, hcl⟩ := product_edge (by simpa [sbounds] using h) (Or.inl hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [if_true]
      intro key t ht
      obtain ⟨s, hs, -⟩ := hfields key t ht
      simp [hs]
    · intro key s t hs ht
      obtain ⟨s', hs', hsub⟩ := hfields key t ht
      rw [hs] at hs'
      cases hs'
      simpa [sbounds, lowerOf] using hsub

theorem product_sbounds_of (above : Bool) {P y : Ty} {k : KeyKind}
    (hP : productKind P.peel.1 = some k) (hy : productKind y.peel.1 = some k)
    (hndP : ∀ gs : List (String × Ty), P.peel.1 = .record gs → (gs.map (·.1)).Nodup)
    (hndy : ∀ gs : List (String × Ty), y.peel.1 = .record gs → (gs.map (·.1)).Nodup)
    (hpres : if above then
        ∀ key t, productAt y.peel.1 key = some t → (productAt P.peel.1 key).isSome = true
      else ∀ key s, productAt P.peel.1 key = some s → (productAt y.peel.1 key).isSome = true)
    (hpay : ∀ key s t, productAt P.peel.1 key = some s → productAt y.peel.1 key = some t →
      sbounds T (keyContext Δ (lowerOf above y P) m key) (partMode m key) above t s)
    (hcl : if above then ClosedBelow P.peel.1 y.peel.1 else ClosedBelow y.peel.1 P.peel.1) :
    sbounds T Δ m above y P := by
  cases above
  · simp only [Bool.false_eq_true, if_false] at hpres hcl
    simp only [sbounds, Bool.false_eq_true, if_false]
    refine product_of hy hP hndP (fun key s hs => ?_) hcl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hpres key s hs)
    exact ⟨t, ht, by simpa [sbounds, lowerOf] using hpay key s t hs ht⟩
  · simp only [if_true] at hpres hcl
    simp only [sbounds, if_true]
    refine product_of hP hy hndy (fun key t ht => ?_) hcl
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres key t ht)
    exact ⟨s, hs, by simpa [sbounds, lowerOf] using hpay key s t hs ht⟩

theorem variant_sbounds_edge (above : Bool) {P y : Ty} (h : sbounds T Δ m above y P)
    (hP : isVariant P = true) (hnP : P.isRefined = false) (hny : y.isRefined = false) :
    isVariant y = true ∧
      (if above then ∀ key s, variantAt P key = some s → (variantAt y key).isSome = true
        else ∀ key t, variantAt y key = some t → (variantAt P key).isSome = true) ∧
      (∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T Δ above t s) := by
  cases above
  · obtain ⟨hy, -, htags⟩ := variant_edge (by simpa [sbounds] using h) hny hnP (Or.inr hP)
    refine ⟨hy, ?_, ?_⟩
    · simp only [Bool.false_eq_true, if_false]
      intro key t ht
      obtain ⟨s, hs, -⟩ := htags key t ht
      simp [hs]
    · intro key s t hs ht
      obtain ⟨s', hs', hsub⟩ := htags key t ht
      rw [hs] at hs'
      cases hs'
      exact bounds_false hsub
  · obtain ⟨-, hy, htags⟩ := variant_edge (by simpa [sbounds] using h) hnP hny (Or.inl hP)
    refine ⟨hy, ?_, ?_⟩
    · simp only [if_true]
      intro key s hs
      obtain ⟨t, ht, -⟩ := htags key s hs
      simp [ht]
    · intro key s t hs ht
      obtain ⟨t', ht', hsub⟩ := htags key s hs
      rw [ht] at ht'
      cases ht'
      exact bounds_true hsub

theorem variant_sbounds_of (above : Bool) {P y : Ty}
    (hP : isVariant P = true) (hy : isVariant y = true)
    (hndP : ∀ tags : List (FieldKey × Ty), P = .variant tags → (tags.map (·.1)).Nodup)
    (hndy : ∀ tags : List (FieldKey × Ty), y = .variant tags → (tags.map (·.1)).Nodup)
    (hpres : if above then ∀ key s, variantAt P key = some s → (variantAt y key).isSome = true
      else ∀ key t, variantAt y key = some t → (variantAt P key).isSome = true)
    (hpay : ∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T Δ above t s) :
    sbounds T Δ m above y P := by
  cases above
  · simp only [Bool.false_eq_true, if_false] at hpres
    simp only [sbounds, Bool.false_eq_true, if_false]
    refine variant_of hy hP hndy fun key t ht => ?_
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres key t ht)
    exact ⟨s, hs, of_bounds_false (hpay key s t hs ht)⟩
  · simp only [if_true] at hpres
    simp only [sbounds, if_true]
    refine variant_of hP hy hndP fun key s hs => ?_
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hpres key s hs)
    exact ⟨t, ht, of_bounds_true (hpay key s t hs ht)⟩

/-- A function bounded by a structural edge: the bound is a function of the same kind, its domain
bounds the domain on the other side, and its codomain bounds the codomain under the binder at the
upper side's domain. -/
theorem fn_sbounds_edge (above : Bool) {n0 : Option String} {k : FunKind} {d0 c0 y : Ty}
    (h : sbounds T Δ m above y (.fn n0 k d0 c0)) (hny : y.isRefined = false) :
    ∃ n1 du cu, y = .fn n1 k du cu ∧ bounds T Δ (!above) du d0 ∧
      (k = .data → bounds T Δ above du d0) ∧
      bounds T (.dom (if above then du else d0) :: Δ) above cu c0 := by
  cases above
  · obtain ⟨n1, n0', k', du, cu, d0', c0', rfl, heq, hdom, hinv, hcod⟩ :=
      fn_edge (by simpa [sbounds] using h) hny rfl (Or.inr rfl)
    cases heq
    exact ⟨n1, du, cu, rfl, bounds_true hdom, fun hk => bounds_false (hinv hk),
      bounds_false hcod⟩
  · obtain ⟨n0', n1, k', d0', c0', du, cu, heq, rfl, hdom, hinv, hcod⟩ :=
      fn_edge (by simpa [sbounds] using h) rfl hny (Or.inl rfl)
    cases heq
    exact ⟨n1, du, cu, rfl, bounds_false hdom, fun hk => bounds_true (hinv hk),
      bounds_true hcod⟩

theorem fn_sbounds_of (above : Bool) {n0 n1 : Option String} {k : FunKind} {d0 c0 du cu : Ty}
    (hdom : bounds T Δ (!above) du d0) (hinv : k = .data → bounds T Δ above du d0)
    (hcod : bounds T (.dom (if above then du else d0) :: Δ) above cu c0) :
    sbounds T Δ m above (.fn n1 k du cu) (.fn n0 k d0 c0) := by
  cases above
  · simp only [sbounds, Bool.false_eq_true, if_false]
    exact fn_of (of_bounds_true hdom) (fun hk => of_bounds_false (hinv hk)) (of_bounds_false hcod)
  · simp only [sbounds, if_true]
    exact fn_of (of_bounds_false hdom) (fun hk => of_bounds_true (hinv hk)) (of_bounds_true hcod)

theorem isProduct_of_isVariant {P : Ty} (h : isVariant P = true) : P.isProduct = false := by
  cases P <;> simp_all [isVariant, Ty.isProduct]

theorem isProduct_of_atomShapes {pol : Bool} {as : List Atom} {s : Ty}
    (h : atomShapes pol as = [s]) : s.isProduct = false := by
  obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton h
  cases α <;> rfl

/-- The structural part passes over the slot's refinements of a materialized type other than a
product. -/
theorem sbounds_peel_attach {above : Bool} {u t : Ty} (hnr : t.isRefined = false)
    (hnp : t.isProduct = false) (c : Option (List Predicate)) :
    sbounds T Δ m above u (attachRefinements t c) ↔ sbounds T Δ m above u.peel.1 t := by
  have hp : (attachRefinements t c).peel.1.isProduct = false := by
    rw [peel_attachRefinements hnr]
    exact hnp
  rw [sbounds_peel_iff hp, peel_attachRefinements hnr]

/-- A field of a well-formed product is well-formed. -/
theorem productAt_wellFormed {y : Ty} {k : FieldKey} {t : Ty} (hwy : y.WellFormed)
    (h : productAt y k = some t) :
    t.WellFormed := by
  cases y <;> cases k <;> simp only [productAt] at h <;> try cases h
  · exact hwy.tuple_mem (List.mem_of_getElem? h)
  · exact hwy.openTuple_mem (List.mem_of_getElem? h)
  · exact hwy.record_mem (mem_of_lookup h)

/-- A payload of a well-formed variant is well-formed. -/
theorem variantAt_wellFormed {y : Ty} {k : FieldKey} {t : Ty} (hwy : y.WellFormed)
    (h : variantAt y k = some t) :
    t.WellFormed := by
  cases y <;> simp only [variantAt] at h <;> try cases h
  exact hwy.variant_mem (mem_of_lookup h)

/-! ## The keyed core

A record's key set intersects at a positive position and unites at a negative one, and a variant's
does the opposite; the payload merges at the outer polarity either way. So the operation is a
parameter, and what the two cases share — the
payload's bound — is stated once against it. -/

/-- The keyed slot a merge produces, with the key rule as a parameter — the shape
`compact.rs`'s `merge_keyed` has. `Merge.lean` splits that into `intersectMap` and `unionMap`
because `merge` reads the rule off the slot and the polarity together; this puts the two back under
one name for the cases that are indifferent to
which. -/
def mergeKeyed (intersectKeys pol : Bool) (ma mb : List (FieldKey × CompactTy)) : List
    (FieldKey × CompactTy) :=
  if intersectKeys then intersectMap pol ma mb else unionMap pol ma mb

theorem mergeKeyed_lookup (intersectKeys pol : Bool) (ma mb : List (FieldKey × CompactTy))
    (k : FieldKey) :
    (mergeKeyed intersectKeys pol ma mb).lookup k =
      match ma.lookup k, mb.lookup k with
      | some v, some w => some (merge pol v w)
      | some v, none => if intersectKeys then none else some v
      | none, some w => if intersectKeys then none else some w
      | none, none => none := by
  cases intersectKeys <;> simp only [mergeKeyed, if_true, Bool.false_eq_true, if_false]
  · rw [unionMap_lookup]
    rcases ma.lookup k with _ | v <;> rcases mb.lookup k with _ | w <;> rfl
  · rw [intersectMap_lookup]
    rcases ma.lookup k with _ | v <;> rcases mb.lookup k with _ | w <;> rfl

/-- A key the merged map carries came from one of the operands. -/
theorem mergeKeyed_key {intersectKeys pol : Bool} {ma mb : List (FieldKey × CompactTy)}
    {k : FieldKey}
    {vw : CompactTy} (h : (mergeKeyed intersectKeys pol ma mb).lookup k = some vw) :
    (ma.lookup k).isSome = true ∨ (mb.lookup k).isSome = true := by
  rw [mergeKeyed_lookup] at h
  rcases hva : ma.lookup k with _ | v <;> rcases hvb : mb.lookup k with _ | w <;>
    rw [hva, hvb] at h
  · cases h
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The merged payload's relation: a property of materializations, here a bound, that both
operands' payloads at a key have and that the merge carries from two payloads to their merge, the
merged payload has. Where only one operand carries the key the merge copies its payload, so there
is nothing to combine. -/
theorem keyed_payload_rel (intersectKeys pol : Bool) (R : Ty → Prop)
    {ma mb : List (FieldKey × CompactTy)} {k : FieldKey} {vw : CompactTy} {sm : Ty}
    (ih : ∀ (v w : CompactTy) (tv tw tvw : Ty), ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) → R tv → R tw → R tvw)
    (hM : (mergeKeyed intersectKeys pol ma mb).lookup k = some vw)
    (hsm : coalesce pol vw = .ok (some sm))
    (hta : ∀ v, ma.lookup k = some v → ∃ sa, coalesce pol v = .ok (some sa) ∧ R sa)
    (htb : ∀ w, mb.lookup k = some w → ∃ sb, coalesce pol w = .ok (some sb) ∧ R sb) :
    R sm := by
  rw [mergeKeyed_lookup] at hM
  rcases hva : ma.lookup k with _ | v <;> rcases hvb : mb.lookup k with _ | w <;>
    rw [hva, hvb] at hM
  · cases hM
  · cases intersectKeys
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hM
      subst hM
      obtain ⟨sb, hcb, hbb⟩ := htb w hvb
      rw [hcb] at hsm
      cases hsm
      exact hbb
    · cases hM
  · cases intersectKeys
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hM
      subst hM
      obtain ⟨sa, hca, hba⟩ := hta v hva
      rw [hca] at hsm
      cases hsm
      exact hba
    · cases hM
  · simp only [Option.some.injEq] at hM
    subst hM
    obtain ⟨sa, hca, hba⟩ := hta v hva
    obtain ⟨sb, hcb, hbb⟩ := htb w hvb
    exact ih v w sa sb sm hva hvb hca hcb hsm hba hbb

/-- A closed product is a tuple, so it is spelled by position. -/
theorem productKind_of_closed {x : Ty} (h : productClosed x = true) :
    productKind x = some .positional := by
  cases x <;> simp_all [productClosed, productKind]

/-- A merge that answers a closed width had closed operands of that width: both of them at a
positive position, where any open operand leaves the join open, and at least one at a negative
position, where a closed width meets an open one at the closed one. -/
theorem TupleWidth.merge_eq_exactly {pol : Bool} {a b : TupleWidth} {n : Nat}
    (h : a.merge pol b = .exactly n) :
    if pol then a = .exactly n ∧ b = .exactly n else a = .exactly n ∨ b = .exactly n := by
  rcases a with m | ⟨p, _ | c⟩ | _ <;> rcases b with k | ⟨q, _ | d⟩ | _ <;> cases pol <;>
    simp only [TupleWidth.merge, Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
    (repeat' split at h) <;> simp_all

/-! ## Parts holding no function or variant

A type holding no function or variant through its products (`Ty.FrameFree`) is related by the leaf
and product rules alone. Those rules pass the context and the mode to the parts and read neither, so
such an edge holds in every context and at every mode (`StructurallyBelow.reframe`). -/

/-- A position holding no function or variant, through its fields, and no range atom unless
`ranges`. -/
inductive FrameFree (ranges : Bool) : CompactTy → Prop where
  | mk {as : List Atom} {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {c : Option (List Predicate)} {wd : Option TupleWidth} :
      (ranges = false → ∀ α ∈ as, ∀ n, α ≠ .uintRange n) →
      (∀ m L, r = some (m, L) → ∀ k v, m.lookup k = some v → FrameFree ranges v) →
      FrameFree ranges (.mk as r none none c wd)

/-- A type holding no function or variant through its products, and no range leaf unless
`ranges`. -/
inductive _root_.CclFormal.Ty.FrameFree (ranges : Bool) : Ty → Prop where
  | base (b : BaseTy) : Ty.FrameFree ranges (.base b)
  | uintRange (n : Nat) : ranges = true → Ty.FrameFree ranges (.uintRange n)
  | dataSource (s : String) : Ty.FrameFree ranges (.dataSource s)
  | txn : Ty.FrameFree ranges .txn
  | tuple {ts : List Ty} : (∀ t ∈ ts, Ty.FrameFree ranges t) → Ty.FrameFree ranges (.tuple ts)
  | openTuple {ts : List Ty} : (∀ t ∈ ts, Ty.FrameFree ranges t) →
      Ty.FrameFree ranges (.openTuple ts)
  | record {fs : List (String × Ty)} : (∀ f ∈ fs, Ty.FrameFree ranges f.2) →
      Ty.FrameFree ranges (.record fs)
  | refined {b : Ty} {ps : List Predicate} : Ty.FrameFree ranges b →
      Ty.FrameFree ranges (.refined b ps)

theorem FrameFree.ranges {c : CompactTy} (h : FrameFree false c) : FrameFree true c := by
  induction h with
  | mk _ _ ih => exact .mk (fun h => by cases h) ih

/-- The fields of a frame-free position are frame-free. -/
theorem FrameFree.field {ranges : Bool} {as : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {va : Option (List (FieldKey × CompactTy))}
    {fa : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    {wd : Option TupleWidth} (h : FrameFree ranges (.mk as (some (m, L)) va fa c wd)) {k : FieldKey}
    {v : CompactTy} (hv : m.lookup k = some v) : FrameFree ranges v := by
  cases h with
  | mk _ hf => exact hf m L rfl k v hv

theorem _root_.CclFormal.Ty.FrameFree.attach {ranges : Bool} {t : Ty} (h : Ty.FrameFree ranges t) :
    (c : Option (List Predicate)) → Ty.FrameFree ranges (attachRefinements t c)
  | none => h
  | some [] => h
  | some (_ :: _) => by
    cases h with
    | refined hb => exact .refined hb
    | base b => exact .refined (.base b)
    | uintRange n hn => exact .refined (.uintRange n hn)
    | dataSource s => exact .refined (.dataSource s)
    | txn => exact .refined .txn
    | tuple hts => exact .refined (.tuple hts)
    | openTuple hts => exact .refined (.openTuple hts)
    | record hfs => exact .refined (.record hfs)

theorem _root_.CclFormal.Ty.FrameFree.peel_fst {ranges : Bool} : {t : Ty} →
    Ty.FrameFree ranges t → Ty.FrameFree ranges t.peel.1
  | .refined b _, .refined h => Ty.FrameFree.peel_fst (t := b) h
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h | .tuple _, h
  | .openTuple _, h | .record _, h | .variant _, h => h

theorem _root_.CclFormal.Ty.FrameFree.of_peel_fst {ranges : Bool} : {t : Ty} →
    Ty.FrameFree ranges t.peel.1 → Ty.FrameFree ranges t
  | .refined _ _, h => .refined (Ty.FrameFree.of_peel_fst h)
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h | .tuple _, h
  | .openTuple _, h | .record _, h | .variant _, h => h

theorem _root_.CclFormal.Ty.FrameFree.of_inIntChain {t : Ty} (h : inIntChain t = true) :
    Ty.FrameFree true t := by
  match t, h with
  | .base .int, _ => exact .base _
  | .uintRange n, _ => exact .uintRange n rfl

/-- A product is frame-free where each of its fields is. -/
theorem _root_.CclFormal.Ty.FrameFree.product {ranges : Bool} {base : Ty}
    (hk : (productKind base).isSome = true)
    (hnd : ∀ gs : List (String × Ty), base = .record gs → (gs.map (·.1)).Nodup)
    (h : ∀ k t, productAt base k = some t → Ty.FrameFree ranges t) : Ty.FrameFree ranges base := by
  cases base with
  | tuple ts =>
    refine .tuple fun t ht => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    exact h (.idx i) t hi
  | openTuple ts =>
    refine .openTuple fun t ht => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    exact h (.idx i) t hi
  | record fs =>
    refine .record fun f hf => ?_
    have hl : List.lookup f.1 fs = some f.2 := by
      rw [← lookupBy_eq_lookup]
      exact lookupBy_of_mem_nodup (hnd fs rfl) hf
    exact h (.name f.1) f.2 hl
  | _ => simp [productKind] at hk

theorem productKind_isSome_of_keys {B : Ty} {m : List (FieldKey × CompactTy)} (hne : m ≠ [])
    (hk : ∀ k ∈ m.map Prod.fst, productKind B = some (keyKind k)) :
    (productKind B).isSome = true := by
  obtain ⟨k, hk'⟩ := exists_mem_keys hne
  rw [hk k hk']
  rfl

/-- A frame-free position materializes to a frame-free type. -/
theorem frameFree_coalesce {ranges pol : Bool} {c : CompactTy} (h : FrameFree ranges c) :
    keysUnique c = true → ∀ {ty : Ty}, coalesce pol c = .ok (some ty) → Ty.FrameFree ranges ty := by
  induction h with
  | @mk as r cc wd hat _ ih =>
    intro hku ty hc
    rcases coalesce_shape pol hc with ⟨-, rfl, -, -⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, -, -⟩
      | ⟨-, -, ⟨m, hv⟩, -⟩ | ⟨-, -, -, ⟨g, hf⟩⟩
    · obtain ⟨t, hs, rfl, -, -⟩ := coalesce_atoms_ok pol hc
      obtain ⟨⟨α, hα, rfl⟩, -⟩ := atomShapes_singleton hs
      refine Ty.FrameFree.attach ?_ cc
      cases α with
      | prim b => exact .base b
      | uintRange n =>
        cases ranges
        · exact absurd rfl (hat rfl _ hα n)
        · exact .uintRange n rfl
      | source s => exact .dataSource s
      | txn => exact .txn
    · obtain ⟨hnd, hkf⟩ := (keysUnique_iff.mp hku).1 m L rfl
      obtain ⟨base, rfl, -, hne, hkind, -, hbw, hnp, -⟩ := coalesce_record_view pol hnd hc
      refine Ty.FrameFree.attach ?_ cc
      unfold withRows
      refine Ty.FrameFree.attach ?_ _
      refine Ty.FrameFree.product (productKind_isSome_of_keys hne hkind) hnp fun k t hkt => ?_
      obtain ⟨v, hv, hcv⟩ := hbw k t hkt
      exact ih m L rfl k v hv ((keysUniqueFields_iff m).mp hkf (k, v) (mem_of_lookup hv)) hcv
    · cases hv
    · cases hf

/-- The merge of two frame-free positions is frame-free. -/
theorem frameFree_merge {ranges : Bool} (pol : Bool) {a : CompactTy} (ha : FrameFree ranges a) :
    ∀ {b : CompactTy}, FrameFree ranges b → FrameFree ranges (merge pol a b) := by
  induction ha with
  | @mk as1 r1 c1 wd1 hat1 hf1 ih =>
    intro b hb
    cases hb with
    | @mk as2 r2 c2 wd2 hat2 hf2 =>
      rw [merge.eq_def]
      refine .mk ?_ ?_
      · intro hr α hα n
        rcases List.mem_append.mp hα with h | h
        · exact hat1 hr α h n
        · exact hat2 hr α h n
      · intro m L hm k v hv
        rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩
        · cases hm
        · exact hf2 m L hm k v hv
        · exact hf1 m L hm k v hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          have hk : (mergeKeyed pol pol m1 m2).lookup k = some v := hv
          rw [mergeKeyed_lookup] at hk
          rcases h1 : m1.lookup k with _ | v1 <;> rcases h2 : m2.lookup k with _ | v2 <;>
            rw [h1, h2] at hk
          · cases hk
          · cases pol <;> simp only [Bool.false_eq_true, if_false, if_true, Option.some.injEq,
              reduceCtorEq] at hk
            subst hk
            exact hf2 _ _ rfl k _ h2
          · cases pol <;> simp only [Bool.false_eq_true, if_false, if_true, Option.some.injEq,
              reduceCtorEq] at hk
            subst hk
            exact hf1 _ _ rfl k _ h1
          · simp only [Option.some.injEq] at hk
            subst hk
            exact ih _ _ rfl k v1 h1 (hf2 _ _ rfl k v2 h2)

/-- A position of a list at least as long as one holding position `i`. -/
theorem exists_getElem?_of_length_le {α β : Type} {a : List α} {b : List β} {i : Nat} {t : β}
    (hlen : b.length ≤ a.length) (h : b[i]? = some t) : ∃ s, a[i]? = some s := by
  have hi : i < b.length := by
    rcases Nat.lt_or_ge i b.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at h
      cases h
  exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlen)⟩

/-- Below a frame-free type, the structural relation reads no context and no mode: no function or
variant rule applies, and those are the rules that relate an edge of their own in a context they
extend. -/
theorem _root_.CclFormal.StructurallyBelow.reframe {x y : Ty} (h : StructurallyBelow T Δ m x y) :
    ∀ {ranges : Bool}, Ty.FrameFree ranges y → ∀ Δ' m', StructurallyBelow T Δ' m' x y := by
  induction h with
  | base b => intro _ _ _ _; exact .base b
  | chain hx hy => intro _ _ _ _; exact .chain hx hy
  | dataSource s => intro _ _ _ _; exact .dataSource s
  | txn => intro _ _ _ _; exact .txn
  | fnCompute => intro _ hy; cases hy
  | fnData => intro _ hy; cases hy
  | tuple hx hy' hlen _ ih =>
    intro _ hy Δ' m'
    have hb := hy.peel_fst
    rw [hy'] at hb
    cases hb with
    | tuple hts =>
      exact .tuple hx hy' hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hts t1 (List.mem_of_getElem? h1)) _ _
  | tupleOpen hx hy' hlen _ ih =>
    intro _ hy Δ' m'
    have hb := hy.peel_fst
    rw [hy'] at hb
    cases hb with
    | openTuple hts =>
      exact .tupleOpen hx hy' hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hts t1 (List.mem_of_getElem? h1)) _ _
  | openTuple hx hy' hlen _ ih =>
    intro _ hy Δ' m'
    have hb := hy.peel_fst
    rw [hy'] at hb
    cases hb with
    | openTuple hts =>
      exact .openTuple hx hy' hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hts t1 (List.mem_of_getElem? h1)) _ _
  | record hx hy' hsome _ ih =>
    intro _ hy Δ' m'
    have hb := hy.peel_fst
    rw [hy'] at hb
    cases hb with
    | record hfs =>
      exact .record hx hy' hsome fun n t0 t1 hm hl => ih n t0 t1 hm hl (hfs (n, t1) hm) _ _
  | variant => intro _ hy; cases hy
  | refinedL hp _ ih => intro _ hy Δ' m'; exact .refinedL hp (ih hy Δ' m')
  | refinedR hp _ ih =>
    intro _ hy Δ' m'
    cases hy with
    | refined hb => exact .refinedR hp (ih hb Δ' m')

/-- Above a frame-free type, the structural relation reaches only frame-free types. -/
theorem _root_.CclFormal.StructurallyBelow.frameFree_right {x y : Ty}
    (h : StructurallyBelow T Δ m x y) : Ty.FrameFree true x → Ty.FrameFree true y := by
  induction h with
  | base b => intro _; exact .base b
  | chain _ hb => intro _; exact Ty.FrameFree.of_inIntChain hb
  | dataSource s => intro _; exact .dataSource s
  | txn => intro _; exact .txn
  | fnCompute => intro hx; cases hx
  | fnData => intro hx; cases hx
  | @tuple Δ m x y a b hx hy hlen _ ih =>
    intro hfx
    have ha := hfx.peel_fst
    rw [hx] at ha
    refine Ty.FrameFree.of_peel_fst ?_
    rw [hy]
    cases ha with
    | tuple hts =>
      refine .tuple fun t ht => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨s, hs⟩ := exists_getElem?_of_length_le (Nat.le_of_eq hlen.symm) hi
      exact ih i s t hs hi (hts s (List.mem_of_getElem? hs))
  | @tupleOpen Δ m x y a b hx hy hlen _ ih =>
    intro hfx
    have ha := hfx.peel_fst
    rw [hx] at ha
    refine Ty.FrameFree.of_peel_fst ?_
    rw [hy]
    cases ha with
    | tuple hts =>
      refine .openTuple fun t ht => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨s, hs⟩ := exists_getElem?_of_length_le hlen hi
      exact ih i s t hs hi (hts s (List.mem_of_getElem? hs))
  | @openTuple Δ m x y a b hx hy hlen _ ih =>
    intro hfx
    have ha := hfx.peel_fst
    rw [hx] at ha
    refine Ty.FrameFree.of_peel_fst ?_
    rw [hy]
    cases ha with
    | openTuple hts =>
      refine .openTuple fun t ht => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨s, hs⟩ := exists_getElem?_of_length_le hlen hi
      exact ih i s t hs hi (hts s (List.mem_of_getElem? hs))
  | @record Δ m x y a b hx hy hsome _ ih =>
    intro hfx
    have ha := hfx.peel_fst
    rw [hx] at ha
    refine Ty.FrameFree.of_peel_fst ?_
    rw [hy]
    cases ha with
    | record hfs =>
      refine .record fun f hf => ?_
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hsome f.1 f.2 hf)
      have hl : List.lookup f.1 a = some s := by
        rw [← lookupBy_eq_lookup]
        exact hs
      exact ih f.1 s f.2 hf hs (hfs (f.1, s) (mem_of_lookup hl))
  | variant => intro hx; cases hx
  | refinedL _ _ ih => intro hx; cases hx with | refined hb => exact ih hb
  | refinedR _ _ ih => intro hx; exact .refined (ih hx)

/-- Below a frame-free type, the structural relation reads no context and no mode. -/
theorem _root_.CclFormal.StructurallyBelow.reframe_left {x y : Ty}
    (h : StructurallyBelow T Δ m x y) (hx : Ty.FrameFree true x) (Δ' : List Binder)
    (m' : Option Path) : StructurallyBelow T Δ' m' x y :=
  h.reframe (h.frameFree_right hx) Δ' m'

/-! ## The record case

A product's parts are judged in the context its edge's lower side roots: the bound where it sits
below, and the type it bounds where it sits above. Inside an enclosing product the context has no
root of its own (`keyContext_some`). At the top of an edge with the bound above, each operand's
parts are judged under that operand, and the merge's under the merge, so each operand's judgment
moves to the merge's context before the induction combines them:

- A negative merge is within each operand (`within_merge_left`), so each operand's context narrows
  to the merge's (`narrow_key`).
- A positive merge contains each operand, and no context narrows to a wider one. The merge asks the
  parts both operands carry to hold no function or variant (`JoinsFrameFree`), and such a part's
  edge holds in every context (`StructurallyBelow.reframe_left`). -/

theorem sbounds_record (pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {ca cb : Option (List Predicate)}
    {u ta tb tm : Ty} (Q : Ty → Prop)
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hwu : u.WellFormed)
    (hQ : ∀ k t, productAt u.peel.1 k = some t → Q t)
    (ih : ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty) (Δ' : List Binder)
      (m' : Option Path), ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      Q t → sbounds T Δ' m' above t tv → sbounds T Δ' m' above t tw → sbounds T Δ' m' above t tvw)
    (hoff : pol = false → above = true → m = none → T.Within Δ tm ta ∧ T.Within Δ tm tb)
    (hff : pol = true → above = true → m = none → ∀ k v w, ma.lookup k = some v →
      mb.lookup k = some w →
      (∀ tv, coalesce pol v = .ok (some tv) → Ty.FrameFree true tv) ∧
        ∀ tw, coalesce pol w = .ok (some tw) → Ty.FrameFree true tw)
    (ha : coalesce pol (.mk [] (some (ma, La)) none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some (mb, Lb)) none none cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] (some (ma, La)) none none ca wda)
      (.mk [] (some (mb, Lb)) none none cb wdb)) = .ok (some tm))
    (hba : sbounds T Δ m above u ta) (hbb : sbounds T Δ m above u tb) :
    sbounds T Δ m above u tm := by
  obtain ⟨Pa, hta, hnra, hnea, hkia, hfwa, hbwa, -, hwva⟩ := coalesce_record_view pol hnda ha
  obtain ⟨Pb, htb, hnrb, hneb, hkib, hfwb, hbwb, -, hwvb⟩ := coalesce_record_view pol hndb hb
  rw [merge_record_slot, show (if pol then intersectMap pol ma mb
      else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone))
      = mergeKeyed pol pol ma mb from by cases pol <;> rfl] at hm
  have hndM : nodupKeys ((mergeKeyed pol pol ma mb).map Prod.fst) = true := by
    cases pol
    · exact nodupKeys_unionMap hnda hndb
    · exact nodupKeys_intersectMap hnda
  obtain ⟨Pm, htm, hnrm, hnem, hkim, hfwm, hbwm, hnpm, hwvm⟩ := coalesce_record_view pol hndM hm
  have hpa : ta.peel.1 = Pa := by rw [hta]; exact peel_attach_withRows hnra _ _
  have hpb : tb.peel.1 = Pb := by rw [htb]; exact peel_attach_withRows hnrb _ _
  have hpm : tm.peel.1 = Pm := by rw [htm]; exact peel_attach_withRows hnrm _ _
  -- Both operands' products and `u`'s peel share a spelling, and the merged map's keys come from
  -- the operands, so it shares theirs.
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  obtain ⟨k0, hk0⟩ := exists_mem_keys hnea
  obtain ⟨ka, hkPa, hkU, hpresa, hpaya, hcla⟩ :=
    product_sbounds_edge above hba (by rw [hpa, hkia k0 hk0]; rfl)
  obtain ⟨k1, hk1⟩ := exists_mem_keys hneb
  obtain ⟨kb, hkPb, hkU', hpresb, hpayb, hclb⟩ :=
    product_sbounds_edge above hbb (by rw [hpb, hkib k1 hk1]; rfl)
  rw [hpa] at hkPa hpresa hpaya hcla
  rw [hpb] at hkPb hpresb hpayb hclb
  have hkab : kb = ka := by rw [hkU] at hkU'; exact (Option.some.injEq _ _ ▸ hkU').symm
  subst hkab
  -- Every key either operand carries is spelled the way `u`'s are.
  have hspell : ∀ k, (ma.lookup k).isSome = true ∨ (mb.lookup k).isSome = true →
      keyKind k = kb := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      have := hkia k (mem_keys_of_lookup hv)
      rw [hkPa] at this
      exact (Option.some.injEq _ _ ▸ this).symm
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk
      have := hkib k (mem_keys_of_lookup hw)
      rw [hkPb] at this
      exact (Option.some.injEq _ _ ▸ this).symm
  obtain ⟨km, hkm⟩ := exists_mem_keys hnem
  have hkPm : productKind Pm = some kb := by
    rw [hkim km hkm, hspell km (mergeKeyed_key
      (Option.isSome_iff_exists.mp (lookup_of_mem_keys hkm)).choose_spec)]
  refine product_sbounds_of above (by rw [hpm]; exact hkPm) hkU
    (by rw [hpm]; exact hnpm) (fun gs hgs => by
      rw [hgs] at hwup
      cases hwup with | record hnd _ => exact hnd) ?_ ?_ ?_
  · -- Which of the two must resolve the other's keys, by the bound's side.
    rw [hpm]
    cases above
    · simp only [Bool.false_eq_true, if_false] at hpresa hpresb ⊢
      intro key sm hsm
      obtain ⟨vw, hvw, -⟩ := hbwm key sm hsm
      rcases mergeKeyed_key hvw with hk | hk
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sa, hsa, -⟩ := hfwa key v hv
        exact hpresa key sa hsa
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sb, hsb, -⟩ := hfwb key w hw
        exact hpresb key sb hsb
    · simp only [if_true] at hpresa hpresb ⊢
      intro key t ht
      obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp (hpresa key t ht)
      obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp (hpresb key t ht)
      obtain ⟨v, hv, -⟩ := hbwa key sa hsa
      obtain ⟨w, hw, -⟩ := hbwb key sb hsb
      have hvw : (mergeKeyed pol pol ma mb).lookup key = some (merge pol v w) := by
        rw [mergeKeyed_lookup, hv, hw]
      obtain ⟨sm, hsm, -⟩ := hfwm key _ hvw
      simp [hsm]
  · -- The payload, the same on either side, in the merge's part context.
    rw [hpm]
    intro key sm t hsm ht
    obtain ⟨vw, hvw, hcvw⟩ := hbwm key sm hsm
    -- At a positive merge every merged key is one both operands carry.
    have hboth : pol = true → ∃ v w, ma.lookup key = some v ∧ mb.lookup key = some w := by
      intro hp
      subst hp
      have h := hvw
      rw [mergeKeyed_lookup] at h
      rcases hva : ma.lookup key with _ | v <;> rcases hvb : mb.lookup key with _ | w <;>
        rw [hva, hvb] at h <;> simp at h
      exact ⟨v, w, rfl, rfl⟩
    -- An operand's part judgment, moved to the merge's part context.
    have hmove : ∀ (P s : Ty), (P = ta ∨ P = tb) →
        (pol = true → above = true → m = none → Ty.FrameFree true s) →
        sbounds T (keyContext Δ (lowerOf above u P) m key) (partMode m key) above t s →
        sbounds T (keyContext Δ (lowerOf above u tm) m key) (partMode m key) above t s := by
      intro P s hP hfs h
      cases above
      · simpa [lowerOf] using h
      · simp only [sbounds, lowerOf, if_true] at h ⊢
        rcases m with _ | σ
        · cases pol
          · obtain ⟨hwa, hwb⟩ := hoff rfl rfl rfl
            rcases hP with rfl | rfl
            · exact narrow_key (fun _ => hwa) key h
            · exact narrow_key (fun _ => hwb) key h
          · exact h.reframe_left (hfs rfl rfl rfl) _ _
        · rw [keyContext_some Δ _ P σ key]
          exact h
    refine keyed_payload_rel pol pol (fun s =>
      sbounds T (keyContext Δ (lowerOf above u tm) m key) (partMode m key) above t s)
      ?_ hvw hcvw ?_ ?_
    · intro v w tv tw tvw hv hw hcv hcw hcvw' hbv hbw
      exact ih key v w tv tw tvw t _ _ hv hw hcv hcw hcvw' (hQ key t ht) hbv hbw
    · intro v hv
      obtain ⟨sa, hsa, hcv⟩ := hfwa key v hv
      refine ⟨sa, hcv, hmove _ sa (Or.inl rfl) (fun hp hab hmn => ?_) (hpaya key sa t hsa ht)⟩
      obtain ⟨v', w, hv', hw⟩ := hboth hp
      rw [hv] at hv'
      cases hv'
      exact (hff hp hab hmn key v w hv hw).1 sa hcv
    · intro w hw
      obtain ⟨sb, hsb, hcw⟩ := hfwb key w hw
      refine ⟨sb, hcw, hmove _ sb (Or.inr rfl) (fun hp hab hmn => ?_) (hpayb key sb t hsb ht)⟩
      obtain ⟨v, w', hv, hw'⟩ := hboth hp
      rw [hw] at hw'
      cases hw'
      exact (hff hp hab hmn key v w hv hw).2 sb hcw
  · -- The closure half. A closed tuple on the bound's side fixes the width, so it reads the
    -- merged width off the operands' (`TupleWidth.merge_eq_exactly`).
    rw [hpm]
    have hclosed : ∀ {P : Ty} {wd : Option TupleWidth} {n k : Nat},
        ((productClosed P = true ∧ wd = some (.exactly n)) ∨
          (productClosed P = false ∧ ∃ c', wd = some (.atLeast n c'))) →
        wd = some (.exactly k) → productClosed P = true ∧ k = n := by
      intro P wd n k h hk
      rcases h with ⟨h, hw⟩ | ⟨-, c', hw⟩ <;> rw [hk] at hw
      · exact ⟨h, by simpa using hw⟩
      · simp at hw
    have hexact : ∀ {P : Ty} {wd : Option TupleWidth} {n : Nat},
        ((productClosed P = true ∧ wd = some (.exactly n)) ∨
          (productClosed P = false ∧ ∃ c', wd = some (.atLeast n c'))) →
        productClosed P = true → wd = some (.exactly n) := by
      intro P wd n h hc
      rcases h with ⟨-, hw⟩ | ⟨h, -⟩
      · exact hw
      · rw [hc] at h; cases h
    have hsome : ∀ {P : Ty} {wd : Option TupleWidth} {n : Nat},
        ((productClosed P = true ∧ wd = some (.exactly n)) ∨
          (productClosed P = false ∧ ∃ c', wd = some (.atLeast n c'))) → ∃ w, wd = some w := by
      intro P wd n h
      rcases h with ⟨-, hw⟩ | ⟨-, c', hw⟩ <;> exact ⟨_, hw⟩
    cases above
    · -- Below: a closed merge came from a closed operand, whose closure `u` shares.
      simp only [Bool.false_eq_true, if_false] at hcla hclb ⊢
      intro hPm
      have hposm := productKind_of_closed hPm
      have hposa : productKind Pa = some .positional := hkPa.trans (hkPm.symm.trans hposm)
      have hposb : productKind Pb = some .positional := hkPb.trans (hkPm.symm.trans hposm)
      have hmw := hexact (hwvm hposm).1 hPm
      obtain ⟨wa, hwa⟩ := hsome (hwva hposa).1
      obtain ⟨wb, hwb⟩ := hsome (hwvb hposb).1
      rw [hwa, hwb] at hmw
      simp only [mergeWidth, Option.some.injEq] at hmw
      have hex := TupleWidth.merge_eq_exactly hmw
      -- A key the merged map holds is a field of the merge.
      have hfield : ∀ key vw, (mergeKeyed pol pol ma mb).lookup key = some vw →
          (productAt Pm key).isSome = true := by
        intro key vw hvw
        obtain ⟨sm, hsm, -⟩ := hfwm key vw hvw
        simp [hsm]
      -- The operand on `a`'s side of a closed width puts `u`'s keys in its map.
      have hkeyA : productClosed Pa = true → ∀ key t, productAt u.peel.1 key = some t →
          ∃ v, ma.lookup key = some v := by
        intro hPa key t ht
        obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp ((hcla hPa).2 key t ht)
        obtain ⟨v, hv, -⟩ := hbwa key sa hsa
        exact ⟨v, hv⟩
      have hkeyB : productClosed Pb = true → ∀ key t, productAt u.peel.1 key = some t →
          ∃ w, mb.lookup key = some w := by
        intro hPb key t ht
        obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp ((hclb hPb).2 key t ht)
        obtain ⟨w, hw, -⟩ := hbwb key sb hsb
        exact ⟨w, hw⟩
      have hPa_of : wa = .exactly (mergeKeyed pol pol ma mb).length → productClosed Pa = true :=
        fun h => (hclosed (hwva hposa).1 (hwa.trans (congrArg some h))).1
      have hPb_of : wb = .exactly (mergeKeyed pol pol ma mb).length → productClosed Pb = true :=
        fun h => (hclosed (hwvb hposb).1 (hwb.trans (congrArg some h))).1
      cases pol
      · -- A negative merge unites the keys, so one closed operand is enough.
        simp only [Bool.false_eq_true, if_false] at hex
        rcases hex with h | h
        · have hPa := hPa_of h
          refine ⟨(hcla hPa).1, fun key t ht => ?_⟩
          obtain ⟨v, hv⟩ := hkeyA hPa key t ht
          rcases hw : mb.lookup key with _ | w
          · exact hfield key v (by rw [mergeKeyed_lookup, hv, hw]; rfl)
          · exact hfield key _ (by rw [mergeKeyed_lookup, hv, hw])
        · have hPb := hPb_of h
          refine ⟨(hclb hPb).1, fun key t ht => ?_⟩
          obtain ⟨w, hw⟩ := hkeyB hPb key t ht
          rcases hv : ma.lookup key with _ | v
          · exact hfield key w (by rw [mergeKeyed_lookup, hv, hw]; rfl)
          · exact hfield key _ (by rw [mergeKeyed_lookup, hv, hw])
      · -- A positive merge intersects the keys, and both operands are closed.
        simp only [if_true] at hex
        have hPa := hPa_of hex.1
        have hPb := hPb_of hex.2
        refine ⟨(hcla hPa).1, fun key t ht => ?_⟩
        obtain ⟨v, hv⟩ := hkeyA hPa key t ht
        obtain ⟨w, hw⟩ := hkeyB hPb key t ht
        exact hfield key _ (by rw [mergeKeyed_lookup, hv, hw])
    · -- Above: both operands are closed, at the width `u` fixes, so the merge is too.
      simp only [if_true] at hcla hclb hpresa hpresb ⊢
      intro hU
      obtain ⟨hPa, hkeysa⟩ := hcla hU
      obtain ⟨hPb, hkeysb⟩ := hclb hU
      have hposa := productKind_of_closed hPa
      have hposb := productKind_of_closed hPb
      have hwa := hexact (hwva hposa).1 hPa
      have hwb := hexact (hwvb hposb).1 hPb
      have hcnta := (hwva hposa).2
      have hcntb := (hwvb hposb).2
      have hab : ∀ i, i < ma.length → i < mb.length := by
        intro i hi
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((hcnta i).mpr hi)
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hkeysa _ s hs)
        exact (hcntb i).mp (hpresb _ t ht)
      have hba' : ∀ i, i < mb.length → i < ma.length := by
        intro i hi
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((hcntb i).mpr hi)
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hkeysb _ s hs)
        exact (hcnta i).mp (hpresa _ t ht)
      have hlen : ma.length = mb.length := by
        rcases Nat.lt_or_ge ma.length mb.length with h | h
        · exact absurd (hba' _ h) (Nat.lt_irrefl _)
        rcases Nat.lt_or_ge mb.length ma.length with h' | h'
        · exact absurd (hab _ h') (Nat.lt_irrefl _)
        omega
      have hposm : productKind Pm = some .positional := hkPm.trans (hkPa.symm.trans hposa)
      have hmw : mergeWidth pol wda wdb = some (.exactly ma.length) := by
        rw [hwa, hwb, ← hlen]
        simp [mergeWidth, TupleWidth.merge]
      refine ⟨(hclosed (hwvm hposm).1 hmw).1, fun key s hs => ?_⟩
      obtain ⟨vw, hvw, -⟩ := hbwm key s hs
      rcases mergeKeyed_key hvw with hk | hk
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sa, hsa, -⟩ := hfwa key v hv
        exact hkeysa key sa hsa
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sb, hsb, -⟩ := hfwb key w hw
        exact hkeysb key sb hsb

/-! ## The variant case

The dual of the record case, and the same proof read with three things swapped: the polarity picks
the other map operation, which of the two must resolve the other's keys is the mirror image, because
a variant's tags run with the edge rather than against it, and a payload is a frame, related by a
whole `bounds`. -/

theorem sbounds_variant (pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)}
    {u ta tb tm : Ty} (Q : Ty → Prop)
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hwu : u.WellFormed)
    (hQ : ∀ k t, variantAt u.peel.1 k = some t → Q t)
    (ih : ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty),
      ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      Q t → bounds T Δ above t tv → bounds T Δ above t tw → bounds T Δ above t tvw)
    (ha : coalesce pol (.mk [] none (some ma) none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none (some mb) none cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none (some ma) none ca wda)
      (.mk [] none (some mb) none cb wdb)) = .ok (some tm))
    (hba : sbounds T Δ m above u ta) (hbb : sbounds T Δ m above u tb) :
    sbounds T Δ m above u tm := by
  obtain ⟨Pa, rfl, hnra, hva, hfwa, hbwa, hnpa⟩ := coalesce_variant_view pol hnda ha
  obtain ⟨Pb, rfl, hnrb, hvb, hfwb, hbwb, hnpb⟩ := coalesce_variant_view pol hndb hb
  rw [merge_variant_slot, show (if pol then
        unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)
      else intersectMap pol ma mb) = mergeKeyed (!pol) pol ma mb from by cases pol <;> rfl] at hm
  have hndM : nodupKeys ((mergeKeyed (!pol) pol ma mb).map Prod.fst) = true := by
    cases pol
    · exact nodupKeys_intersectMap hnda
    · exact nodupKeys_unionMap hnda hndb
  obtain ⟨Pm, rfl, hnrm, hvm, hfwm, hbwm, hnpm⟩ := coalesce_variant_view pol hndM hm
  rw [sbounds_peel_attach hnra (isProduct_of_isVariant hva)] at hba
  rw [sbounds_peel_attach hnrb (isProduct_of_isVariant hvb)] at hbb
  rw [sbounds_peel_attach hnrm (isProduct_of_isVariant hvm)]
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  have hnu := Ty.peel_fst_not_refined u
  obtain ⟨hvU, hpresa, hpaya⟩ := variant_sbounds_edge above hba hva hnra hnu
  obtain ⟨-, hpresb, hpayb⟩ := variant_sbounds_edge above hbb hvb hnrb hnu
  refine variant_sbounds_of above hvm hvU hnpm (fun tags htags => by
    rw [htags] at hwup
    cases hwup with | variant hnd _ => exact hnd) ?_ ?_
  · cases above
    · simp only [Bool.false_eq_true, if_false] at hpresa hpresb ⊢
      intro key t ht
      obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp (hpresa key t ht)
      obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp (hpresb key t ht)
      obtain ⟨v, hv, -⟩ := hbwa key sa hsa
      obtain ⟨w, hw, -⟩ := hbwb key sb hsb
      have hvw : (mergeKeyed (!pol) pol ma mb).lookup key = some (merge pol v w) := by
        rw [mergeKeyed_lookup, hv, hw]
      obtain ⟨sm, hsm, -⟩ := hfwm key _ hvw
      simp [hsm]
    · simp only [if_true] at hpresa hpresb ⊢
      intro key sm hsm
      obtain ⟨vw, hvw, -⟩ := hbwm key sm hsm
      rcases mergeKeyed_key hvw with hk | hk
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sa, hsa, -⟩ := hfwa key v hv
        exact hpresa key sa hsa
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨sb, hsb, -⟩ := hfwb key w hw
        exact hpresb key sb hsb
  · intro key sm t hsm ht
    obtain ⟨vw, hvw, hcvw⟩ := hbwm key sm hsm
    refine keyed_payload_rel (!pol) pol (fun s => bounds T Δ above t s) ?_ hvw hcvw ?_ ?_
    · intro v w tv tw tvw hv hw hcv hcw hcvw' hbv hbw
      exact ih key v w tv tw tvw t hv hw hcv hcw hcvw' (hQ key t ht) hbv hbw
    · intro v hv
      obtain ⟨sa, hsa, hcv⟩ := hfwa key v hv
      exact ⟨sa, hcv, hpaya key sa t hsa ht⟩
    · intro w hw
      obtain ⟨sb, hsb, hcw⟩ := hfwb key w hw
      exact ⟨sb, hcw, hpayb key sb t hsb ht⟩

/-! ## The atoms case

Both operands materialize to atoms, and the merge settles to an atom of one of them, because the
merge unions the atom lists and materializing demands one after dedup. The structural part reads
only the atom, so it is an identity. -/

/-- The union of two atom lists settles to an atom of one operand, and that operand settles to the
same atom: each is related to the other in the polarity's direction, and atoms are antisymmetric. -/
theorem merged_atom (pol : Bool) {as bs : List Atom} {sa sb sm : Ty}
    (hea : atomShapes pol as = [sa]) (heb : atomShapes pol bs = [sb])
    (hem : atomShapes pol (as ++ bs) = [sm]) : sa = sm ∨ sb = sm := by
  have hpick : ∀ (xs : List Atom) (s : Ty), atomShapes pol xs = [s] →
      (∀ x ∈ xs, x ∈ as ++ bs) → (∃ γ ∈ xs, atomTy γ = sm) → s = sm := by
    intro xs s hs hsub ⟨γ, hγ, hγm⟩
    obtain ⟨⟨α, hα, rfl⟩, hrel⟩ := atomShapes_singleton hs
    obtain ⟨-, hrelm⟩ := atomShapes_singleton hem
    have h1 := hrel γ hγ
    have h2 := hrelm α (hsub α hα)
    subst hγm
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact atomTy_antisymm α γ h1 h2
    · simp only [↓reduceIte] at h1 h2
      exact atomTy_antisymm α γ h2 h1
  obtain ⟨⟨γ, hγ, hγm⟩, -⟩ := atomShapes_singleton hem
  rcases List.mem_append.mp hγ with hγa | hγb
  · exact .inl (hpick as sa hea (fun x hx => List.mem_append_left _ hx) ⟨γ, hγa, hγm⟩)
  · exact .inr (hpick bs sb heb (fun x hx => List.mem_append_right _ hx) ⟨γ, hγb, hγm⟩)

theorem sbounds_atoms (pol above : Bool) {as bs : List Atom} {ca cb : Option (List Predicate)}
    {u ta tb tm : Ty} (hane : as ≠ []) (hbne : bs ≠ [])
    (ha : coalesce pol (.mk as none none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk bs none none none cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk as none none none ca wda)
      (.mk bs none none none cb wdb)) = .ok (some tm))
    (hba : sbounds T Δ m above u ta) (hbb : sbounds T Δ m above u tb) :
    sbounds T Δ m above u tm := by
  obtain ⟨sa, hea, rfl, hnra, -⟩ := coalesce_atoms_ok pol ha
  obtain ⟨sb, heb, rfl, hnrb, -⟩ := coalesce_atoms_ok pol hb
  rw [merge_atoms_slot (has := hane) (hbs := hbne)] at hm
  obtain ⟨sm, hem, rfl, hnrm, -⟩ := coalesce_atoms_ok pol hm
  rw [sbounds_peel_attach hnra (isProduct_of_atomShapes hea)] at hba
  rw [sbounds_peel_attach hnrb (isProduct_of_atomShapes heb)] at hbb
  rw [sbounds_peel_attach hnrm (isProduct_of_atomShapes hem)]
  rcases merged_atom pol hea heb hem with rfl | rfl
  · exact hba
  · exact hbb

/-! ## The merge of two materializing operands is well-formed

The semantic part of a bound off the diagonal reads the merge's own bound (`coalesce_within`),
which asks the merge to be `wellFormed`. It is wherever it materializes: the merge introduces no
duplicate key, keeps a row on each side, and a conflicted function kind does not materialize. -/

/-- A position with content carries a refinement slot; `wellFormed` says so, and every
case reads the slot as a set. -/
theorem wellFormed_refs {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    (hw : wellFormed (.mk as r v f c wd) = true)
    (hcontent : as ≠ [] ∨ r ≠ none ∨ v ≠ none ∨ f ≠ none) : ∃ ps, c = some ps := by
  rcases c with _ | ps
  · exfalso
    rw [wellFormed.eq_def] at hw
    simp only [Bool.and_eq_true] at hw
    rcases hcontent with h | h | h | h <;> simp_all
  · exact ⟨ps, rfl⟩

/-- A well-formed function slot's operands are well-formed. -/
theorem wellFormedOps_of {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))} {k : KindMerge}
    {t : MergeTree (CompactTy × CompactTy)} {c : Option (List Predicate)}
    (h : wellFormed (.mk as r v (some (k, t)) c wd) = true) : wellFormedOps t = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2.2

theorem wellFormed_atoms_of {as : List Atom} {ps : List Predicate} :
    wellFormed (.mk as none none none (some ps) wd) = true := by
  rw [wellFormed.eq_def]
  simp

theorem wellFormed_record_of {m : List (FieldKey × CompactTy)} {L : List (List Predicate)}
    {ps : List Predicate} (hwk : wellFormedKeys m (m.map Prod.fst) = true)
    (hnd : nodupKeys (m.map Prod.fst) = true) (hL : L ≠ [])
    (hreads : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly (mapHasPath m) = true) :
    wellFormed (.mk [] (some (m, L)) none none (some ps) wd) = true := by
  have hall : L.all (·.all (·.readsOnly (mapHasPath m))) = true := by
    simp only [List.all_eq_true]
    exact hreads
  rw [wellFormed.eq_def]
  simp [hwk, hnd, hL, hall]

theorem wellFormed_variant_of {m : List (FieldKey × CompactTy)} {ps : List Predicate}
    (hwk : wellFormedKeys m (m.map Prod.fst) = true) (hnd : nodupKeys (m.map Prod.fst) = true) :
    wellFormed (.mk [] none (some m) none (some ps) wd) = true := by
  rw [wellFormed.eq_def]
  simp [hwk, hnd]

theorem wellFormed_fn_of {k : KindMerge} {t : MergeTree (CompactTy × CompactTy)}
    {ps : List Predicate} (hk : k ≠ .conflict) (ht : wellFormedOps t = true) :
    wellFormed (.mk [] none none (some (k, t)) (some ps) wd) = true := by
  rw [wellFormed.eq_def]
  simp [hk, ht]

theorem conjProd_ne_nil {xs ys : List (List Predicate)} (hx : xs ≠ []) (hy : ys ≠ []) :
    conjProd xs ys ≠ [] := by
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hx
  obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil hy
  simp [conjProd]

theorem restrictRows_ne_nil {keep : Path → Bool} {F : List Predicate}
    {L : List (List Predicate)} (h : L ≠ []) : restrictRows keep F L ≠ [] := by
  simpa [restrictRows] using h

theorem mergeRows_ne_nil (pol : Bool) {keep1 keep2 : Path → Bool} {La Lb : List (List Predicate)}
    (ha : La ≠ []) (hb : Lb ≠ []) : mergeRows pol keep1 keep2 La Lb ≠ [] := by
  cases pol
  · simpa [mergeRows] using conjProd_ne_nil (restrictRows_ne_nil ha) (restrictRows_ne_nil hb)
  · intro h
    simp only [mergeRows, if_true] at h
    exact restrictRows_ne_nil ha (List.append_eq_nil_iff.mp h).1

/-- Two positions naming shapes merge their present slots to a present slot. -/
theorem mergeSlot_shaped (pol : Bool) (wa wb : Option ChainRank) (p q : List Predicate) :
    ∃ M, mergeSlot pol true wa (some p) true wb (some q) = some M := by
  have hw : ∀ (w w' : Option ChainRank) (p : List Predicate), ∃ p', widenSlot pol w w' (some p)
      = some p' := by
    intro w w' p
    simp only [widenSlot]
    split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ := hw wa wb p
  obtain ⟨q', hq'⟩ := hw wb wa q
  exact ⟨mergeSets pol p' q', by
    simp only [mergeSlot, contributed_shaped, hp', hq', mergeRefinements]⟩

/-- The merged keyed map is `wellFormed` where every merged payload materializes: a payload both
operands carry merges to a `wellFormed` one, by the induction, and one only one operand carries is
its own. -/
theorem wellFormedKeys_mergeKeyed (intersectKeys pol : Bool) {ma mb : List (FieldKey × CompactTy)}
    (hwa : wellFormedKeys ma (ma.map Prod.fst) = true)
    (hwb : wellFormedKeys mb (mb.map Prod.fst) = true)
    (ih : ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
      (mergeKeyed intersectKeys pol ma mb).lookup k = some (merge pol v w) →
      wellFormed (merge pol v w) = true) :
    wellFormedKeys (mergeKeyed intersectKeys pol ma mb)
      ((mergeKeyed intersectKeys pol ma mb).map Prod.fst) = true := by
  refine wfKeys_iff.mpr fun k _ vw hvw => ?_
  have hM := hvw
  rw [mergeKeyed_lookup] at hM
  rcases hva : ma.lookup k with _ | v <;> rcases hvb : mb.lookup k with _ | w <;>
    rw [hva, hvb] at hM
  · cases hM
  · cases intersectKeys
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hM
      subst hM
      exact wfKeys_iff.mp hwb k (mem_keys_of_lookup hvb) _ hvb
    · cases hM
  · cases intersectKeys
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hM
      subst hM
      exact wfKeys_iff.mp hwa k (mem_keys_of_lookup hva) _ hva
    · cases hM
  · simp only [Option.some.injEq] at hM
    subst hM
    exact ih k v w hva hvb hvw

theorem wellFormed_merge : ∀ (n : Nat) (pol : Bool) (a b : CompactTy),
    depth a + depth b < n → wellFormed a = true → wellFormed b = true →
    ∀ (ta tb tm : Ty), coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
      coalesce pol (merge pol a b) = .ok (some tm) → wellFormed (merge pol a b) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol a b hfuel hwa hwb ta tb tm ha hb hm
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    rcases coalesce_shape pol ha with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    -- atoms / atoms
    · obtain ⟨p, rfl⟩ := wellFormed_refs hwa (Or.inl hane)
      obtain ⟨q, rfl⟩ := wellFormed_refs hwb (Or.inl hbne)
      rw [merge_atoms_slot (has := hane) (hbs := hbne)]
      obtain ⟨M, hM⟩ := mergeSlot_shaped pol (widestRank as) (widestRank bs) p q
      rw [hM]
      exact wellFormed_atoms_of
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- record / record
    · obtain ⟨hwka, hnda, hLa, -⟩ := wellFormed_record_parts hwa
      obtain ⟨hwkb, hndb, hLb, -⟩ := wellFormed_record_parts hwb
      obtain ⟨p, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inl (by simp)))
      obtain ⟨q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inl (by simp)))
      have hsa := mapDepth_lt_record (a := []) (m := ma) (L := La) (v := none) (f := none)
        (c := some p) (wd := wda)
      have hsb := mapDepth_lt_record (a := []) (m := mb) (L := Lb) (v := none) (f := none)
        (c := some q) (wd := wdb)
      obtain ⟨Pa, -, -, -, -, hfwa, -, -, -⟩ := coalesce_record_view pol hnda ha
      obtain ⟨Pb, -, -, -, -, hfwb, -, -, -⟩ := coalesce_record_view pol hndb hb
      rw [merge_record_slot, show (if pol then intersectMap pol ma mb
          else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone))
          = mergeKeyed pol pol ma mb from by cases pol <;> rfl] at hm ⊢
      have hndM : nodupKeys ((mergeKeyed pol pol ma mb).map Prod.fst) = true := by
        cases pol
        · exact nodupKeys_unionMap hnda hndb
        · exact nodupKeys_intersectMap hnda
      obtain ⟨Pm, -, -, -, -, hfwm, -, -, -⟩ := coalesce_record_view pol hndM hm
      refine wellFormed_record_of (wellFormedKeys_mergeKeyed pol pol hwka hwkb
        fun k v w hv hw hvw => ?_) hndM (mergeRows_ne_nil pol hLa hLb)
        (readsOnly_of_mem_mergeRows pol (fun _ h => (Bool.and_eq_true _ _ ▸ h).2)
          (fun _ h => (Bool.and_eq_true _ _ ▸ h).2))
      obtain ⟨sa, -, hcv⟩ := hfwa k v hv
      obtain ⟨sb, -, hcw⟩ := hfwb k w hw
      obtain ⟨sm, -, hcvw⟩ := hfwm k _ hvw
      have := depth_le_mapDepth_of_lookup hv
      have := depth_le_mapDepth_of_lookup hw
      exact ih pol v w (by omega) (wfKeys_iff.mp hwka k (mem_keys_of_lookup hv) v hv)
        (wfKeys_iff.mp hwkb k (mem_keys_of_lookup hw) w hw) sa sb sm hcv hcw hcvw
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / variant
    · obtain ⟨hwka, hnda⟩ := wellFormed_variant_parts hwa
      obtain ⟨hwkb, hndb⟩ := wellFormed_variant_parts hwb
      obtain ⟨p, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inl (by simp))))
      obtain ⟨q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inl (by simp))))
      have hsa := mapDepth_lt_variant (a := []) (m := ma) (r := none) (f := none)
        (c := some p) (wd := wda)
      have hsb := mapDepth_lt_variant (a := []) (m := mb) (r := none) (f := none)
        (c := some q) (wd := wdb)
      obtain ⟨Pa, -, -, -, hfwa, -, -⟩ := coalesce_variant_view pol hnda ha
      obtain ⟨Pb, -, -, -, hfwb, -, -⟩ := coalesce_variant_view pol hndb hb
      rw [merge_variant_slot, show (if pol then
            unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)
          else intersectMap pol ma mb) = mergeKeyed (!pol) pol ma mb from by
            cases pol <;> rfl] at hm ⊢
      have hndM : nodupKeys ((mergeKeyed (!pol) pol ma mb).map Prod.fst) = true := by
        cases pol
        · exact nodupKeys_intersectMap hnda
        · exact nodupKeys_unionMap hnda hndb
      obtain ⟨Pm, -, -, -, hfwm, -, -⟩ := coalesce_variant_view pol hndM hm
      refine wellFormed_variant_of (wellFormedKeys_mergeKeyed (!pol) pol hwka hwkb
        fun k v w hv hw hvw => ?_) hndM
      obtain ⟨sa, -, hcv⟩ := hfwa k v hv
      obtain ⟨sb, -, hcw⟩ := hfwb k w hw
      obtain ⟨sm, -, hcvw⟩ := hfwm k _ hvw
      have := depth_le_mapDepth_of_lookup hv
      have := depth_le_mapDepth_of_lookup hw
      exact ih pol v w (by omega) (wfKeys_iff.mp hwka k (mem_keys_of_lookup hv) v hv)
        (wfKeys_iff.mp hwkb k (mem_keys_of_lookup hw) w hw) sa sb sm hcv hcw hcvw
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / function: the merge keeps both operand trees, and its kind is not `conflict`
    -- since it materializes.
    · obtain ⟨k₁, t₁⟩ := ga
      obtain ⟨k₂, t₂⟩ := gb
      obtain ⟨p, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inr (by simp))))
      obtain ⟨q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inr (by simp))))
      rw [merge_fn_slot, mergeFun] at hm ⊢
      obtain ⟨hkm, -⟩ := coalesce_fun_ok pol hm
      refine wellFormed_fn_of hkm ?_
      rw [wellFormedOps, wellFormedOps_of hwa, wellFormedOps_of hwb]
      rfl

/-! ## The semantic part

`sbounds` is the part of a bound no theory reads. The rest reads the values of each type at the
root, in the bound's context (`Theory.Within`), and there the merge's leastness is a property of the
theory and of what the merge keeps, not of the shapes.

At a positive merge, a value of the join must be one of a bound `u` above both operands. A product
join keeps each side's rows, so where the rows are faithful and the join keeps every field, a value
of the join is a value of one operand. Where the join drops a field, a value of the join is one of
an operand only after the dropped field is given a value that operand allows, which a theory need
not offer (`docs/chl-spec.md`, "Dropping a field drops what reads it"). So the semantic part is
stated against `JoinCovers`: in every context, every value of the join reads, at the join's own
paths and at its binders, as some value of an operand. `u` has fewer paths than the join, and reads
only its own (`ReadsOwnPaths`), so it reads both values alike.

At a negative merge, a value of both operands must be one of the meet: `MeetExact`. Off the
diagonal, the merge bounds an operand in the merge's own order (`coalesce_within`), and the bound
composes with it.

Both conditions quantify over contexts. A context reads the operands' binder references at its
binders' locations (`Ty.refinementsIn`), and an abstract theory builds no point with chosen values
there, so a condition at the root does not give one in a context. A condition at the root that keeps
the point itself does (`meetExact_of_holds`, `joinCovers_of_holds`): a value in a context is a value
at the root of the point reread through the context (`inTypeIn_iff_holds`). -/

/-- A point is a value of `t`: in its leaves, and satisfying its lifted refinements. -/
def Holds (T : Theory) (p : T.Point) (t : Ty) : Prop :=
  T.inBase p t ∧ Predicate.allHold (T.atom p) (t.liftedRefinements []) = true

/-- Two points read alike at the paths `keep` holds and at their binders: the same truth for every
atom reading only those paths, at each of them the same primitive bases and the same integer, and
the same binder point. -/
structure AgreeOn (T : Theory) (keep : Path → Bool) (p p' : T.Point) : Prop where
  atoms : ∀ a : Predicate, a.readsOnly keep = true → T.atom p a = T.atom p' a
  paths : ∀ π, keep π = true → (∀ b, T.prim p π b ↔ T.prim p' π b) ∧ T.num p π = T.num p' π
  binder : T.binder p = T.binder p'

/-- In every context, every value of the join `tm` reads, at `tm`'s paths and its binders, as
some value of `ta` or of `tb`. -/
def JoinCovers (T : Theory) (tm ta tb : Ty) : Prop :=
  ∀ (Δ : List Binder) p, T.inBinders p Δ → T.inTypeIn p Δ tm →
    ∃ p', AgreeOn T tm.hasPath p p' ∧ (T.inTypeIn p' Δ ta ∨ T.inTypeIn p' Δ tb)

/-- In every context, every value of both `ta` and `tb` is one of the meet `tm`. -/
def MeetExact (T : Theory) (tm ta tb : Ty) : Prop :=
  ∀ (Δ : List Binder) p, T.inBinders p Δ → T.inTypeIn p Δ ta → T.inTypeIn p Δ tb →
    T.inTypeIn p Δ tm

theorem AgreeOn.refl (keep : Path → Bool) (p : T.Point) : AgreeOn T keep p p :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ => Iff.rfl, rfl⟩, rfl⟩

/-- A value of `t` in the context `Δ` is a value of `t` at the root of the point reading each binder
reference where `Δ` holds it. -/
theorem inTypeIn_iff_holds {p : T.Point} {t : Ty} :
    T.inTypeIn p Δ t ↔ Holds T (T.reread p (ctxLoc Δ)) t := by
  rw [← (Theory.ReadsIn.nil (T := T) Δ).inTypeIn p t]
  simp only [Theory.inTypeIn, Ty.refinementsIn_nil, Holds]

/-- A meet holding, at the root, every common value of its operands holds every one in a context. -/
theorem meetExact_of_holds {tm ta tb : Ty}
    (h : ∀ p, Holds T p ta → Holds T p tb → Holds T p tm) : MeetExact T tm ta tb :=
  fun _ _ _ ha hb =>
    inTypeIn_iff_holds.mpr (h _ (inTypeIn_iff_holds.mp ha) (inTypeIn_iff_holds.mp hb))

/-- A join whose every value at the root is a value of an operand covers its operands in every
context. -/
theorem joinCovers_of_holds {tm ta tb : Ty}
    (h : ∀ p, Holds T p tm → Holds T p ta ∨ Holds T p tb) : JoinCovers T tm ta tb :=
  fun _ p _ hm => ⟨p, AgreeOn.refl _ p,
    (h _ (inTypeIn_iff_holds.mp hm)).imp inTypeIn_iff_holds.mpr inTypeIn_iff_holds.mpr⟩

/-- The merge `tm` of `ta` and `tb` at `pol` holds the values the polarity asks for: covered by
the operands' at a positive merge, all of their common ones at a negative merge. -/
def NodeExact (T : Theory) (pol : Bool) (ta tb tm : Ty) : Prop :=
  if pol then JoinCovers T tm ta tb else MeetExact T tm ta tb

/-- Every refinement of `t`, read at the root, reads only paths of `t`. -/
def ReadsOwnPaths (t : Ty) : Prop :=
  ∀ q ∈ t.liftedRefinements [], q.readsOnly t.hasPath = true

/-- A predicate reading only kept paths holds alike under two assignments that agree on every
atom reading only kept paths. -/
theorem Predicate.holds_congr_readsOnly {keep : Path → Bool} {v w : Predicate → Bool}
    (hvw : ∀ a : Predicate, a.readsOnly keep = true → v a = w a) :
    (q : Predicate) → q.readsOnly keep = true → q.holds v = q.holds w
  | .binop op a b, h => by
    have hab : a.readsOnly keep = true ∧ b.readsOnly keep = true := by
      simpa [Predicate.readsOnly, Predicate.readPaths, List.all_append] using h
    have ha := Predicate.holds_congr_readsOnly hvw a hab.1
    have hb := Predicate.holds_congr_readsOnly hvw b hab.2
    unfold Predicate.holds
    split
    · rw [ha, hb]
    · split
      · rw [ha, hb]
      · exact hvw _ h
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .unop _ _, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h
  | .cast _ _, h => by
    simp only [Predicate.holds]
    exact hvw _ h

/-- A leaf of a well-formed type sits at one of its paths. -/
theorem Ty.hasPath_of_mem_leaves {t : Ty} (hw : t.WellFormed) :
    ∀ {π : Path} {e : Path × Ty}, e ∈ t.leaves π → ∃ σ, e.1 = π ++ σ ∧ t.hasPath σ = true := by
  induction hw with
  | base | uintRange | dataSource | txn | fn | variant =>
    intro π e he
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    exact ⟨[], by simp, Ty.hasPath_nil _⟩
  | tuple _ ih =>
    rename_i ts
    intro π e he
    obtain ⟨j, t, hj, het⟩ := Ty.mem_leavesSeq.mp he
    obtain ⟨σ, hσ, hp⟩ := ih t (List.mem_of_getElem? hj) het
    refine ⟨.idx j :: σ, by simpa using hσ, ?_⟩
    rw [Ty.hasPath_tuple, hj]
    exact hp
  | openTuple _ ih =>
    rename_i ts
    intro π e he
    obtain ⟨j, t, hj, het⟩ := Ty.mem_leavesSeq.mp he
    obtain ⟨σ, hσ, hp⟩ := ih t (List.mem_of_getElem? hj) het
    refine ⟨.idx j :: σ, by simpa using hσ, ?_⟩
    rw [Ty.hasPath_openTuple, hj]
    exact hp
  | record hnd _ ih =>
    rename_i fs
    intro π e he
    obtain ⟨n, t, hmem, het⟩ := Ty.mem_leavesFields.mp he
    obtain ⟨σ, hσ, hp⟩ := ih (n, t) hmem het
    refine ⟨.name n :: σ, by simpa using hσ, ?_⟩
    rw [Ty.hasPath_record, lookupBy_of_mem_nodup hnd hmem]
    exact hp
  | refined _ _ _ ih =>
    intro π e he
    obtain ⟨σ, hσ, hp⟩ := ih he
    exact ⟨σ, hσ, by rw [Ty.hasPath_refined]; exact hp⟩

/-- Membership in a leaf reads only the primitive bases and the integer at its path. -/
theorem inLeaf_congr {keep : Path → Bool} {p p' : T.Point} (hag : AgreeOn T keep p p')
    {π : Path} (hk : keep π = true) (l : Ty) : T.inLeaf p π l ↔ T.inLeaf p' π l := by
  obtain ⟨hprim, hnum⟩ := hag.paths π hk
  cases l <;> simp [Theory.inLeaf, Theory.below, hprim, hnum]

/-- Whether the binders' values lie in their entries reads only the point's binder. -/
theorem inBinders_of_binder_eq {p p' : T.Point} (h : T.binder p = T.binder p') :
    ∀ {Δ : List Binder}, T.inBinders p Δ → T.inBinders p' Δ
  | [], _ => trivial
  | .dom _ :: _, hp => by
    simp only [Theory.inBinders] at hp ⊢
    rw [← h]
    exact hp
  | .root _ :: _, hp => by
    simp only [Theory.inBinders] at hp ⊢
    rw [← h]
    exact hp
  | .alias _ :: Δ, hp => inBinders_of_binder_eq h (Δ := Δ) hp

/-- A projection chain from a binder reads no path of the root. -/
theorem Predicate.paths_foldl_proj_none : (σ : Path) → (e : Predicate) → e.asPath = none →
    e.readPaths = [] → (σ.foldl .proj e).asPath = none ∧ (σ.foldl .proj e).readPaths = []
  | [], _, h1, h2 => ⟨h1, h2⟩
  | k :: σ, e, h1, h2 =>
    Predicate.paths_foldl_proj_none σ (.proj e k) (by simp [Predicate.asPath, h1])
      (by simp [Predicate.readPaths, h1, h2])

/-- Relocating binder references to binders' locations changes no path of the root a predicate
reads. -/
theorem Predicate.paths_relocate {ρ : Nat → Loc} (hρ : Loc.AtBinders ρ) :
    (q : Predicate) → (q.relocate ρ).asPath = q.asPath ∧ (q.relocate ρ).readPaths = q.readPaths
  | .piBound j => by
    have hr : (ρ j).1 ≠ 0 := hρ j
    show (Predicate.atLoc (ρ j)).asPath = none ∧ (Predicate.atLoc (ρ j)).readPaths = []
    generalize ρ j = l at hr ⊢
    obtain ⟨r, σ⟩ := l
    cases r with
    | zero => exact absurd rfl hr
    | succ k => exact Predicate.paths_foldl_proj_none σ (Predicate.root (k + 1)) rfl rfl
  | .proj a k => by
    obtain ⟨h1, h2⟩ := Predicate.paths_relocate hρ a
    constructor <;> simp only [Predicate.relocate, Predicate.asPath, Predicate.readPaths, h1, h2]
  | .unop _ a => ⟨rfl, by
    simp only [Predicate.relocate, Predicate.readPaths, (Predicate.paths_relocate hρ a).2]⟩
  | .binop _ a b => ⟨rfl, by
    simp only [Predicate.relocate, Predicate.readPaths, (Predicate.paths_relocate hρ a).2,
      (Predicate.paths_relocate hρ b).2]⟩
  | .app f a => ⟨rfl, by
    simp only [Predicate.relocate, Predicate.readPaths, (Predicate.paths_relocate hρ f).2,
      (Predicate.paths_relocate hρ a).2]⟩
  | .lam b => ⟨rfl, by
    simp only [Predicate.relocate, Predicate.readPaths, (Predicate.paths_relocate hρ b).2]⟩
  | .cast v _ => ⟨rfl, by
    simp only [Predicate.relocate, Predicate.readPaths, (Predicate.paths_relocate hρ v).2]⟩
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => ⟨rfl, rfl⟩

/-- A value of `u` in a context, read as another point that agrees with it at `u`'s paths and its
binders, is a value of `u` there, when `u` reads only its own paths. -/
theorem inTypeIn_of_agree {keep : Path → Bool} {u : Ty} {p p' : T.Point} (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hkeep : ∀ σ, u.hasPath σ = true → keep σ = true)
    (hag : AgreeOn T keep p p') (h : T.inTypeIn p' Δ u) : T.inTypeIn p Δ u := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨σ, hσ, hp⟩ := Ty.hasPath_of_mem_leaves hwu he
    have hk : keep e.1 = true := by rw [hσ]; exact hkeep σ (by simpa using hp)
    exact (inLeaf_congr hag hk e.2).mpr (h.1 e he)
  · have h2 := h.2
    simp only [Ty.refinementsIn] at h2 ⊢
    rw [Predicate.allHold_iff] at h2 ⊢
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    have hr : (q0.relocate (ctxLoc Δ)).readsOnly keep = true := by
      unfold Predicate.readsOnly
      rw [(Predicate.paths_relocate (ctxLoc_atBinders Δ) q0).2]
      exact Predicate.readsOnly_mono hkeep (hreads q0 hq0)
    rw [Predicate.holds_congr_readsOnly hag.atoms _ hr]
    exact h2 _ hq

/-- **The semantic part, at one merge.** Given what the merge holds (`NodeExact`) on the diagonal,
and that the merge bounds an operand in its own order off it, a bound of both operands bounds the
merge. -/
theorem wbounds_of_exact (pol above : Bool) {u ta tb tm : Ty} (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hex : NodeExact T pol ta tb tm) (hs : sbounds T Δ m above u tm)
    (hoff : if pol then T.Within Δ ta tm else T.Within Δ tm ta)
    (h1 : wbounds T Δ above u ta) (h2 : wbounds T Δ above u tb) : wbounds T Δ above u tm := by
  unfold wbounds at h1 h2 ⊢
  cases pol <;> cases above <;>
    simp only [NodeExact, sbounds, Bool.false_eq_true, if_true, if_false] at hex hs hoff h1 h2 ⊢
  · -- A meet below which the bound sits: a value of the bound is one of both operands.
    exact fun p hΔ hp hl => hex Δ p hΔ (h1 p hΔ hp hl) (h2 p hΔ hp hl)
  · exact hoff.trans h1
  · exact h1.trans hoff
  · -- A join above which the bound sits: a value of the join reads, at its paths and its binders,
    -- as a value of an operand, which is one of the bound, and the bound reads only paths the join
    -- has.
    intro p hΔ hp hl
    obtain ⟨p', hag, hp'⟩ := hex Δ p hΔ ⟨hp, hl⟩
    have hΔ' := inBinders_of_binder_eq hag.binder hΔ
    have hu : T.inTypeIn p' Δ u := by
      rcases hp' with h | h
      · exact h1 p' hΔ' h.1 h.2
      · exact h2 p' hΔ' h.1 h.2
    exact inTypeIn_of_agree hwu hreads (Ty.hasPath_of_structurallyBelow hs) hag hu

/-- The merge bounds its left operand in the merge's own order, semantically: `coalesce_within`. -/
theorem within_merge_left (pol : Bool) {a b : CompactTy} {ta tm : Ty}
    (hwa : wellFormed a = true) (hwm : wellFormed (merge pol a b) = true)
    (ha : coalesce pol a = .ok (some ta)) (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then T.Within Δ ta tm else T.Within Δ tm ta := by
  have h := coalesce_within T (depth a + depth (merge pol a b) + 1) pol a (merge pol a b)
    (by omega) hwa hwm (absorbedBy_merge_left pol a b hwa) ta tm ha hm
  cases pol
  · simp only [BoundedBy, Bool.false_eq_true, if_false] at h ⊢
    exact (h.2 []).within
  · simp only [BoundedBy, if_true] at h ⊢
    exact (h.2 []).within

/-- The merge bounds its right operand in the merge's own order, semantically. -/
theorem within_merge_right (pol : Bool) {a b : CompactTy} {tb tm : Ty}
    (hwb : wellFormed b = true) (hwm : wellFormed (merge pol a b) = true)
    (hb : coalesce pol b = .ok (some tb)) (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then T.Within Δ tb tm else T.Within Δ tm tb := by
  have h := coalesce_within T (depth b + depth (merge pol a b) + 1) pol b (merge pol a b)
    (by omega) hwb hwm (absorbedBy_merge_right pol a b hwb) tb tm hb hm
  cases pol
  · simp only [BoundedBy, Bool.false_eq_true, if_false] at h ⊢
    exact (h.2 []).within
  · simp only [BoundedBy, if_true] at h ⊢
    exact (h.2 []).within

/-! ## The function case

The domains merge at the flipped polarity and on the flipped side, since a function's domain runs
against the edge, and a `data` domain is invariant, so it needs the bound carried both ways. The
domain and the codomain are frames of their own, each related by `bounds`. The codomain is related
under its binder at the upper side's domain (`fn_sbounds_edge`), so the bound's codomain meets each
side's codomain and the merged one under up to three binders:

- With the bound above, all three are judged under the bound's domain.
- With the bound below a positive merge, the merged domain is the meet of the sides' domains and is
  within each of them, so each side's judgment narrows to it.
- With the bound below a negative `data` merge, every domain is equivalent to the bound's.
- With the bound below a negative `compute` merge, the merged domain is the join of the sides'
  domains. Each side's codomain is conditioned on its own domain, and the bound below it there is
  one under the join only where the merge says so (`CarriesAt`).

A negative `compute` slot's codomain is read under its domain's facts (`codomainUnder`), which
changes no value where the binder lies within that domain (`subtyping_underFacts`). -/

/-- A bound below `c` under the binder at `d` remains one under the binder at `dm`, whatever the
binders outside. -/
def Carries (T : Theory) (d dm c : Ty) : Prop :=
  ∀ (Δ : List Binder) (u : Ty), u.WellFormed → Subtyping T (.dom d :: Δ) u c →
    Subtyping T (.dom dm :: Δ) u c

/-- At a negative merge of two `compute` function slots, each side's codomain carries from the
side's domain to the merged domain (`Carries`). Every other merge asks nothing. -/
def CarriesAt (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ _ _ (some (.compute, t₁)) _ _, .mk _ _ _ (some (.compute, t₂)) _ _ =>
    pol = false → ∀ D₁ C₁ D₂ C₂ Dm : Ty,
      coalesce true (opsDomain true t₁) = .ok (some D₁) →
      coalesce false (opsCodomain false .compute t₁) = .ok (some C₁) →
      coalesce true (opsDomain true t₂) = .ok (some D₂) →
      coalesce false (opsCodomain false .compute t₂) = .ok (some C₂) →
      coalesce true (merge true (opsDomain true t₁) (opsDomain true t₂)) = .ok (some Dm) →
      Carries T D₁ Dm C₁ ∧ Carries T D₂ Dm C₂
  | _, _ => True

/-- A bound judged in `Δ` holds in any context `Δ'` of the same shape whose every point is in
`Δ`. -/
theorem bounds_narrow {Δ' : List Binder} {above : Bool} {u t : Ty} (h : bounds T Δ above u t)
    (hs : Binder.SameShape Δ Δ') (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) :
    bounds T Δ' above u t := by
  cases above
  · exact bounds_false ((of_bounds_false h).narrow hs hΔ)
  · exact bounds_true ((of_bounds_true h).narrow hs hΔ)

/-- A bound under a function binder at `d` holds under one at a type within `d`. -/
theorem bounds_dom_narrow {d d' : Ty} {above : Bool} {u t : Ty}
    (h : bounds T (.dom d :: Δ) above u t) (hw : T.Within Δ d' d) :
    bounds T (.dom d' :: Δ) above u t :=
  bounds_narrow h ((Binder.SameShape.refl Δ).dom d d') (Theory.inBinders_dom_of_within hw)

/-- A codomain and its reading under its domain's facts are equivalent wherever the binder lies
within the domain. -/
theorem subtyping_codomainUnder {pol : Bool} {d : CompactTy} {D D' C : Ty}
    (hw : wellFormed d = true) (hc : coalesce pol d = .ok (some D)) (hC : C.WellFormed)
    (hin : T.Within Δ D' D) :
    Subtyping T (.dom D' :: Δ) C (C.underFacts (binderFacts d)) ∧
      Subtyping T (.dom D' :: Δ) (C.underFacts (binderFacts d)) C :=
  subtyping_underFacts T C hC (readPaths_binderFacts d) (factsHold_binderFacts T hw hc hin)

theorem sbounds_fun (pol above : Bool) {k : KindMerge} {t₁ t₂ : MergeTree (CompactTy × CompactTy)}
    {ca cb : Option (List Predicate)} {u ta tb tm : Ty} (Q : Ty → Prop)
    (hQw : ∀ t, Q t → t.WellFormed) (hk : k = .data ∨ k = .compute)
    (hwd₁ : wellFormed (opsDomain (!pol) t₁) = true)
    (hwd₂ : wellFormed (opsDomain (!pol) t₂) = true)
    (hwc₁ : wellFormed (opsCodomain pol k t₁) = true)
    (hwc₂ : wellFormed (opsCodomain pol k t₂) = true)
    (hQ : ∀ n1 k du cu, u.peel.1 = .fn n1 k du cu → Q du ∧ Q cu)
    (ihd : ∀ (Δ' : List Binder) (above' : Bool) (tx ty' tz t : Ty),
      coalesce (!pol) (opsDomain (!pol) t₁) = .ok (some tx) →
      coalesce (!pol) (opsDomain (!pol) t₂) = .ok (some ty') →
      coalesce (!pol) (merge (!pol) (opsDomain (!pol) t₁) (opsDomain (!pol) t₂))
        = .ok (some tz) →
      Q t → bounds T Δ' above' t tx → bounds T Δ' above' t ty' → bounds T Δ' above' t tz)
    (ihc : ∀ (Δ' : List Binder) (tx ty' tz t : Ty),
      coalesce pol (opsCodomain pol k t₁) = .ok (some tx) →
      coalesce pol (opsCodomain pol k t₂) = .ok (some ty') →
      coalesce pol (merge pol (opsCodomain pol k t₁) (opsCodomain pol k t₂)) = .ok (some tz) →
      Q t → bounds T Δ' above t tx → bounds T Δ' above t ty' → bounds T Δ' above t tz)
    (hcar : CarriesAt T pol (.mk [] none none (some (k, t₁)) ca wda)
      (.mk [] none none (some (k, t₂)) cb wdb))
    (ha : coalesce pol (.mk [] none none (some (k, t₁)) ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k, t₂)) cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none none (some (k, t₁)) ca wda)
      (.mk [] none none (some (k, t₂)) cb wdb)) = .ok (some tm))
    (hba : sbounds T Δ m above u ta) (hbb : sbounds T Δ m above u tb) :
    sbounds T Δ m above u tm := by
  rw [merge_fn_slot, mergeFun] at hm
  simp only [joinKind_idem] at hm
  obtain ⟨-, Da, Ca, hDa, hCa, rfl⟩ := coalesce_fun_ok pol ha
  obtain ⟨-, Db, Cb, hDb, hCb, rfl⟩ := coalesce_fun_ok pol hb
  obtain ⟨-, Dm, Cm, hDm, hCm, rfl⟩ := coalesce_fun_ok pol hm
  simp only [opsDomain, opsCodomain] at hDm hCm ⊢
  have hnf : ∀ n k d c, (Ty.fn n k d c).isRefined = false := fun _ _ _ _ => rfl
  rw [sbounds_peel_attach (hnf _ _ _ _) rfl] at hba hbb ⊢
  have hnu := Ty.peel_fst_not_refined u
  obtain ⟨n1, Du, Cu, hueq, hdoma, hinva, hcoda⟩ := fn_sbounds_edge above hba hnu
  obtain ⟨n1', Du', Cu', hueq', hdomb, hinvb, hcodb⟩ := fn_sbounds_edge above hbb hnu
  rw [hueq] at hueq'
  cases hueq'
  obtain ⟨hQd, hQc⟩ := hQ n1 _ Du Cu hueq
  rw [hueq]
  have hdm := ihd Δ (!above) Da Db Dm Du hDa hDb hDm hQd hdoma hdomb
  refine fn_sbounds_of above hdm
    (fun hkd => ihd Δ above Da Db Dm Du hDa hDb hDm hQd (hinva hkd) (hinvb hkd)) ?_
  have hwdm := wellFormed_merge _ (!pol) _ _ (Nat.lt_succ_self _) hwd₁ hwd₂ Da Db Dm hDa hDb hDm
  have hwcm := wellFormed_merge _ pol _ _ (Nat.lt_succ_self _) hwc₁ hwc₂ Ca Cb Cm hCa hCb hCm
  have hwCa := coalesce_wellFormed _ pol _ Ca (Nat.lt_succ_self _) hwc₁ hCa
  have hwCb := coalesce_wellFormed _ pol _ Cb (Nat.lt_succ_self _) hwc₂ hCb
  have hwCm := coalesce_wellFormed _ pol _ Cm (Nat.lt_succ_self _) hwcm hCm
  by_cases hplain : (pol || k == .data) = true
  · -- The codomains as materialized.
    have hun : ∀ (dm : CompactTy) (c : Ty), codomainUnder pol k dm c = c := fun dm c => by
      simp [codomainUnder, hplain]
    rw [hun] at hcoda hcodb ⊢
    cases above
    · simp only [Bool.false_eq_true, if_false] at hcoda hcodb ⊢
      cases pol
      · -- A negative `data` merge: each domain is equivalent to the bound's.
        have hkd : k = .data := by simpa using hplain
        have hkf : (if (k == .data) = true then FunKind.data else .compute) = .data := by
          simp [hkd]
        have hua : T.Within Δ Du Da := (of_bounds_false (hinva hkf)).2
        have hub : T.Within Δ Du Db := (of_bounds_false (hinvb hkf)).2
        have hmu : T.Within Δ Dm Du := (of_bounds_true hdm).2
        exact bounds_dom_narrow (ihc (.dom Du :: Δ) Ca Cb Cm Cu hCa hCb hCm hQc
            (bounds_dom_narrow hcoda hua) (bounds_dom_narrow hcodb hub)) hmu
      · -- A positive merge: the merged domain is the sides' meet, within each.
        have hma : T.Within Δ Dm Da := by
          simpa using within_merge_left (T := T) (Δ := Δ) false hwd₁ hwdm hDa hDm
        have hmb : T.Within Δ Dm Db := by
          simpa using within_merge_right (T := T) (Δ := Δ) false hwd₂ hwdm hDb hDm
        exact ihc (.dom Dm :: Δ) Ca Cb Cm Cu hCa hCb hCm hQc
          (bounds_dom_narrow hcoda hma) (bounds_dom_narrow hcodb hmb)
    · simp only [if_true] at hcoda hcodb ⊢
      exact ihc (.dom Du :: Δ) Ca Cb Cm Cu hCa hCb hCm hQc hcoda hcodb
  · -- A negative `compute` slot: each codomain read under its domain's facts.
    have hpol : pol = false := by cases pol <;> simp_all
    have hkc : k = .compute := by rcases hk with rfl | rfl <;> simp_all
    subst hpol hkc
    simp only [codomainUnder, Bool.false_or] at hcoda hcodb ⊢
    cases above
    · -- The bound below: each side's codomain carries from its domain to the join.
      simp only [Bool.false_eq_true, if_false] at hcoda hcodb ⊢
      obtain ⟨hca, hcb⟩ := hcar rfl Da Ca Db Cb Dm hDa hCa hDb hCb hDm
      have h1 : Subtyping T (.dom Da :: Δ) Cu Ca := subtyping_trans (of_bounds_false hcoda)
        (subtyping_codomainUnder hwd₁ hDa hwCa (Theory.Within.refl _)).2
      have h2 : Subtyping T (.dom Db :: Δ) Cu Cb := subtyping_trans (of_bounds_false hcodb)
        (subtyping_codomainUnder hwd₂ hDb hwCb (Theory.Within.refl _)).2
      have hwCu := hQw Cu hQc
      have h := of_bounds_false (ihc (.dom Dm :: Δ) Ca Cb Cm Cu hCa hCb hCm hQc
        (bounds_false (hca Δ Cu hwCu h1)) (bounds_false (hcb Δ Cu hwCu h2)))
      exact bounds_false (subtyping_trans h
        (subtyping_codomainUnder hwdm hDm hwCm (Theory.Within.refl _)).1)
    · -- The bound above: all three under the bound's domain, which lies within each domain.
      simp only [if_true] at hcoda hcodb ⊢
      have hua : T.Within Δ Du Da := (of_bounds_false hdoma).2
      have hub : T.Within Δ Du Db := (of_bounds_false hdomb).2
      have hum : T.Within Δ Du Dm := (of_bounds_false hdm).2
      have h1 : Subtyping T (.dom Du :: Δ) Ca Cu :=
        subtyping_trans (subtyping_codomainUnder hwd₁ hDa hwCa hua).1 (of_bounds_true hcoda)
      have h2 : Subtyping T (.dom Du :: Δ) Cb Cu :=
        subtyping_trans (subtyping_codomainUnder hwd₂ hDb hwCb hub).1 (of_bounds_true hcodb)
      have h := of_bounds_true (ihc (.dom Du :: Δ) Ca Cb Cm Cu hCa hCb hCm hQc
        (bounds_true h1) (bounds_true h2))
      exact bounds_true (subtyping_trans (subtyping_codomainUnder hwdm hDm hwCm hum).2 h)

/-! ## Where the merge is exact

`NodeExact` is asked of the merge at its root and at every frame it reaches: each variant payload at
a tag both operands carry and each function domain and codomain, through the fields both operands
carry, since each frame is related by its own `bounds`. A field is not a frame: its values are read
through its product's paths. `CarriesAt` is asked at the root and at every position inside, fields
included, since a function may sit at any of them. `PartsFrameFree` is asked at the same
positions. At a field it follows from the enclosing product's, since a frame-free part's fields are
frame-free. -/

/-- The frames a merge of `a` and `b` at `pol` reaches, each at the polarity it merges at: a
variant's payloads at a tag both operands carry, a function's merged domains at the flipped polarity
and, between slots of one kind, its merged codomains, the frames reached through a field both
operands carry, and the frames inside each of these. -/
inductive Reaches : Bool → CompactTy → CompactTy → Bool → CompactTy → CompactTy → Prop where
  | payload {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {ma mb : List (FieldKey × CompactTy)}
      {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
      {ca cb : Option (List Predicate)} {wda wdb : Option TupleWidth} {k : FieldKey}
      {v w : CompactTy} :
      ma.lookup k = some v → mb.lookup k = some w →
      Reaches pol (.mk as ra (some ma) fa ca wda) (.mk bs rb (some mb) fb cb wdb) pol v w
  | dom {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k₁ k₂ : KindMerge}
      {t₁ t₂ : MergeTree (CompactTy × CompactTy)} :
      Reaches pol (.mk as ra va (some (k₁, t₁)) ca wda) (.mk bs rb vb (some (k₂, t₂)) cb wdb)
        (!pol) (opsDomain (!pol) t₁) (opsDomain (!pol) t₂)
  | cod {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k : KindMerge} {t₁ t₂ : MergeTree (CompactTy × CompactTy)} :
      Reaches pol (.mk as ra va (some (k, t₁)) ca wda) (.mk bs rb vb (some (k, t₂)) cb wdb)
        pol (opsCodomain pol k t₁) (opsCodomain pol k t₂)
  | field {pol pol' : Bool} {as bs : List Atom} {ma mb : List (FieldKey × CompactTy)}
      {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
      {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
      {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k : FieldKey} {v w a' b' : CompactTy} :
      ma.lookup k = some v → mb.lookup k = some w → Reaches pol v w pol' a' b' →
      Reaches pol (.mk as (some (ma, La)) va fa ca wda) (.mk bs (some (mb, Lb)) vb fb cb wdb)
        pol' a' b'
  | trans {pol pol₁ pol' : Bool} {a b a₁ b₁ a' b' : CompactTy} :
      Reaches pol a b pol₁ a₁ b₁ → Reaches pol₁ a₁ b₁ pol' a' b' → Reaches pol a b pol' a' b'

/-- The positions a merge of `a` and `b` at `pol` reaches, each at the polarity it merges at: its
root, and every position inside a field both operands carry or a frame the merge reaches. -/
inductive Inside : Bool → CompactTy → CompactTy → Bool → CompactTy → CompactTy → Prop where
  | refl {pol : Bool} {a b : CompactTy} : Inside pol a b pol a b
  | field {pol pol' : Bool} {as bs : List Atom} {ma mb : List (FieldKey × CompactTy)}
      {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
      {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
      {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k : FieldKey} {v w a' b' : CompactTy} :
      ma.lookup k = some v → mb.lookup k = some w → Inside pol v w pol' a' b' →
      Inside pol (.mk as (some (ma, La)) va fa ca wda) (.mk bs (some (mb, Lb)) vb fb cb wdb)
        pol' a' b'
  | frame {pol pol₁ pol' : Bool} {a b a₁ b₁ a' b' : CompactTy} :
      Reaches pol a b pol₁ a₁ b₁ → Inside pol₁ a₁ b₁ pol' a' b' → Inside pol a b pol' a' b'

/-- The merge of `a` and `b` at `pol` is exact at its own root. -/
def ExactAt (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ ta tb tm, coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
    coalesce pol (merge pol a b) = .ok (some tm) → NodeExact T pol ta tb tm

/-- The merge is exact at every frame it reaches. -/
def FramesExact (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ pol' a' b', Reaches pol a b pol' a' b' → ExactAt T pol' a' b'

/-- Every position the merge reaches carries its codomains (`CarriesAt`). -/
def CarriesThrough (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ pol' a' b', Inside pol a b pol' a' b' → CarriesAt T pol' a' b'

/-- At a positive merge of two products, the parts both operands carry hold no function or
variant. Every other merge asks nothing. -/
def PartsFrameFree (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ (some (ma, _)) _ _ _ _, .mk _ (some (mb, _)) _ _ _ _ =>
    pol = true → ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
      FrameFree true v ∧ FrameFree true w
  | _, _ => True

/-- Every position the merge reaches is one whose positive product merge has frame-free parts
(`PartsFrameFree`). -/
def JoinsFrameFree (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ pol' a' b', Inside pol a b pol' a' b' → PartsFrameFree pol' a' b'

/-- The merge is exact at its root and at every frame it reaches, carries its codomains at every
position it reaches, and joins only frame-free parts of products there. -/
def MergeExact (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ExactAt T pol a b ∧ FramesExact T pol a b ∧ CarriesThrough T pol a b ∧ JoinsFrameFree pol a b

theorem FramesExact.field {pol : Bool} {as bs : List Atom} {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
    {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k : FieldKey} {v w : CompactTy}
    (h : FramesExact T pol (.mk as (some (ma, La)) va fa ca wda)
      (.mk bs (some (mb, Lb)) vb fb cb wdb))
    (hv : ma.lookup k = some v) (hw : mb.lookup k = some w) : FramesExact T pol v w :=
  fun _ _ _ hr => h _ _ _ (.field hv hw hr)

theorem CarriesThrough.field {pol : Bool} {as bs : List Atom}
    {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
    {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k : FieldKey} {v w : CompactTy}
    (h : CarriesThrough T pol (.mk as (some (ma, La)) va fa ca wda)
      (.mk bs (some (mb, Lb)) vb fb cb wdb))
    (hv : ma.lookup k = some v) (hw : mb.lookup k = some w) : CarriesThrough T pol v w :=
  fun _ _ _ hi => h _ _ _ (.field hv hw hi)

theorem JoinsFrameFree.field {pol : Bool} {as bs : List Atom}
    {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
    {fa fb : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k : FieldKey} {v w : CompactTy}
    (h : JoinsFrameFree pol (.mk as (some (ma, La)) va fa ca wda)
      (.mk bs (some (mb, Lb)) vb fb cb wdb))
    (hv : ma.lookup k = some v) (hw : mb.lookup k = some w) : JoinsFrameFree pol v w :=
  fun _ _ _ hi => h _ _ _ (.field hv hw hi)

/-- A frame the merge reaches is exact wherever the merge is, below its root. -/
theorem mergeExact_of_reaches {pol pol' : Bool} {a b a' b' : CompactTy}
    (hfx : FramesExact T pol a b) (hcx : CarriesThrough T pol a b) (hjx : JoinsFrameFree pol a b)
    (hr : Reaches pol a b pol' a' b') : MergeExact T pol' a' b' :=
  ⟨hfx _ _ _ hr, fun _ _ _ hr' => hfx _ _ _ (.trans hr hr'),
    fun _ _ _ hi => hcx _ _ _ (.frame hr hi), fun _ _ _ hi => hjx _ _ _ (.frame hr hi)⟩

/-- `ReadsOwnPaths` at every frame of `t`: each variant payload and function domain and codomain
reached through `t`'s product tree, and every frame inside those. -/
inductive FramesReadOwnPaths : Ty → Prop where
  | base (b : BaseTy) : FramesReadOwnPaths (.base b)
  | uintRange (n : Nat) : FramesReadOwnPaths (.uintRange n)
  | dataSource (s : String) : FramesReadOwnPaths (.dataSource s)
  | txn : FramesReadOwnPaths .txn
  | fn {n : Option String} {k : FunKind} {d c : Ty} :
      ReadsOwnPaths d → FramesReadOwnPaths d → ReadsOwnPaths c → FramesReadOwnPaths c →
      FramesReadOwnPaths (.fn n k d c)
  | tuple {ts : List Ty} : (∀ t ∈ ts, FramesReadOwnPaths t) → FramesReadOwnPaths (.tuple ts)
  | openTuple {ts : List Ty} : (∀ t ∈ ts, FramesReadOwnPaths t) →
      FramesReadOwnPaths (.openTuple ts)
  | record {fs : List (String × Ty)} : (∀ f ∈ fs, FramesReadOwnPaths f.2) →
      FramesReadOwnPaths (.record fs)
  | variant {tags : List (FieldKey × Ty)} : (∀ e ∈ tags, ReadsOwnPaths e.2) →
      (∀ e ∈ tags, FramesReadOwnPaths e.2) → FramesReadOwnPaths (.variant tags)
  | refined {b : Ty} {ps : List Predicate} : FramesReadOwnPaths b →
      FramesReadOwnPaths (.refined b ps)

/-- Every refinement of `t` reads only its own frame's paths, at `t`'s root and at every frame. -/
def OwnReads (t : Ty) : Prop := ReadsOwnPaths t ∧ FramesReadOwnPaths t

theorem FramesReadOwnPaths.peel_fst : {t : Ty} → FramesReadOwnPaths t →
    FramesReadOwnPaths t.peel.1
  | .refined b _, .refined h => FramesReadOwnPaths.peel_fst (t := b) h
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h | .tuple _, h
  | .openTuple _, h | .record _, h | .variant _, h => h

theorem FramesReadOwnPaths.of_productAt {x t : Ty} {k : FieldKey} (h : FramesReadOwnPaths x)
    (hk : productAt x k = some t) : FramesReadOwnPaths t := by
  cases x <;> cases k <;> simp only [productAt] at hk <;> try cases hk
  · cases h with | tuple h => exact h t (List.mem_of_getElem? hk)
  · cases h with | openTuple h => exact h t (List.mem_of_getElem? hk)
  · cases h with | record h => exact h _ (mem_of_lookup hk)

theorem FramesReadOwnPaths.of_variantAt {x t : Ty} {k : FieldKey} (h : FramesReadOwnPaths x)
    (hk : variantAt x k = some t) : OwnReads t := by
  cases x <;> simp only [variantAt] at hk <;> try cases hk
  cases h with
  | variant h h' => exact ⟨h _ (mem_of_lookup hk), h' _ (mem_of_lookup hk)⟩

theorem FramesReadOwnPaths.fn_frames {n : Option String} {k : FunKind} {d c : Ty}
    (h : FramesReadOwnPaths (.fn n k d c)) : OwnReads d ∧ OwnReads c := by
  cases h with | fn hd hfd hc hfc => exact ⟨⟨hd, hfd⟩, ⟨hc, hfc⟩⟩

/-! ## The lemma, assembled

Fuel on the summed depth, as `coalesce_monotone`: a function's merged domain and codomain can be
larger than the operands they merge but are no deeper (`depth_opsDomain_lt`). `coalesce_shape` pins
each materializing operand to one of the atom, record, variant, and function shapes, and what
refutes a mismatched pairing is the merge: it leaves both slots populated and `combine` refuses two
contributions, so twelve of the sixteen cases close on `merge_shape_agrees`.

The induction carries the structural part, under any binders. A product's fields are related
structurally and so recurse in it. A variant's payloads and a function's domain and codomain are
frames, related by a whole `bounds`: the structural part from the induction, and the semantic part
from what the merge holds there (`wbounds_of_exact`). -/

theorem wellFormed_of_concreteAt {pol : Bool} {a : CompactTy} (h : concreteAt pol a = true) :
    wellFormed a = true := by
  simp only [concreteAt, Bool.and_eq_true] at h
  exact h.1

/-- The semantic part, at a frame: `wbounds_of_exact`, with the merge's bound read through
`coalesce_within`, which needs the merge `wellFormed` (`wellFormed_merge`). -/
theorem wbounds_merge (pol above : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hwa : wellFormed a = true) (hwb : wellFormed b = true) (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hex : ExactAt T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm)) (hs : sbounds T Δ m above u tm)
    (h1 : wbounds T Δ above u ta) (h2 : wbounds T Δ above u tb) : wbounds T Δ above u tm := by
  have hwm := wellFormed_merge (depth a + depth b + 1) pol a b (by omega) hwa hwb ta tb tm
    ha hb hm
  exact wbounds_of_exact pol above hwu hreads (hex ta tb tm ha hb hm) hs
    (within_merge_left pol hwa hwm ha hm) h1 h2

theorem sbounds_merge : ∀ (n : Nat) (pol above : Bool) (a b : CompactTy) (u : Ty)
    (Δ : List Binder) (m : Option Path),
    depth a + depth b < n → concreteAt pol a = true → concreteAt pol b = true → u.WellFormed →
    FramesReadOwnPaths u → FramesExact T pol a b → CarriesThrough T pol a b →
    JoinsFrameFree pol a b →
    ∀ (ta tb tm : Ty),
      coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
      coalesce pol (merge pol a b) = .ok (some tm) →
      sbounds T Δ m above u ta → sbounds T Δ m above u tb → sbounds T Δ m above u tm := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol above a b u Δ m hfuel hga hgb hwu hfu hfx hcx hjx ta tb tm ha hb hm hba hbb
    -- A frame below: its whole bound, the structural part by the induction.
    have hfull : ∀ (Δ' : List Binder) (pol' above' : Bool) (a' b' : CompactTy) (t : Ty),
        depth a' + depth b' < n → concreteAt pol' a' = true → concreteAt pol' b' = true →
        t.WellFormed → OwnReads t → MergeExact T pol' a' b' →
        ∀ (tx ty' tz : Ty),
          coalesce pol' a' = .ok (some tx) → coalesce pol' b' = .ok (some ty') →
          coalesce pol' (merge pol' a' b') = .ok (some tz) →
          bounds T Δ' above' t tx → bounds T Δ' above' t ty' → bounds T Δ' above' t tz := by
      intro Δ' pol' above' a' b' t hsz hga' hgb' hwt hot hex' tx ty' tz hx hy hz h1 h2
      rw [bounds_iff] at h1 h2 ⊢
      have hs := ih pol' above' a' b' t Δ' none hsz hga' hgb' hwt hot.2 hex'.2.1 hex'.2.2.1
        hex'.2.2.2 tx ty' tz hx hy hz h1.1 h2.1
      exact ⟨hs, wbounds_merge pol' above' (wellFormed_of_concreteAt hga')
        (wellFormed_of_concreteAt hgb') hwt hot.1 hex'.1 hx hy hz hs h1.2 h2.2⟩
    -- `concreteAt`, projected onto a keyed payload.
    have hconc : ∀ (m : List (FieldKey × CompactTy)) (k : FieldKey) (v : CompactTy),
        wellFormedKeys m (m.map Prod.fst) = true → kindResolvedKeys pol m (m.map Prod.fst) = true →
        m.lookup k = some v → concreteAt pol v = true := by
      intro m k v hw hk hv
      simp only [concreteAt, Bool.and_eq_true]
      exact ⟨wfKeys_iff.mp hw k (mem_keys_of_lookup hv) v hv,
        kindResolvedKeys_iff.mp hk k (mem_keys_of_lookup hv) v hv⟩
    have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
    have hfup : FramesReadOwnPaths u.peel.1 := hfu.peel_fst
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    rcases coalesce_shape pol ha with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    -- atoms / atoms
    · exact sbounds_atoms pol above hane hbne ha hb hm hba hbb
    -- atoms / record, variant, function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- record / atoms
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- record / record: the fields recurse structurally.
    · obtain ⟨hwka, hkka⟩ := concrete_record_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_record_keys hgb
      have hsa := mapDepth_lt_record (a := []) (m := ma) (L := La) (v := none) (f := none)
        (c := ca) (wd := wda)
      have hsb := mapDepth_lt_record (a := []) (m := mb) (L := Lb) (v := none) (f := none)
        (c := cb) (wd := wdb)
      have hwa := wellFormed_of_concreteAt hga
      have hwb := wellFormed_of_concreteAt hgb
      obtain ⟨-, hnda, -⟩ := wellFormed_record_parts hwa
      obtain ⟨-, hndb, -⟩ := wellFormed_record_parts hwb
      have hwm := wellFormed_merge _ pol _ _ (Nat.lt_succ_self _) hwa hwb ta tb tm ha hb hm
      -- A part's materialization is frame-free where its position is.
      have hffc : ∀ (mx : List (FieldKey × CompactTy)) (k : FieldKey) (x : CompactTy),
          wellFormedKeys mx (mx.map Prod.fst) = true → mx.lookup k = some x →
          FrameFree true x → ∀ tx, coalesce pol x = .ok (some tx) → Ty.FrameFree true tx :=
        fun mx k x hwk hx hff tx hcx =>
          frameFree_coalesce hff (keysUnique_of_wellFormed _ x (Nat.lt_succ_self _)
            (wfKeys_iff.mp hwk k (mem_keys_of_lookup hx) x hx)) hcx
      refine sbounds_record pol above (fun t => t.WellFormed ∧ FramesReadOwnPaths t) hnda hndb hwu
        (fun k t ht => ⟨productAt_wellFormed hwup ht, hfup.of_productAt ht⟩)
        (fun k v w tv tw tvw t Δ' m' hv hw hcv hcw hcvw hQ hbv hbw => ?_)
        (fun hp _ _ => ⟨by simpa [hp] using within_merge_left (T := T) (Δ := Δ) pol hwa hwm ha hm,
          by simpa [hp] using within_merge_right (T := T) (Δ := Δ) pol hwb hwm hb hm⟩)
        (fun hp _ _ k v w hv hw =>
          ⟨hffc ma k v hwka hv ((hjx _ _ _ .refl) hp k v w hv hw).1,
            hffc mb k w hwkb hw ((hjx _ _ _ .refl) hp k v w hv hw).2⟩)
        ha hb hm hba hbb
      have := depth_le_mapDepth_of_lookup hv
      have := depth_le_mapDepth_of_lookup hw
      exact ih pol above v w t Δ' m' (by omega) (hconc ma k v hwka hkka hv)
        (hconc mb k w hwkb hkkb hw) hQ.1 hQ.2 (hfx.field hv hw) (hcx.field hv hw)
        (hjx.field hv hw) tv tw tvw hcv hcw hcvw hbv hbw
    -- record / variant, function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / atoms, record
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / variant: the payloads are frames.
    · obtain ⟨hwka, hkka⟩ := concrete_variant_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_variant_keys hgb
      have hsa := mapDepth_lt_variant (a := []) (m := ma) (r := none) (f := none)
        (c := ca) (wd := wda)
      have hsb := mapDepth_lt_variant (a := []) (m := mb) (r := none) (f := none)
        (c := cb) (wd := wdb)
      obtain ⟨-, hnda⟩ := wellFormed_variant_parts (wellFormed_of_concreteAt hga)
      obtain ⟨-, hndb⟩ := wellFormed_variant_parts (wellFormed_of_concreteAt hgb)
      refine sbounds_variant pol above (fun t => t.WellFormed ∧ OwnReads t) hnda hndb hwu
        (fun k t ht => ⟨variantAt_wellFormed hwup ht, hfup.of_variantAt ht⟩)
        (fun k v w tv tw tvw t hv hw hcv hcw hcvw hQ hbv hbw => ?_) ha hb hm hba hbb
      have := depth_le_mapDepth_of_lookup hv
      have := depth_le_mapDepth_of_lookup hw
      exact hfull Δ pol above v w t (by omega) (hconc ma k v hwka hkka hv)
        (hconc mb k w hwkb hkkb hw) hQ.1 hQ.2 (mergeExact_of_reaches hfx hcx hjx (.payload hv hw))
        tv tw tvw hcv hcw hcvw hbv hbw
    -- variant / function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / atoms, record, variant
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / function: the merged domain and codomain are frames.
    · obtain ⟨k₁, t₁⟩ := ga
      obtain ⟨k₂, t₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      -- The merge materializes, so the two resolved kinds are one.
      have hkk : k₁ = k₂ := by
        have hm' := hm
        rw [merge_fn_slot, mergeFun] at hm'
        obtain ⟨hkm, -⟩ := coalesce_fun_ok pol hm'
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
        all_goals first | rfl | (exfalso; simp [joinKind] at hkm)
      subst hkk
      have hdd₁ := depth_opsDomain_lt (a := []) (r := none) (v := none) (c := ca) (k := k₁)
        (t := t₁) (wd := wda) (!pol)
      have hdd₂ := depth_opsDomain_lt (a := []) (r := none) (v := none) (c := cb) (k := k₁)
        (t := t₂) (wd := wdb) (!pol)
      have hdc₁ := depth_opsCodomain_lt (a := []) (r := none) (v := none) (c := ca) (k := k₁)
        (t := t₁) (wd := wda) pol k₁
      have hdc₂ := depth_opsCodomain_lt (a := []) (r := none) (v := none) (c := cb) (k := k₁)
        (t := t₂) (wd := wdb) pol k₁
      refine sbounds_fun pol above (fun t => t.WellFormed ∧ OwnReads t) (fun _ h => h.1) hk₁
        (wellFormed_of_concreteAt hgd₁) (wellFormed_of_concreteAt hgd₂)
        (wellFormed_of_concreteAt hgc₁) (wellFormed_of_concreteAt hgc₂)
        (fun n1 k du cu hu => by
          rw [hu] at hwup hfup
          obtain ⟨hod, hoc⟩ := hfup.fn_frames
          exact ⟨⟨hwup.fn_domain, hod⟩, ⟨hwup.fn_codomain, hoc⟩⟩)
        (fun Δ' above' tx ty' tz t h1 h2 h3 hQ hb1 hb2 =>
          hfull Δ' (!pol) above' _ _ t (by omega) hgd₁ hgd₂ hQ.1 hQ.2
            (mergeExact_of_reaches hfx hcx hjx .dom) tx ty' tz h1 h2 h3 hb1 hb2)
        (fun Δ' tx ty' tz t h1 h2 h3 hQ hb1 hb2 =>
          hfull Δ' pol above _ _ t (by omega) hgc₁ hgc₂ hQ.1 hQ.2
            (mergeExact_of_reaches hfx hcx hjx .cod) tx ty' tz h1 h2 h3 hb1 hb2)
        (hcx _ _ _ .refl) ha hb hm hba hbb

/-- **Leastness at both sides, over types.** A type bounding both operands bounds the merge,
structurally and semantically, where the merge is exact (`MergeExact`) and the bound reads only its
own paths (`OwnReads`). -/
theorem bounds_merge (pol above : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true) (hwu : u.WellFormed)
    (hou : OwnReads u) (hex : MergeExact T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T Δ above u ta) (h2 : bounds T Δ above u tb) : bounds T Δ above u tm := by
  rw [bounds_iff] at h1 h2 ⊢
  have hs := sbounds_merge (depth a + depth b + 1) pol above a b u Δ none (by omega) hga hgb hwu
    hou.2 hex.2.1 hex.2.2.1 hex.2.2.2 ta tb tm ha hb hm h1.1 h2.1
  exact ⟨hs, wbounds_merge pol above (wellFormed_of_concreteAt hga) (wellFormed_of_concreteAt hgb)
    hwu hou.1 hex.1 ha hb hm hs h1.2 h2.2⟩

/-! ## The two instances

`bounds_merge` quantifies the bound's side independently of the polarity, and the two settings of
that parameter are two different statements. The diagonal is leastness. The off-diagonal says a type
both operands bound is bounded by the merge, which a `data` function's domain consumes. It is not
leastness: at a positive merge leastness is about upper bounds, and the off-diagonal is about lower
ones. -/

/-- **Leastness, over types.** A type above both operands is above the merge at a positive
position, and one below both is below it at a negative one, over every well-formed type reading
only its own paths, under any binders, in every theory where the merge is exact (`MergeExact`).

`Ty.WellFormed` is the same invariant transitivity and reflexivity assume: uniquely-keyed records
and variants, without which the find-first rules and the equality short-circuit disagree.

The statement covers every tuple width the merge materializes: a closed tuple bounded by `u` fixes
`u`'s width when `u` is closed, so both operands are closed at that width and so is the merge
(`TupleWidth.merge_eq_exactly`). Two closed tuples of different widths have no merge at either
polarity; the width conflicts and the merge does not materialize. -/
theorem merge_is_least_type (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true) (hwu : u.WellFormed)
    (hou : OwnReads u) (hex : MergeExact T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T Δ pol u ta) (h2 : bounds T Δ pol u tb) : bounds T Δ pol u tm :=
  bounds_merge pol pol hga hgb hwu hou hex ha hb hm h1 h2

/-- Leastness spelled with `Subtyping` at each polarity, which is `MergeIsLeastAt`'s
statement over one candidate. -/
theorem merge_is_least_type_pos {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concreteAt true a = true) (hgb : concreteAt true b = true) (hwu : u.WellFormed)
    (hou : OwnReads u) (hex : MergeExact T true a b)
    (ha : coalesce true a = .ok (some ta)) (hb : coalesce true b = .ok (some tb))
    (hm : coalesce true (merge true a b) = .ok (some tm))
    (h1 : Subtyping T Δ ta u) (h2 : Subtyping T Δ tb u) : Subtyping T Δ tm u :=
  of_bounds_true
    (merge_is_least_type true hga hgb hwu hou hex ha hb hm (bounds_true h1) (bounds_true h2))

theorem merge_is_least_type_neg {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concreteAt false a = true) (hgb : concreteAt false b = true) (hwu : u.WellFormed)
    (hou : OwnReads u) (hex : MergeExact T false a b)
    (ha : coalesce false a = .ok (some ta)) (hb : coalesce false b = .ok (some tb))
    (hm : coalesce false (merge false a b) = .ok (some tm))
    (h1 : Subtyping T Δ u ta) (h2 : Subtyping T Δ u tb) : Subtyping T Δ u tm :=
  of_bounds_false
    (merge_is_least_type false hga hgb hwu hou hex ha hb hm (bounds_false h1) (bounds_false h2))

/-! ## The sample -/

theorem pool_wellFormed : ∀ u ∈ pool, u.WellFormed := by
  intro u hu
  obtain ⟨pol, t, hwt, hct⟩ := mem_pool hu
  exact coalesce_wellFormed (depth t + 1) pol t u (by omega) hwt hct

-- The sample's leastness line, evaluated.
#guard ((cases concreteAt).filter fun c => !MergeIsLeastAt c.1 c.2.1 c.2.2).isEmpty

/-! ## A widened leaf keeps its bound

A positive merge keeps a narrower refined range's refinements under the range's bound. Even the free
theory reads `0..0`, which has no element: `{0..0 | 𝑝}` and `{0..5 | 𝑞}` are both below
`{0..5 | 𝑞}`, and so is their merge `{0..5 | (𝑝 ∧ 0 ≤ __elem ∧ __elem < 0) ∨ 𝑞}`. Joined
without the bound, the merge would be `{0..5 | 𝑝 ∨ 𝑞}`, which is not below `{0..5 | 𝑞}`. -/

#guard
  let a : CompactTy := .mk [.uintRange 0] none none none (some [.var "p"]) none
  let b : CompactTy := .mk [.uintRange 5] none none none (some [.var "q"]) none
  let u : Ty := .refined (.uintRange 5) [.var "q"]
  concreteAt true a && concreteAt true b &&
    match coalesce true a, coalesce true b, coalesce true (merge true a b) with
    | .ok (some ta), .ok (some tb), .ok (some tm) =>
        subtypeCheck freeAsk [] ta u && subtypeCheck freeAsk [] tb u && subtypeCheck freeAsk [] tm u
          && !subtypeCheck freeAsk []
            (.refined (.uintRange 5) (mergeSets true [.var "p"] [.var "q"])) u
    | _, _, _ => false

end CompactTy
end CclFormal
