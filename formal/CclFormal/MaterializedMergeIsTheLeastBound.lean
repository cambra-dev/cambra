import CclFormal.MaterializedMergeIsABound
import CclFormal.SubtypingIsTransitive

/-!
# The materialized merge is the least bound, over types

`bounds_merge` varies the subtype-bound direction independently of merge polarity.
`merge_is_least_type` specializes their equality: a well-formed type `u` bounding two successfully
materialized concrete operands also bounds their materialized merge. This does not assert that the
merge bounds those operands.

The structural part of a bound (`sbounds`) holds with no hypothesis on the operands. The semantic
part reads each type's values through every path of its product tree, and there leastness has two
hypotheses: `u` reads only its own paths, at its root and at every frame (`OwnReads`), and the merge
is exact at its root and at every frame it reaches (`MergeExact`). `MergeIsExact.lean` proves
exactness at every negative merge and derives it at a positive one from a hypothesis on each product
the merge joins.

`coalesce_wellFormed` establishes candidate-pool well-formedness, and a `#guard` evaluates the
sample's leastness line. See `formal/design.md`, "Bound and leastness hypotheses" and "Checked
samples and their limits".
-/

namespace CclFormal
namespace CompactTy

variable {T : Theory}

/-! ## The side a bound sits on -/

/-- `u` bounds `t` from above or from below, the side a parameter:
`bounds T true u t` is `Subtyping t u` and `bounds T false u t` is `Subtyping u t`. In both, `u` is
the bound and `t` the type it bounds.

The bound's side is independent of the merge's polarity. A positive merge's least bound is an upper
one and a negative merge's is a lower one, so leastness is the diagonal. The off-diagonal is what a
`data` function's domain needs: a domain flips the polarity and the bound's side together, and a
`data` domain is invariant, so it is bounded on both sides. -/
def bounds (T : Theory) (above : Bool) (u t : Ty) : Prop :=
  if above then Subtyping T t u else Subtyping T u t

theorem bounds_true {u t : Ty} (h : Subtyping T t u) : bounds T true u t := by
  simpa [bounds] using h

theorem bounds_false {u t : Ty} (h : Subtyping T u t) : bounds T false u t := by
  simpa [bounds] using h

theorem of_bounds_true {u t : Ty} (h : bounds T true u t) : Subtyping T t u := by
  simpa [bounds] using h

theorem of_bounds_false {u t : Ty} (h : bounds T false u t) : Subtyping T u t := by
  simpa [bounds] using h

/-- The structural part of `bounds`: the shapes no theory reads. -/
def sbounds (T : Theory) (above : Bool) (u t : Ty) : Prop :=
  if above then StructurallyBelow T t u else StructurallyBelow T u t

/-- The semantic part of `bounds`: every value of the lower type, read at the root, is one of the
upper's. -/
def wbounds (T : Theory) (above : Bool) (u t : Ty) : Prop :=
  if above then T.Within t u else T.Within u t

theorem bounds_iff {above : Bool} {u t : Ty} :
    bounds T above u t ↔ sbounds T above u t ∧ wbounds T above u t := by
  cases above <;> simp [bounds, sbounds, wbounds, Subtyping]

/-- The structural part passes over refinement layers on both sides. -/
theorem sbounds_peel_iff {above : Bool} {u t : Ty} :
    sbounds T above u t ↔ sbounds T above u.peel.1 t.peel.1 := by
  cases above <;> simp only [sbounds, Bool.false_eq_true, if_false, if_true] <;>
    exact StructurallyBelow.peel_iff

/-- A materialized product's bare shape, under its rows' refinements and its slot's. -/
theorem peel_attach_withRows {base : Ty} (h : base.isRefined = false) (L : List (List Predicate))
    (c : Option (List Predicate)) : (attachRefinements (withRows L base) c).peel.1 = base := by
  rw [withRows, attachRefinements_attachRefinements h, peel_attachRefinements h]

/-! ## Products, viewed by key

A tuple and a record are the same shape read with two spellings of the key, and `coalesce`'s record
slot materializes to whichever its map's keys call for. `StructurallyBelow`'s product rules differ
in how the key is written and in one more fact, the closed tuple's width: a closed tuple is above
only a closed tuple listing exactly its positions. So the statements below are about the
key-indexed view plus that closure (`ClosedBelow`), and the rules are recovered from it. -/

/-- A key's spelling: a tuple's position or a record's name. `coalesce` refuses a
map that mixes them (`CoalesceError.partialRecord`, the Rust's `UnresolvedPartial`). -/
inductive KeyKind where
  | positional | named
deriving DecidableEq, Repr

/-- A key's own spelling. -/
def keyKind : FieldKey → KeyKind
  | .idx _ => .positional
  | .name _ => .named

/-- A product's spelling, and `none` for what is not a product. -/
def productKind : Ty → Option KeyKind
  | .tuple _ | .openTuple _ => some .positional
  | .record _ => some .named
  | _ => none

/-- Whether a product's fields are all of the fields any subtype of it may carry: true of a closed
tuple, whose width is part of its type, and of no other product. -/
def productClosed : Ty → Bool
  | .tuple _ => true
  | _ => false

/-- The field a product carries at a key: a tuple's position, a record's name. A
key of the other spelling resolves nowhere. -/
def productAt : Ty → FieldKey → Option Ty
  | .tuple ts, .idx i | .openTuple ts, .idx i => ts[i]?
  | .record fs, .name n => List.lookup n fs
  | _, _ => none

/-- The closure half of a product edge `x <: y`: when `y` is closed, so is `x`, and every field
`x` carries `y` carries too. With the field half, that makes the widths equal. -/
def ClosedBelow (x y : Ty) : Prop :=
  productClosed y = true → productClosed x = true ∧
    ∀ key s, productAt x key = some s → (productAt y key).isSome = true

/-- The payload a variant accepts at a tag. -/
def variantAt : Ty → FieldKey → Option Ty
  | .variant tags, k => List.lookup k tags
  | _, _ => none

theorem nodupKeys_iff {l : List FieldKey} : nodupKeys l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupKeys]
  | cons k ks ih => simp [nodupKeys, ih]

/-! ## Products, read through the view -/

theorem productKind_positional : ∀ {x : Ty}, productKind x = some .positional →
    ∃ ts, x = .tuple ts ∨ x = .openTuple ts
  | .tuple ts, _ => ⟨ts, .inl rfl⟩
  | .openTuple ts, _ => ⟨ts, .inr rfl⟩
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h
  | .record _, h | .variant _, h | .refined .., h => by simp [productKind] at h

theorem productKind_named : ∀ {x : Ty}, productKind x = some .named → ∃ fs, x = .record fs
  | .record fs, _ => ⟨fs, rfl⟩
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h
  | .tuple _, h | .openTuple _, h | .variant _, h | .refined .., h => by simp [productKind] at h

/-- A leaf of the `Int` chain is not a product. -/
theorem productKind_of_inIntChain {x : Ty} (h : inIntChain x = true) : productKind x = none := by
  cases x with
  | base b => cases b <;> simp_all [inIntChain, productKind]
  | _ => simp_all [inIntChain, productKind]

/-- The positional half of every tuple rule: each position the upper tuple lists resolves in the
lower one, below it. -/
theorem positions_edge {ts bs : List Ty} (hlen : bs.length ≤ ts.length)
    (hget : ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 → StructurallyBelow T t0 t1) :
    ∀ (i : Nat) t, bs[i]? = some t → ∃ s, ts[i]? = some s ∧ StructurallyBelow T s t := by
  intro i t hk
  have hi : i < bs.length := by
    rcases Nat.lt_or_ge i bs.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hk
      cases hk
  obtain ⟨s, hs⟩ : ∃ s, ts[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlen)⟩
  exact ⟨s, hs, hget i s t hs hk⟩

/-- A structural product edge, inverted: with neither operand refined and one of them a product,
both are, at the same spelling, every field the upper type demands resolves below it in the lower
one, and the closure half holds. One statement for every product rule and for either operand being
the known one, since whether the product under discussion is the lower or the upper type depends on
the bound's side. -/
theorem product_edge {x y : Ty} (h : StructurallyBelow T x y) (hx : x.isRefined = false)
    (hy : y.isRefined = false)
    (hprod : (productKind x).isSome = true ∨ (productKind y).isSome = true) :
    ∃ k, productKind x = some k ∧ productKind y = some k ∧
      (∀ key t, productAt y key = some t → ∃ s, productAt x key = some s ∧
        StructurallyBelow T s t) ∧
      ClosedBelow x y := by
  cases h with
  | tuple hlen hget =>
    rename_i ts bs
    refine ⟨.positional, rfl, rfl, ?_, fun _ => ⟨rfl, ?_⟩⟩
    · rintro (i | n) t hk
      · exact positions_edge (Nat.le_of_eq hlen.symm) hget i t hk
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
  | tupleOpen hlen hget =>
    refine ⟨.positional, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · exact positions_edge hlen hget i t hk
    · simp [productAt] at hk
  | openTuple hlen hget =>
    refine ⟨.positional, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · exact positions_edge hlen hget i t hk
    · simp [productAt] at hk
  | record hpres hpay =>
    refine ⟨.named, rfl, rfl, ?_, fun hc => by simp [productClosed] at hc⟩
    rintro (i | n) t hk
    · simp [productAt] at hk
    · simp only [productAt] at hk ⊢
      have hmem := mem_of_lookup hk
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres n t hmem)
      exact ⟨s, by rw [← lookupBy_eq_lookup]; exact hs, hpay n s t hmem hs⟩
  | refinedL => simp [Ty.isRefined] at hx
  | refinedR => simp [Ty.isRefined] at hy
  | chain ha hb =>
    rcases hprod with hp | hp
    · rw [productKind_of_inIntChain ha] at hp
      cases hp
    · rw [productKind_of_inIntChain hb] at hp
      cases hp
  | _ => rcases hprod with hp | hp <;> simp [productKind] at hp

/-- Construction: matching spellings, a field of the lower type below every field the upper one
demands, and the closure half. `Ty.WellFormed` supplies the unique keys the record rule's
membership premise needs. -/
theorem product_of {x y : Ty} {k : KeyKind} (hx : productKind x = some k)
    (hy : productKind y = some k)
    (hndy : ∀ gs : List (String × Ty), y = .record gs → (gs.map (·.1)).Nodup)
    (hfields : ∀ k t, productAt y k = some t → ∃ s, productAt x k = some s ∧
      StructurallyBelow T s t)
    (hcl : ClosedBelow x y) :
    StructurallyBelow T x y := by
  cases k
  · -- The positional fields give the upper tuple's positions in the lower one.
    have hpos : ∀ {ts bs : List Ty},
        (∀ (i : Nat) (t : Ty), bs[i]? = some t → ∃ s, ts[i]? = some s ∧
          StructurallyBelow T s t) →
        bs.length ≤ ts.length ∧
          ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 → StructurallyBelow T t0 t1 := by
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
    obtain ⟨ts, rfl | rfl⟩ := productKind_positional hx <;>
      obtain ⟨bs, rfl | rfl⟩ := productKind_positional hy <;>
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
      exact .tuple (by omega) hget
    · exact .tupleOpen hlen hget
    · simp [ClosedBelow, productClosed] at hcl
    · exact .openTuple hlen hget
  · obtain ⟨fs, rfl⟩ := productKind_named hx
    obtain ⟨gs, rfl⟩ := productKind_named hy
    have hnd : (gs.map (·.1)).Nodup := hndy gs rfl
    have hstep : ∀ n t1, (n, t1) ∈ gs → ∃ s, lookupBy fs n = some s ∧ StructurallyBelow T s t1 := by
      intro n t1 hmem
      obtain ⟨s, hs, hsub⟩ := hfields (.name n) t1 (by
        rw [productAt, ← lookupBy_eq_lookup]
        exact lookupBy_of_mem_nodup hnd hmem)
      rw [productAt] at hs
      exact ⟨s, by rw [lookupBy_eq_lookup]; exact hs, hsub⟩
    exact .record (fun n t1 hmem => by obtain ⟨s, hs, -⟩ := hstep n t1 hmem; simp [hs])
      (fun n t0 t1 hmem hlk => by
        obtain ⟨s, hs, hsub⟩ := hstep n t1 hmem
        rw [hlk] at hs
        cases hs
        exact hsub)

/-! ## Variants, read through the view

The dual reading: a variant's tags run with the edge rather than against it, so the quantifier is
over the lower type's tags and the upper type is the one that must resolve them. Each payload is
related in its own frame, structurally and semantically: `Subtyping`. -/

def isVariant : Ty → Bool
  | .variant _ => true
  | _ => false

theorem isVariant_ex : ∀ {x : Ty}, isVariant x = true → ∃ tags, x = .variant tags
  | .variant tags, _ => ⟨tags, rfl⟩
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h
  | .tuple _, h | .openTuple _, h | .record _, h | .refined .., h => by simp [isVariant] at h

theorem isVariant_of_inIntChain {x : Ty} (h : inIntChain x = true) : isVariant x = false := by
  cases x with
  | base b => cases b <;> simp_all [inIntChain, isVariant]
  | _ => simp_all [inIntChain, isVariant]

/-- A structural variant edge, inverted: with neither operand refined and one of them a variant,
both are, and every tag the lower type may produce the upper one accepts, with the payloads related
in their own frame. -/
theorem variant_edge {x y : Ty} (h : StructurallyBelow T x y) (hx : x.isRefined = false)
    (hy : y.isRefined = false) (hvar : isVariant x = true ∨ isVariant y = true) :
    isVariant x = true ∧ isVariant y = true ∧
      ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T s t := by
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
  | _ => rcases hvar with hv | hv <;> simp [isVariant] at hv

/-- Construction: a variant whose every tag the other accepts above it. `Ty.WellFormed`
supplies the unique tags the rule's membership premise needs, on the lower type this time. -/
theorem variant_of {x y : Ty} (hx : isVariant x = true) (hy : isVariant y = true)
    (hndx : ∀ tags : List (FieldKey × Ty), x = .variant tags → (tags.map (·.1)).Nodup)
    (htags : ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T s t) :
      StructurallyBelow T x y := by
  obtain ⟨tx, rfl⟩ := isVariant_ex hx
  obtain ⟨ty, rfl⟩ := isVariant_ex hy
  have hnd : (tx.map (·.1)).Nodup := hndx tx rfl
  have hstep : ∀ k s, (k, s) ∈ tx → ∃ t, lookupBy ty k = some t ∧ Subtyping T s t := by
    intro k s hmem
    obtain ⟨t, ht, hsub⟩ := htags k s (by
      rw [variantAt, ← lookupBy_eq_lookup]
      exact lookupBy_of_mem_nodup hnd hmem)
    rw [variantAt] at ht
    exact ⟨t, by rw [lookupBy_eq_lookup]; exact ht, hsub⟩
  have hpay : ∀ k s t, (k, s) ∈ tx → lookupBy ty k = some t → Subtyping T s t := by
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
the codomains run with it, each in its own frame. -/
theorem fn_edge {x y : Ty} (h : StructurallyBelow T x y) (hx : x.isRefined = false)
    (hy : y.isRefined = false) (hfn : isFn x = true ∨ isFn y = true) :
    ∃ n0 n1 k d0 c0 d1 c1, x = .fn n0 k d0 c0 ∧ y = .fn n1 k d1 c1 ∧
      Subtyping T d1 d0 ∧ (k = .data → Subtyping T d0 d1) ∧ Subtyping T c0 c1 := by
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
  | _ => rcases hfn with hf | hf <;> simp [isFn] at hf

/-- Construction: the same edge, assembled. -/
theorem fn_of {n0 n1 : Option String} {k : FunKind} {d0 c0 d1 c1 : Ty}
    (hdom : Subtyping T d1 d0) (hinv : k = .data → Subtyping T d0 d1) (hcod : Subtyping T c0 c1) :
    StructurallyBelow T (.fn n0 k d0 c0) (.fn n1 k d1 c1) := by
  cases k
  · exact .fnCompute trivial (by simp) hdom.1 hdom.2 hcod.1 hcod.2
  · exact .fnData hdom.1 hdom.2 (hinv rfl).1 (hinv rfl).2 hcod.1 hcod.2

/-! ## The merged maps keep their keys unique

`coalesce` materializes every entry of a keyed slot and `Subtyping`'s two keyed rules read the first
binding for a key, so a duplicate is observable in the type. The merge introduces none: an
intersection is a sublist of the left map's keys, and a
union is the left map's keys followed by the keys only the right map has. -/

theorem intersectMap_keys_sublist (pol : Bool) :
    ∀ (m1 m2 : List (FieldKey × CompactTy)),
      ((intersectMap pol m1 m2).map Prod.fst).Sublist (m1.map Prod.fst)
  | [], m2 => by rw [intersectMap]; simp
  | (k, v) :: rest, m2 => by
    rw [intersectMap]
    rcases h : m2.lookup k with _ | w
    · exact (intersectMap_keys_sublist pol rest m2).cons _
    · exact (intersectMap_keys_sublist pol rest m2).cons_cons _

theorem unionMapGo_keys (pol : Bool) :
    ∀ (m1 m2 : List (FieldKey × CompactTy)),
      (unionMapGo pol m1 m2).map Prod.fst = m1.map Prod.fst
  | [], m2 => by rw [unionMapGo]
  | (k, v) :: rest, m2 => by
    rw [unionMapGo]
    simpa using unionMapGo_keys pol rest m2

theorem nodupKeys_intersectMap {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)}
    (h : nodupKeys (m1.map Prod.fst) = true) :
    nodupKeys ((intersectMap pol m1 m2).map Prod.fst) = true :=
  nodupKeys_iff.mpr ((nodupKeys_iff.mp h).sublist (intersectMap_keys_sublist pol m1 m2))

theorem nodupKeys_unionMap {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)}
    (h1 : nodupKeys (m1.map Prod.fst) = true) (h2 : nodupKeys (m2.map Prod.fst) = true) :
    nodupKeys ((unionMapGo pol m1 m2 ++ m2.filter
      (fun kw => (m1.lookup kw.1).isNone)).map Prod.fst) = true := by
  refine nodupKeys_iff.mpr ?_
  rw [List.map_append, unionMapGo_keys]
  refine List.nodup_append.mpr ⟨nodupKeys_iff.mp h1,
    (nodupKeys_iff.mp h2).sublist (List.Sublist.map _ List.filter_sublist), ?_⟩
  rintro k hk1 k' hk2 rfl
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp hk2
  have hnone := (List.mem_filter.mp hmem).2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk1)
  simp [hv] at hnone

/-! ## What a materialized keyed slot presents

`coalesce` walks a keyed slot's map and materializes each payload, so the type it returns presents
exactly the map's keys carrying exactly those materializations. Stated once against the view, so the
record and variant cases below never touch
the tuple/record split or the association-list representation again. -/

/-- A name-keyed association list resolves no index key. -/
theorem lookup_idx_named_none {i : Nat} : ∀ (names : List String) (ts : List Ty),
    List.lookup (FieldKey.idx i) ((names.map FieldKey.name).zip ts) = none
  | [], _ => by simp
  | _ :: _, [] => by simp
  | n :: ns, _ :: ts => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons,
      show (FieldKey.idx i == FieldKey.name n) = false from rfl]
    exact lookup_idx_named_none ns ts

/-- An index-keyed association list resolves no name key. -/
theorem lookup_name_idx_none {s : String} : ∀ (idxs : List Nat) (ts : List Ty),
    List.lookup (FieldKey.name s) ((idxs.map FieldKey.idx).zip ts) = none
  | [], _ => by simp
  | _ :: _, [] => by simp
  | i :: is, _ :: ts => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons,
      show (FieldKey.name s == FieldKey.idx i) = false from rfl]
    exact lookup_name_idx_none is ts

/-- A key absent from an association list resolves nowhere in it. -/
theorem lookup_eq_none_of_not_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α}
    (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  rcases hl : l.lookup k with _ | v
  · rfl
  · exact absurd (List.mem_map_of_mem (mem_of_lookup hl)) h

theorem nodup_map_idx : ∀ {l : List Nat}, l.Nodup → (l.map FieldKey.idx).Nodup
  | [], _ => by simp
  | i :: is, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_idx h.2⟩
    obtain ⟨j, hj, hij⟩ := List.mem_map.mp hm
    cases hij
    exact h.1 hj

/-- A dense index key list with unique keys and one entry per position holds only
positions — the counting argument the tuple shape rests on. -/
theorem dense_idxs_lt {idxs : List Nat} {n : Nat}
    (hlen : idxs.length = n) (hall : ∀ i, i < n → i ∈ idxs) : ∀ i ∈ idxs, i < n := by
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · exact hlt
  exfalso
  have hsub : ∀ x ∈ ((i :: List.range n).map FieldKey.idx), x ∈ idxs.map FieldKey.idx := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    refine List.mem_map_of_mem ?_
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hi
    · exact hall j (List.mem_range.mp hj')
  have hndc : nodupKeys ((i :: List.range n).map FieldKey.idx) = true :=
    nodupKeys_iff.mpr (nodup_map_idx (List.nodup_cons.mpr
      ⟨fun hm => absurd (List.mem_range.mp hm) (Nat.not_lt.mpr hge), List.nodup_range⟩))
  have hle := nodupKeys_length_le hndc hsub
  simp only [List.length_map, List.length_cons, List.length_range, hlen] at hle
  omega

/-- A zip's left components are a prefix of the left list. -/
theorem zip_fst_sublist {α β} : ∀ (l₁ : List α) (l₂ : List β),
    ((l₁.zip l₂).map Prod.fst).Sublist l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, _ :: ys => by simpa using (zip_fst_sublist xs ys).cons_cons x

/-- The materialized record slot, keyed: the product presents the map's keys, each
carrying its payload's materialization, and takes its spelling from the keys. Its rows' refinements
sit on it beside the slot's (`withRows`). -/
theorem coalesce_record_view (pol : Bool) {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {c : Option (List Predicate)} {wd : Option TupleWidth}
    {ty : Ty} (hnd : nodupKeys (m.map Prod.fst) = true)
    (h : coalesce pol (.mk [] (some (m, L)) none none c wd) = .ok (some ty)) :
    ∃ base, ty = attachRefinements (withRows L base) c ∧ base.isRefined = false ∧ m ≠ [] ∧
      (∀ k ∈ m.map Prod.fst, productKind base = some (keyKind k)) ∧
      (∀ k v, m.lookup k = some v → ∃ t, productAt base k = some t ∧
        coalesce pol v = .ok (some t)) ∧
      (∀ k t, productAt base k = some t → ∃ v, m.lookup k = some v ∧
        coalesce pol v = .ok (some t)) ∧
      (∀ gs : List (String × Ty), base = .record gs → (gs.map (·.1)).Nodup) ∧
      (productKind base = some .positional →
        ((productClosed base = true ∧ wd = some (.exactly m.length)) ∨
          (productClosed base = false ∧ ∃ c', wd = some (.atLeast m.length c'))) ∧
        ∀ i, (productAt base (.idx i)).isSome = true ↔ i < m.length) := by
  obtain ⟨hne, ts, base, rfl, hrel, hshape⟩ := coalesce_record_ok pol h
  -- The whole case rests on one equation: the product resolves a key exactly as
  -- the map-keyed payload list does.
  have hat : ∀ k, productAt base k = ((m.map Prod.fst).zip ts).lookup k ∧
      (∀ k' ∈ m.map Prod.fst, productKind base = some (keyKind k')) ∧
      base.isRefined = false := by
    rcases hshape with ⟨idxs, ts', hi, hb, hof⟩ | ⟨names, hn, rfl⟩
    · obtain ⟨hlen', hget⟩ := byIndex_get hb
      have hkeys := indexKeys_keys hi
      have hinj : ∀ a b : Nat, FieldKey.idx a = FieldKey.idx b → a = b := by
        intro a b hab; cases hab; rfl
      have hilen : idxs.length = m.length := by
        have := congrArg List.length hkeys
        simpa using this.symm
      have hall : ∀ i, i < m.length → i ∈ idxs := by
        intro i hi'
        obtain ⟨z, hz⟩ : ∃ z, ts'[i]? = some z :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact (List.of_mem_zip (mem_of_lookup (hget i z hi' hz))).1
      have hlt := dense_idxs_lt hilen hall
      rcases hof with ⟨-, rfl⟩ | ⟨c', -, rfl⟩ <;>
      refine fun k => ⟨?_, fun k' hk' => ?_, rfl⟩ <;>
      first
      | (cases k with
          | name s =>
            show (none : Option Ty) = _
            rw [hkeys, lookup_name_idx_none]
          | idx i =>
            show ts'[i]? = _
            rw [hkeys, lookup_zip_map_key FieldKey.idx hinj]
            rcases Nat.lt_or_ge i m.length with hi' | hi'
            · obtain ⟨z, hz⟩ : ∃ z, ts'[i]? = some z :=
                ⟨_, List.getElem?_eq_getElem (by omega)⟩
              rw [hz, hget i z hi' hz]
            · rw [List.getElem?_eq_none (by omega),
                lookup_eq_none_of_not_mem (fun hm => by
                  obtain ⟨e, hem, he⟩ := List.mem_map.mp hm
                  have hlti := hlt e.1 (List.of_mem_zip hem).1
                  rw [he] at hlti
                  omega)])
      | (rw [hkeys] at hk'
         obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk'
         rfl)
    · have hkeys := nameKeys_keys hn
      refine fun k => ⟨?_, fun k' hk' => ?_, rfl⟩
      · cases k with
        | idx i =>
          show (none : Option Ty) = _
          rw [hkeys, lookup_idx_named_none]
        | name s =>
          show List.lookup s (names.zip ts) = _
          rw [hkeys, lookup_zip_map_key FieldKey.name (fun a b hab => by cases hab; rfl)]
      · rw [hkeys] at hk'
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hk'
        rfl
  refine ⟨base, rfl, (hat (.idx 0)).2.2, hne, (hat (.idx 0)).2.1, ?_, ?_, ?_, ?_⟩
  · intro k v hv
    obtain ⟨t, ht, hct⟩ := hrel.lookup hv
    exact ⟨t, by rw [(hat k).1]; exact ht, hct⟩
  · intro k t ht
    rw [(hat k).1] at ht
    exact hrel.lookup' ht
  · rcases hshape with ⟨idxs, ts', hi, hb, hof⟩ | ⟨names, hn, rfl⟩
    · intro gs hgs
      rcases hof with ⟨-, rfl⟩ | ⟨c', -, rfl⟩ <;> cases hgs
    · intro gs hgs
      cases hgs
      have hnames : names.Nodup := by
        have := nodupKeys_iff.mp hnd
        rw [nameKeys_keys hn] at this
        exact List.Pairwise.of_map FieldKey.name (fun a b hne heq => hne (by rw [heq])) this
      exact hnames.sublist (zip_fst_sublist names ts)
  · intro hpos
    rcases hshape with ⟨idxs, ts', hi, hb, hof⟩ | ⟨names, hn, rfl⟩
    · obtain ⟨hlen', -⟩ := byIndex_get hb
      have hget : ∀ i, (ts'[i]?).isSome = true ↔ i < m.length := by
        intro i
        rw [← hlen']
        constructor
        · intro hs
          rcases Nat.lt_or_ge i ts'.length with hlt | hge
          · exact hlt
          · rw [List.getElem?_eq_none hge] at hs
            cases hs
        · intro hlt
          rw [List.getElem?_eq_getElem hlt]
          rfl
      rcases hof with ⟨hw, rfl⟩ | ⟨c', hw, rfl⟩
      · exact ⟨.inl ⟨rfl, hw⟩, hget⟩
      · exact ⟨.inr ⟨rfl, c', hw⟩, hget⟩
    · simp [productKind] at hpos

/-- The materialized variant slot, keyed. -/
theorem coalesce_variant_view (pol : Bool) {m : List (FieldKey × CompactTy)}
    {c : Option (List Predicate)}
    {ty : Ty} (hnd : nodupKeys (m.map Prod.fst) = true)
    (h : coalesce pol (.mk [] none (some m) none c wd) = .ok (some ty)) :
    ∃ base, ty = attachRefinements base c ∧ base.isRefined = false ∧ isVariant base = true ∧
      (∀ k v, m.lookup k = some v → ∃ t, variantAt base k = some t ∧
        coalesce pol v = .ok (some t)) ∧
      (∀ k t, variantAt base k = some t → ∃ v, m.lookup k = some v ∧
        coalesce pol v = .ok (some t)) ∧
      (∀ tags : List (FieldKey × Ty), base = .variant tags → (tags.map (·.1)).Nodup) := by
  obtain ⟨kvs, rfl, hrel⟩ := coalesce_variant_ok pol h
  refine ⟨.variant kvs, rfl, rfl, rfl, fun k v hv => hrel.lookup hv,
    fun k t ht => hrel.lookup' ht, fun tags htags => ?_⟩
  cases htags
  rw [← hrel.keys] at hnd
  exact nodupKeys_iff.mp hnd

/-! ## The merged position, slot by slot -/

theorem merge_atoms_slot (pol : Bool) (as bs : List Atom) (c₁ c₂ : Option (List Predicate))
    (has : as ≠ []) (hbs : bs ≠ []) :
    merge pol (.mk as none none none c₁ wd₁) (.mk bs none none none c₂ wd₂)
      = .mk (as ++ bs) none none none
        (mergeSlot pol true (widestRank as) c₁ true (widestRank bs) c₂) (mergeWidth pol wd₁ wd₂) := by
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

theorem merge_fn_slot (pol : Bool) (g₁ g₂ : KindMerge × CompactTy × CompactTy)
    (c₁ c₂ : Option (List Predicate)) :
    merge pol (.mk [] none none (some g₁) c₁ wd₁) (.mk [] none none (some g₂) c₂ wd₂)
      = .mk [] none none (some (mergeFun pol g₁ g₂)) (mergeRefinements pol c₁ c₂)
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
      {fa fb : Option (KindMerge × CompactTy × CompactTy)}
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
only which of the two must resolve the other's keys flips — which is the whole difference the
bound's side makes in the keyed cases. A product's fields are related structurally, and a variant's
payloads and a function's domain and codomain in their own frames, by `bounds`. -/

theorem product_sbounds_edge (above : Bool) {P y : Ty} (h : sbounds T above y P)
    (hP : (productKind P).isSome = true) (hnP : P.isRefined = false) (hny : y.isRefined = false) :
    ∃ k, productKind P = some k ∧ productKind y = some k ∧
      (if above then ∀ key t, productAt y key = some t → (productAt P key).isSome = true
        else ∀ key s, productAt P key = some s → (productAt y key).isSome = true) ∧
      (∀ key s t, productAt P key = some s → productAt y key = some t → sbounds T above t s) ∧
      (if above then ClosedBelow P y else ClosedBelow y P) := by
  cases above
  · obtain ⟨k, hky, hkP, hfields, hcl⟩ :=
      product_edge (by simpa [sbounds] using h) hny hnP (Or.inr hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [Bool.false_eq_true, if_false]
      intro key s hs
      obtain ⟨t, ht, -⟩ := hfields key s hs
      simp [ht]
    · intro key s t hs ht
      obtain ⟨t', ht', hsub⟩ := hfields key s hs
      rw [ht] at ht'
      cases ht'
      simpa [sbounds] using hsub
  · obtain ⟨k, hkP, hky, hfields, hcl⟩ :=
      product_edge (by simpa [sbounds] using h) hnP hny (Or.inl hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [if_true]
      intro key t ht
      obtain ⟨s, hs, -⟩ := hfields key t ht
      simp [hs]
    · intro key s t hs ht
      obtain ⟨s', hs', hsub⟩ := hfields key t ht
      rw [hs] at hs'
      cases hs'
      simpa [sbounds] using hsub

theorem product_sbounds_of (above : Bool) {P y : Ty} {k : KeyKind}
    (hP : productKind P = some k) (hy : productKind y = some k)
    (hndP : ∀ gs : List (String × Ty), P = .record gs → (gs.map (·.1)).Nodup)
    (hndy : ∀ gs : List (String × Ty), y = .record gs → (gs.map (·.1)).Nodup)
    (hpres : if above then ∀ key t, productAt y key = some t → (productAt P key).isSome = true
      else ∀ key s, productAt P key = some s → (productAt y key).isSome = true)
    (hpay : ∀ key s t, productAt P key = some s → productAt y key = some t → sbounds T above t s)
    (hcl : if above then ClosedBelow P y else ClosedBelow y P) :
    sbounds T above y P := by
  cases above
  · simp only [Bool.false_eq_true, if_false] at hpres hcl
    simp only [sbounds, Bool.false_eq_true, if_false]
    refine product_of hy hP hndP (fun key s hs => ?_) hcl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hpres key s hs)
    exact ⟨t, ht, by simpa [sbounds] using hpay key s t hs ht⟩
  · simp only [if_true] at hpres hcl
    simp only [sbounds, if_true]
    refine product_of hP hy hndy (fun key t ht => ?_) hcl
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres key t ht)
    exact ⟨s, hs, by simpa [sbounds] using hpay key s t hs ht⟩

theorem variant_sbounds_edge (above : Bool) {P y : Ty} (h : sbounds T above y P)
    (hP : isVariant P = true) (hnP : P.isRefined = false) (hny : y.isRefined = false) :
    isVariant y = true ∧
      (if above then ∀ key s, variantAt P key = some s → (variantAt y key).isSome = true
        else ∀ key t, variantAt y key = some t → (variantAt P key).isSome = true) ∧
      (∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T above t s) := by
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
    (hpay : ∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T above t s) :
    sbounds T above y P := by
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

theorem fn_sbounds_edge (above : Bool) {n0 : Option String} {k : FunKind} {d0 c0 y : Ty}
    (h : sbounds T above y (.fn n0 k d0 c0)) (hny : y.isRefined = false) :
    ∃ n1 du cu, y = .fn n1 k du cu ∧ bounds T (!above) du d0 ∧
      (k = .data → bounds T above du d0) ∧ bounds T above cu c0 := by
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
    (hdom : bounds T (!above) du d0) (hinv : k = .data → bounds T above du d0)
    (hcod : bounds T above cu c0) :
    sbounds T above (.fn n1 k du cu) (.fn n0 k d0 c0) := by
  cases above
  · simp only [sbounds, Bool.false_eq_true, if_false]
    exact fn_of (of_bounds_true hdom) (fun hk => of_bounds_false (hinv hk)) (of_bounds_false hcod)
  · simp only [sbounds, if_true]
    exact fn_of (of_bounds_false hdom) (fun hk => of_bounds_true (hinv hk)) (of_bounds_true hcod)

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

/-- A non-empty map has a key. -/
theorem exists_mem_keys {m : List (FieldKey × CompactTy)} (h : m ≠ []) : ∃ k, k ∈ m.map Prod.fst :=
    by
  rcases m with _ | ⟨⟨k, v⟩, rest⟩
  · exact absurd rfl h
  · exact ⟨k, by simp⟩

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

/-! ## The record case -/

theorem sbounds_record (pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {ca cb : Option (List Predicate)}
    {u ta tb tm : Ty} (Q : Ty → Prop)
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hwu : u.WellFormed)
    (hQ : ∀ k t, productAt u.peel.1 k = some t → Q t)
    (ih : ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty),
      ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      Q t → sbounds T above t tv → sbounds T above t tw → sbounds T above t tvw)
    (ha : coalesce pol (.mk [] (some (ma, La)) none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some (mb, Lb)) none none cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] (some (ma, La)) none none ca wda)
      (.mk [] (some (mb, Lb)) none none cb wdb)) = .ok (some tm))
    (hba : sbounds T above u ta) (hbb : sbounds T above u tb) : sbounds T above u tm := by
  obtain ⟨Pa, rfl, hnra, hnea, hkia, hfwa, hbwa, -, hwva⟩ := coalesce_record_view pol hnda ha
  obtain ⟨Pb, rfl, hnrb, hneb, hkib, hfwb, hbwb, -, hwvb⟩ := coalesce_record_view pol hndb hb
  rw [merge_record_slot, show (if pol then intersectMap pol ma mb
      else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone))
      = mergeKeyed pol pol ma mb from by cases pol <;> rfl] at hm
  have hndM : nodupKeys ((mergeKeyed pol pol ma mb).map Prod.fst) = true := by
    cases pol
    · exact nodupKeys_unionMap hnda hndb
    · exact nodupKeys_intersectMap hnda
  obtain ⟨Pm, rfl, hnrm, hnem, hkim, hfwm, hbwm, hnpm, hwvm⟩ := coalesce_record_view pol hndM hm
  -- The structural part passes over the rows' and the slot's refinements to the bare products.
  rw [sbounds_peel_iff, peel_attach_withRows hnra] at hba
  rw [sbounds_peel_iff, peel_attach_withRows hnrb] at hbb
  rw [sbounds_peel_iff, peel_attach_withRows hnrm]
  -- Both operands' products and `u`'s peel share a spelling, and the merged map's keys come from
  -- the operands, so it shares theirs.
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  have hnu := Ty.peel_fst_not_refined u
  obtain ⟨k0, hk0⟩ := exists_mem_keys hnea
  obtain ⟨ka, hkPa, hkU, hpresa, hpaya, hcla⟩ :=
    product_sbounds_edge above hba (by rw [hkia k0 hk0]; rfl) hnra hnu
  obtain ⟨k1, hk1⟩ := exists_mem_keys hneb
  obtain ⟨kb, hkPb, hkU', hpresb, hpayb, hclb⟩ :=
    product_sbounds_edge above hbb (by rw [hkib k1 hk1]; rfl) hnrb hnu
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
  refine product_sbounds_of above hkPm hkU hnpm (fun gs hgs => by
    rw [hgs] at hwup
    cases hwup with | record hnd _ => exact hnd) ?_ ?_ ?_
  · -- Which of the two must resolve the other's keys, by the bound's side.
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
  · -- The payload, the same on either side.
    intro key sm t hsm ht
    obtain ⟨vw, hvw, hcvw⟩ := hbwm key sm hsm
    refine keyed_payload_rel pol pol (fun s => sbounds T above t s) ?_ hvw hcvw ?_ ?_
    · intro v w tv tw tvw hv hw hcv hcw hcvw' hbv hbw
      exact ih key v w tv tw tvw t hv hw hcv hcw hcvw' (hQ key t ht) hbv hbw
    · intro v hv
      obtain ⟨sa, hsa, hcv⟩ := hfwa key v hv
      exact ⟨sa, hcv, hpaya key sa t hsa ht⟩
    · intro w hw
      obtain ⟨sb, hsb, hcw⟩ := hfwb key w hw
      exact ⟨sb, hcw, hpayb key sb t hsb ht⟩
  · -- The closure half. A closed tuple on the bound's side fixes the width, so it reads the
    -- merged width off the operands' (`TupleWidth.merge_eq_exactly`).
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
      Q t → bounds T above t tv → bounds T above t tw → bounds T above t tvw)
    (ha : coalesce pol (.mk [] none (some ma) none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none (some mb) none cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none (some ma) none ca wda)
      (.mk [] none (some mb) none cb wdb)) = .ok (some tm))
    (hba : sbounds T above u ta) (hbb : sbounds T above u tb) : sbounds T above u tm := by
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
  rw [sbounds_peel_iff, peel_attachRefinements hnra] at hba
  rw [sbounds_peel_iff, peel_attachRefinements hnrb] at hbb
  rw [sbounds_peel_iff, peel_attachRefinements hnrm]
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
    refine keyed_payload_rel (!pol) pol (fun s => bounds T above t s) ?_ hvw hcvw ?_ ?_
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

theorem atomTy_wellFormed (α : Atom) : (atomTy α).WellFormed := by
  cases α <;> constructor

theorem coalesce_atoms_ok (pol : Bool) {as : List Atom} {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk as none none none c wd) = .ok (some ty)) :
    ∃ t, atomShapes pol as = [t] ∧ ty = attachRefinements t c ∧
      t.isRefined = false ∧ t.WellFormed := by
  rw [coalesce_atoms] at h
  rcases he : atomShapes pol as with _ | ⟨t, rest⟩ <;> rw [he] at h
  · cases h
  rcases rest with _ | ⟨_, _⟩
  · cases h
    refine ⟨t, rfl, rfl, ?_⟩
    obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton he
    exact ⟨(atomTy_leaf α).1, atomTy_wellFormed α⟩
  · cases h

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
    (hba : sbounds T above u ta) (hbb : sbounds T above u tb) : sbounds T above u tm := by
  obtain ⟨sa, hea, rfl, hnra, -⟩ := coalesce_atoms_ok pol ha
  obtain ⟨sb, heb, rfl, hnrb, -⟩ := coalesce_atoms_ok pol hb
  rw [merge_atoms_slot (has := hane) (hbs := hbne)] at hm
  obtain ⟨sm, hem, rfl, hnrm, -⟩ := coalesce_atoms_ok pol hm
  rw [sbounds_peel_iff, peel_attachRefinements hnra] at hba
  rw [sbounds_peel_iff, peel_attachRefinements hnrb] at hbb
  rw [sbounds_peel_iff, peel_attachRefinements hnrm]
  rcases merged_atom pol hea heb hem with rfl | rfl
  · exact hba
  · exact hbb

/-! ## The function case

The domains merge at the flipped polarity and on the flipped side, since a function's domain runs
against the edge, and a `data` domain is invariant, so it needs the bound carried both ways. Each of
a function's domain and codomain is a frame of its own, related by `bounds`. -/

/-- A conflicted slot has no type, so a pair of concrete kinds that disagree never
reaches the comparison. -/
theorem coalesce_fun_conflict (pol : Bool) {ds cod : CompactTy}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some (.conflict, ds, cod)) c wd) = .ok (some ty)) :
    False := by
  rcases hf : funShapes pol (.mk [] none none (some (KindMerge.conflict, ds, cod)) c wd) with e | x <;>
    rw [coalesce_fun_only, hf] at h
  · cases h
  rw [funShapes] at hf
  rcases hc : coalesce pol cod with e | oc <;>
    simp [hc, Bind.bind, Except.bind] at hf

theorem mergeFun_same (pol : Bool) {kf : KindMerge} (d₁ d₂ cod₁ cod₂ : CompactTy) :
    mergeFun pol (kf, d₁, cod₁) (kf, d₂, cod₂)
      = (kf, merge (!pol) d₁ d₂, merge pol cod₁ cod₂) := by
  rw [mergeFun, joinKind_idem]

/-- The `FunKind` a resolved kind slot materializes at, which
`coalesce_compact_go` writes as a literal at each of its arms. -/
def funKindOf : KindMerge → FunKind
  | .data => .data
  | _ => .compute

/-- A function slot of a resolved kind materializes its domain, at the flipped polarity, and its
codomain. -/
theorem coalesce_fun_resolved (pol : Bool) {k : KindMerge} (hk : k = .data ∨ k = .compute)
    {d cod : CompactTy} {c : Option (List Predicate)} {t : Ty}
    (ht : coalesce pol (.mk [] none none (some (k, d, cod)) c wdc) = .ok (some t)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      t = attachRefinements (.fn none (funKindOf k) dt ct) c := by
  rcases hk with rfl | rfl
  · exact coalesce_fun_data_ok pol ht
  · exact coalesce_fun_compute_ok pol ht

theorem sbounds_fun (pol above : Bool) {k₁ k₂ : KindMerge} {d₁ d₂ cod₁ cod₂ : CompactTy}
    {ca cb : Option (List Predicate)} {u ta tb tm : Ty} (Q : Ty → Prop)
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hQ : ∀ n1 k du cu, u.peel.1 = .fn n1 k du cu → Q du ∧ Q cu)
    (ihd : ∀ (above' : Bool) (tx ty' tz t : Ty),
      coalesce (!pol) d₁ = .ok (some tx) → coalesce (!pol) d₂ = .ok (some ty') →
      coalesce (!pol) (merge (!pol) d₁ d₂) = .ok (some tz) →
      Q t → bounds T above' t tx → bounds T above' t ty' → bounds T above' t tz)
    (ihc : ∀ (tx ty' tz t : Ty),
      coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
      coalesce pol (merge pol cod₁ cod₂) = .ok (some tz) →
      Q t → bounds T above t tx → bounds T above t ty' → bounds T above t tz)
    (ha : coalesce pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda)
      (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb)) = .ok (some tm))
    (hba : sbounds T above u ta) (hbb : sbounds T above u tb) : sbounds T above u tm := by
  rw [merge_fn_slot] at hm
  -- Concrete kinds that disagree join to `conflict`, which has no type.
  have hkk : k₁ = k₂ := by
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> try rfl
    all_goals (exfalso; rw [mergeFun] at hm; exact coalesce_fun_conflict pol hm)
  subst hkk
  rw [mergeFun_same pol] at hm
  obtain ⟨D₁, C₁, hd₁, hc₁, rfl⟩ := coalesce_fun_resolved pol hk₁ ha
  obtain ⟨D₂, C₂, hd₂, hc₂, rfl⟩ := coalesce_fun_resolved pol hk₁ hb
  obtain ⟨Dm, Cm, hDm, hCm, rfl⟩ := coalesce_fun_resolved pol hk₁ hm
  have hnf : ∀ n k d c, (Ty.fn n k d c).isRefined = false := fun _ _ _ _ => rfl
  rw [sbounds_peel_iff, peel_attachRefinements (hnf _ _ _ _)] at hba hbb ⊢
  have hnu := Ty.peel_fst_not_refined u
  obtain ⟨n1, Du, Cu, hueq, hdoma, hinva, hcoda⟩ := fn_sbounds_edge above hba hnu
  obtain ⟨n1', Du', Cu', hueq', hdomb, hinvb, hcodb⟩ := fn_sbounds_edge above hbb hnu
  rw [hueq] at hueq'
  cases hueq'
  obtain ⟨hQd, hQc⟩ := hQ n1 _ Du Cu hueq
  rw [hueq]
  refine fn_sbounds_of above ?_ ?_ (ihc C₁ C₂ Cm Cu hc₁ hc₂ hCm hQc hcoda hcodb)
  · exact ihd (!above) D₁ D₂ Dm Du hd₁ hd₂ hDm hQd hdoma hdomb
  · intro hkd
    exact ihd above D₁ D₂ Dm Du hd₁ hd₂ hDm hQd (hinva hkd) (hinvb hkd)

/-! ## The merge of two materializing operands is well-formed

The semantic part of a bound off the diagonal reads the merge's own bound (`coalesce_within`),
which asks the merge to be `wellFormed`. It is wherever it materializes: the merge introduces no
duplicate key, keeps a row on each side, and a conflicted function kind does not materialize. -/

/-- A position with content carries a refinement slot; `wellFormed` says so, and every
case reads the slot as a set. -/
theorem wellFormed_refs {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × CompactTy × CompactTy)} {c : Option (List Predicate)}
    (hw : wellFormed (.mk as r v f c wd) = true)
    (hcontent : as ≠ [] ∨ r ≠ none ∨ v ≠ none ∨ f ≠ none) : ∃ ps, c = some ps := by
  rcases c with _ | ps
  · exfalso
    rw [wellFormed.eq_def] at hw
    simp only [Bool.and_eq_true] at hw
    rcases hcontent with h | h | h | h <;> simp_all
  · exact ⟨ps, rfl⟩

theorem wellFormed_record_parts {as : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × CompactTy × CompactTy)} {c : Option (List Predicate)}
    (h : wellFormed (.mk as (some (m, L)) v f c wd) = true) :
    wellFormedKeys m (m.map Prod.fst) = true ∧ nodupKeys (m.map Prod.fst) = true ∧ L ≠ [] ∧
      ∀ r ∈ L, ∀ q ∈ r, q.readsOnly (mapHasPath m) = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, fun hL => ?_, h.1.1.1.2.2⟩
  have := h.1.1.1.2.1
  simp [hL] at this

theorem wellFormed_variant_parts {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {m : List (FieldKey × CompactTy)} {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} (h : wellFormed (.mk as r (some m) f c wd) = true) :
    wellFormedKeys m (m.map Prod.fst) = true ∧ nodupKeys (m.map Prod.fst) = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem wellFormed_fn_parts {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))} {k : KindMerge} {d cod : CompactTy}
    {c : Option (List Predicate)} (h : wellFormed (.mk as r v (some (k, d, cod)) c wd) = true) :
    k ≠ .conflict ∧ wellFormed d = true ∧ wellFormed cod = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hk, hd⟩, hc⟩ := h.1.2
  exact ⟨by simpa using hk, hd, hc⟩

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

theorem wellFormed_fn_of {k : KindMerge} {d cod : CompactTy} {ps : List Predicate}
    (hk : k ≠ .conflict) (hd : wellFormed d = true) (hc : wellFormed cod = true) :
    wellFormed (.mk [] none none (some (k, d, cod)) (some ps) wd) = true := by
  rw [wellFormed.eq_def]
  simp [hk, hd, hc]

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

/-- A function slot of any kind but `conflict` that materializes materializes its domain, at the
flipped polarity, and its codomain. -/
theorem coalesce_fun_frames (pol : Bool) {k : KindMerge} (hk : k ≠ .conflict)
    {d cod : CompactTy} {c : Option (List Predicate)} {t : Ty}
    (ht : coalesce pol (.mk [] none none (some (k, d, cod)) c wdc) = .ok (some t)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) := by
  cases k with
  | data =>
    obtain ⟨dt, ct, hd, hc, -⟩ := coalesce_fun_data_ok pol ht
    exact ⟨dt, ct, hd, hc⟩
  | compute =>
    obtain ⟨dt, ct, hd, hc, -⟩ := coalesce_fun_compute_ok pol ht
    exact ⟨dt, ct, hd, hc⟩
  | unknown =>
    obtain ⟨dt, ct, hd, hc, -⟩ := coalesce_fun_unknown_ok pol ht
    exact ⟨dt, ct, hd, hc⟩
  | conflict => exact absurd rfl hk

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
    sizeOf a + sizeOf b < n → wellFormed a = true → wellFormed b = true →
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
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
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
      have := lookup_sizeOf hv
      have := lookup_sizeOf hw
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
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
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
      have := lookup_sizeOf hv
      have := lookup_sizeOf hw
      exact ih pol v w (by omega) (wfKeys_iff.mp hwka k (mem_keys_of_lookup hv) v hv)
        (wfKeys_iff.mp hwkb k (mem_keys_of_lookup hw) w hw) sa sb sm hcv hcw hcvw
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / function
    · obtain ⟨k₁, d₁, c₁⟩ := ga
      obtain ⟨k₂, d₂, c₂⟩ := gb
      obtain ⟨hk₁, hwd₁, hwc₁⟩ := wellFormed_fn_parts hwa
      obtain ⟨hk₂, hwd₂, hwc₂⟩ := wellFormed_fn_parts hwb
      obtain ⟨p, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inr (by simp))))
      obtain ⟨q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inr (by simp))))
      rw [merge_fn_slot, mergeFun] at hm ⊢
      have hkm : joinKind k₁ k₂ ≠ .conflict := by
        intro h
        rw [h] at hm
        exact coalesce_fun_conflict pol hm
      obtain ⟨D₁, C₁, hd₁, hc₁⟩ := coalesce_fun_frames pol hk₁ ha
      obtain ⟨D₂, C₂, hd₂, hc₂⟩ := coalesce_fun_frames pol hk₂ hb
      obtain ⟨Dm, Cm, hDm, hCm⟩ := coalesce_fun_frames pol hkm hm
      exact wellFormed_fn_of hkm
        (ih (!pol) d₁ d₂ (by simp at hfuel; omega) hwd₁ hwd₂ D₁ D₂ Dm hd₁ hd₂ hDm)
        (ih pol c₁ c₂ (by simp at hfuel; omega) hwc₁ hwc₂ C₁ C₂ Cm hc₁ hc₂ hCm)

/-! ## The semantic part

`sbounds` is the part of a bound no theory reads. The rest reads the values of each type at the
root, through every path of its product tree (`Theory.Within`), and there the merge's leastness is
a property of the theory and of what the merge keeps, not of the shapes.

At a positive merge, a value of the join must be one of a bound `u` above both operands. A product
join keeps each side's rows, so where the rows are faithful and the join keeps every field, a value
of the join is a value of one operand. Where the join drops a field, a value of the join is one of
an operand only after the dropped field is given a value that operand allows, which a theory need
not offer (`docs/chl-spec.md`, "Dropping a field drops what reads it"). So the semantic part is
stated against `JoinCovers`: every value of the join reads, at the join's own paths, as some value
of an operand. `u` has fewer paths than the join, and reads only its own (`ReadsOwnPaths`), so it
reads both values alike.

At a negative merge, a value of both operands must be one of the meet: `MeetExact`. Off the
diagonal, the merge bounds an operand in the merge's own order (`coalesce_within`), and the bound
composes with it. -/

/-- A point is a value of `t`: in its leaves, and satisfying its lifted refinements. -/
def Holds (T : Theory) (p : T.Point) (t : Ty) : Prop :=
  T.inBase p t ∧ Predicate.allHold (T.atom p) (t.liftedRefinements []) = true

/-- Two points read alike at the paths `keep` holds: the same truth for every atom reading only
those paths, and at each of them the same primitive bases and the same integer. -/
def AgreeOn (T : Theory) (keep : Path → Bool) (p p' : T.Point) : Prop :=
  (∀ a : Predicate, a.readsOnly keep = true → T.atom p a = T.atom p' a) ∧
    ∀ π, keep π = true → (∀ b, T.prim p π b ↔ T.prim p' π b) ∧ T.num p π = T.num p' π

/-- Every value of the join `tm` reads, at `tm`'s paths, as some value of `ta` or of `tb`. -/
def JoinCovers (T : Theory) (tm ta tb : Ty) : Prop :=
  ∀ p, Holds T p tm → ∃ p', AgreeOn T tm.hasPath p p' ∧ (Holds T p' ta ∨ Holds T p' tb)

/-- Every value of both `ta` and `tb` is one of the meet `tm`. -/
def MeetExact (T : Theory) (tm ta tb : Ty) : Prop :=
  ∀ p, Holds T p ta → Holds T p tb → Holds T p tm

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
  obtain ⟨hprim, hnum⟩ := hag.2 π hk
  cases l <;> simp [Theory.inLeaf, Theory.below, hprim, hnum]

/-- A value of `u` read as another point that agrees with it at `u`'s paths is a value of `u`, when
`u` reads only its own paths. -/
theorem holds_of_agree {keep : Path → Bool} {u : Ty} {p p' : T.Point} (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hkeep : ∀ σ, u.hasPath σ = true → keep σ = true)
    (hag : AgreeOn T keep p p') (h : Holds T p' u) : Holds T p u := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨σ, hσ, hp⟩ := Ty.hasPath_of_mem_leaves hwu he
    have hk : keep e.1 = true := by rw [hσ]; exact hkeep σ (by simpa using hp)
    exact (inLeaf_congr hag hk e.2).mpr (h.1 e he)
  · have h2 := h.2
    rw [Predicate.allHold_iff] at h2 ⊢
    intro q hq
    rw [Predicate.holds_congr_readsOnly hag.1 q
      (Predicate.readsOnly_mono hkeep (hreads q hq))]
    exact h2 q hq

/-- **The semantic part, at one merge.** Given what the merge holds (`NodeExact`) on the diagonal,
and that the merge bounds an operand in its own order off it, a bound of both operands bounds the
merge. -/
theorem wbounds_of_exact (pol above : Bool) {u ta tb tm : Ty} (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hex : NodeExact T pol ta tb tm) (hs : sbounds T above u tm)
    (hoff : if pol then T.Within ta tm else T.Within tm ta)
    (h1 : wbounds T above u ta) (h2 : wbounds T above u tb) : wbounds T above u tm := by
  unfold wbounds at h1 h2 ⊢
  cases pol <;> cases above <;>
    simp only [NodeExact, sbounds, Bool.false_eq_true, if_true, if_false] at hex hs hoff h1 h2 ⊢
  · -- A meet below which the bound sits: a value of the bound is one of both operands.
    exact fun p hp hl => hex p (h1 p hp hl) (h2 p hp hl)
  · exact hoff.trans h1
  · exact h1.trans hoff
  · -- A join above which the bound sits: a value of the join reads, at its paths, as a value of an
    -- operand, which is one of the bound, and the bound reads only paths the join has.
    intro p hp hl
    obtain ⟨p', hag, hp'⟩ := hex p ⟨hp, hl⟩
    have hu : Holds T p' u := by
      rcases hp' with h | h
      · exact h1 p' h.1 h.2
      · exact h2 p' h.1 h.2
    exact holds_of_agree hwu hreads (Ty.hasPath_of_structurallyBelow hs) hag hu

/-- The merge bounds its left operand in the merge's own order, semantically: `coalesce_within`. -/
theorem within_merge_left (pol : Bool) {a b : CompactTy} {ta tm : Ty}
    (hwa : wellFormed a = true) (hwm : wellFormed (merge pol a b) = true)
    (ha : coalesce pol a = .ok (some ta)) (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then T.Within ta tm else T.Within tm ta := by
  have h := coalesce_within T (sizeOf a + sizeOf (merge pol a b) + 1) pol a (merge pol a b)
    (by omega) hwa hwm (absorbedBy_merge_left pol a b hwa) ta tm ha hm
  cases pol
  · simp only [BoundedBy, Bool.false_eq_true, if_false] at h ⊢
    exact h.2 []
  · simp only [BoundedBy, if_true] at h ⊢
    exact h.2 []

/-! ## Where the merge is exact

`NodeExact` is asked of the merge at its root and at every frame it reaches: each variant payload at
a tag both operands carry and each function domain and codomain, through the fields both operands
carry, since each frame is related by its own `bounds`. A field is not a frame: its values are read
through its product's paths. -/

/-- The frames a merge of `a` and `b` at `pol` reaches, each at the polarity it merges at: a
variant's payloads at a tag both operands carry, a function's domains at the flipped polarity and
its codomains, the frames reached through a field both operands carry, and the frames inside each
of these. -/
inductive Reaches : Bool → CompactTy → CompactTy → Bool → CompactTy → CompactTy → Prop where
  | payload {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {ma mb : List (FieldKey × CompactTy)} {fa fb : Option (KindMerge × CompactTy × CompactTy)}
      {ca cb : Option (List Predicate)} {wda wdb : Option TupleWidth} {k : FieldKey}
      {v w : CompactTy} :
      ma.lookup k = some v → mb.lookup k = some w →
      Reaches pol (.mk as ra (some ma) fa ca wda) (.mk bs rb (some mb) fb cb wdb) pol v w
  | dom {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k₁ k₂ : KindMerge} {d₁ d₂ c₁ c₂ : CompactTy} :
      Reaches pol (.mk as ra va (some (k₁, d₁, c₁)) ca wda)
        (.mk bs rb vb (some (k₂, d₂, c₂)) cb wdb)
        (!pol) d₁ d₂
  | cod {pol : Bool} {as bs : List Atom}
      {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k₁ k₂ : KindMerge} {d₁ d₂ c₁ c₂ : CompactTy} :
      Reaches pol (.mk as ra va (some (k₁, d₁, c₁)) ca wda)
        (.mk bs rb vb (some (k₂, d₂, c₂)) cb wdb)
        pol c₁ c₂
  | field {pol pol' : Bool} {as bs : List Atom} {ma mb : List (FieldKey × CompactTy)}
      {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
      {fa fb : Option (KindMerge × CompactTy × CompactTy)} {ca cb : Option (List Predicate)}
      {wda wdb : Option TupleWidth} {k : FieldKey} {v w a' b' : CompactTy} :
      ma.lookup k = some v → mb.lookup k = some w → Reaches pol v w pol' a' b' →
      Reaches pol (.mk as (some (ma, La)) va fa ca wda) (.mk bs (some (mb, Lb)) vb fb cb wdb)
        pol' a' b'
  | trans {pol pol₁ pol' : Bool} {a b a₁ b₁ a' b' : CompactTy} :
      Reaches pol a b pol₁ a₁ b₁ → Reaches pol₁ a₁ b₁ pol' a' b' → Reaches pol a b pol' a' b'

/-- The merge of `a` and `b` at `pol` is exact at its own root. -/
def ExactAt (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ ta tb tm, coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
    coalesce pol (merge pol a b) = .ok (some tm) → NodeExact T pol ta tb tm

/-- The merge is exact at every frame it reaches. -/
def FramesExact (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ∀ pol' a' b', Reaches pol a b pol' a' b' → ExactAt T pol' a' b'

/-- The merge is exact at its root and at every frame it reaches. -/
def MergeExact (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  ExactAt T pol a b ∧ FramesExact T pol a b

theorem FramesExact.field {pol : Bool} {as bs : List Atom} {ma mb : List (FieldKey × CompactTy)}
    {La Lb : List (List Predicate)} {va vb : Option (List (FieldKey × CompactTy))}
    {fa fb : Option (KindMerge × CompactTy × CompactTy)} {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k : FieldKey} {v w : CompactTy}
    (h : FramesExact T pol (.mk as (some (ma, La)) va fa ca wda)
      (.mk bs (some (mb, Lb)) vb fb cb wdb))
    (hv : ma.lookup k = some v) (hw : mb.lookup k = some w) : FramesExact T pol v w :=
  fun _ _ _ hr => h _ _ _ (.field hv hw hr)

theorem FramesExact.payload {pol : Bool} {as bs : List Atom}
    {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {ma mb : List (FieldKey × CompactTy)} {fa fb : Option (KindMerge × CompactTy × CompactTy)}
    {ca cb : Option (List Predicate)} {wda wdb : Option TupleWidth} {k : FieldKey}
    {v w : CompactTy}
    (h : FramesExact T pol (.mk as ra (some ma) fa ca wda) (.mk bs rb (some mb) fb cb wdb))
    (hv : ma.lookup k = some v) (hw : mb.lookup k = some w) : MergeExact T pol v w :=
  ⟨h _ _ _ (.payload hv hw), fun _ _ _ hr => h _ _ _ (.trans (.payload hv hw) hr)⟩

theorem FramesExact.dom {pol : Bool} {as bs : List Atom}
    {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k₁ k₂ : KindMerge} {d₁ d₂ c₁ c₂ : CompactTy}
    (h : FramesExact T pol (.mk as ra va (some (k₁, d₁, c₁)) ca wda)
      (.mk bs rb vb (some (k₂, d₂, c₂)) cb wdb)) : MergeExact T (!pol) d₁ d₂ :=
  ⟨h _ _ _ .dom, fun _ _ _ hr => h _ _ _ (.trans .dom hr)⟩

theorem FramesExact.cod {pol : Bool} {as bs : List Atom}
    {ra rb : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {va vb : Option (List (FieldKey × CompactTy))} {ca cb : Option (List Predicate)}
    {wda wdb : Option TupleWidth} {k₁ k₂ : KindMerge} {d₁ d₂ c₁ c₂ : CompactTy}
    (h : FramesExact T pol (.mk as ra va (some (k₁, d₁, c₁)) ca wda)
      (.mk bs rb vb (some (k₂, d₂, c₂)) cb wdb)) : MergeExact T pol c₁ c₂ :=
  ⟨h _ _ _ .cod, fun _ _ _ hr => h _ _ _ (.trans .cod hr)⟩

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

Fuel on the summed size, as `coalesce_monotone`. `coalesce_shape` pins each materializing operand to
one of the atom, record, variant, and function shapes, and what refutes a mismatched pairing is the
merge: it leaves both slots populated and `combine` refuses two contributions, so twelve of the
sixteen cases close on `merge_shape_agrees`.

The induction carries the structural part. A product's fields are related structurally and so
recurse in it. A variant's payloads and a function's domain and codomain are frames, related by a
whole `bounds`: the structural part from the induction, and the semantic part from what the merge
holds there (`wbounds_of_exact`). -/

/-- The semantic part, at a frame: `wbounds_of_exact`, with the merge's bound read through
`coalesce_within`, which needs the merge `wellFormed` (`wellFormed_merge`). -/
theorem wbounds_merge (pol above : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hwa : wellFormed a = true) (hwb : wellFormed b = true) (hwu : u.WellFormed)
    (hreads : ReadsOwnPaths u) (hex : ExactAt T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm)) (hs : sbounds T above u tm)
    (h1 : wbounds T above u ta) (h2 : wbounds T above u tb) : wbounds T above u tm := by
  have hwm := wellFormed_merge (sizeOf a + sizeOf b + 1) pol a b (by omega) hwa hwb ta tb tm
    ha hb hm
  exact wbounds_of_exact pol above hwu hreads (hex ta tb tm ha hb hm) hs
    (within_merge_left pol hwa hwm ha hm) h1 h2

theorem sbounds_merge : ∀ (n : Nat) (pol above : Bool) (a b : CompactTy) (u : Ty),
    sizeOf a + sizeOf b < n → concrete a = true → concrete b = true → u.WellFormed →
    FramesReadOwnPaths u → FramesExact T pol a b →
    ∀ (ta tb tm : Ty),
      coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
      coalesce pol (merge pol a b) = .ok (some tm) →
      sbounds T above u ta → sbounds T above u tb → sbounds T above u tm := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol above a b u hfuel hga hgb hwu hfu hfx ta tb tm ha hb hm hba hbb
    -- A frame below: its whole bound, the structural part by the induction.
    have hfull : ∀ (pol' above' : Bool) (a' b' : CompactTy) (t : Ty),
        sizeOf a' + sizeOf b' < n → concrete a' = true → concrete b' = true → t.WellFormed →
        OwnReads t → MergeExact T pol' a' b' →
        ∀ (tx ty' tz : Ty),
          coalesce pol' a' = .ok (some tx) → coalesce pol' b' = .ok (some ty') →
          coalesce pol' (merge pol' a' b') = .ok (some tz) →
          bounds T above' t tx → bounds T above' t ty' → bounds T above' t tz := by
      intro pol' above' a' b' t hsz hga' hgb' hwt hot hex' tx ty' tz hx hy hz h1 h2
      rw [bounds_iff] at h1 h2 ⊢
      have hs := ih pol' above' a' b' t hsz hga' hgb' hwt hot.2 hex'.2 tx ty' tz hx hy hz h1.1 h2.1
      have hwa' : wellFormed a' = true := by
        simp only [concrete, Bool.and_eq_true] at hga'
        exact hga'.1
      have hwb' : wellFormed b' = true := by
        simp only [concrete, Bool.and_eq_true] at hgb'
        exact hgb'.1
      exact ⟨hs, wbounds_merge pol' above' hwa' hwb' hwt hot.1 hex'.1 hx hy hz hs h1.2 h2.2⟩
    -- `concrete`, projected onto a keyed payload.
    have hconc : ∀ (m : List (FieldKey × CompactTy)) (k : FieldKey) (v : CompactTy),
        wellFormedKeys m (m.map Prod.fst) = true → kindResolvedKeys m (m.map Prod.fst) = true →
        m.lookup k = some v → concrete v = true := by
      intro m k v hw hk hv
      simp only [concrete, Bool.and_eq_true]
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
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨-, hnda, -⟩ := wellFormed_record_parts hga.1
      obtain ⟨-, hndb, -⟩ := wellFormed_record_parts hgb.1
      refine sbounds_record pol above (fun t => t.WellFormed ∧ FramesReadOwnPaths t) hnda hndb hwu
        (fun k t ht => ⟨productAt_wellFormed hwup ht, hfup.of_productAt ht⟩)
        (fun k v w tv tw tvw t hv hw hcv hcw hcvw hQ hbv hbw => ?_) ha hb hm hba hbb
      have := lookup_sizeOf hv
      have := lookup_sizeOf hw
      exact ih pol above v w t (by omega) (hconc ma k v hwka hkka hv) (hconc mb k w hwkb hkkb hw)
        hQ.1 hQ.2 (hfx.field hv hw) tv tw tvw hcv hcw hcvw hbv hbw
    -- record / variant, function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / atoms, record
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / variant: the payloads are frames.
    · obtain ⟨hwka, hkka⟩ := concrete_variant_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_variant_keys hgb
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨-, hnda⟩ := wellFormed_variant_parts hga.1
      obtain ⟨-, hndb⟩ := wellFormed_variant_parts hgb.1
      refine sbounds_variant pol above (fun t => t.WellFormed ∧ OwnReads t) hnda hndb hwu
        (fun k t ht => ⟨variantAt_wellFormed hwup ht, hfup.of_variantAt ht⟩)
        (fun k v w tv tw tvw t hv hw hcv hcw hcvw hQ hbv hbw => ?_) ha hb hm hba hbb
      have := lookup_sizeOf hv
      have := lookup_sizeOf hw
      exact hfull pol above v w t (by omega) (hconc ma k v hwka hkka hv)
        (hconc mb k w hwkb hkkb hw) hQ.1 hQ.2 (hfx.payload hv hw) tv tw tvw hcv hcw hcvw hbv hbw
    -- variant / function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / atoms, record, variant
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / function: the domain and codomain are frames.
    · obtain ⟨k₁, d₁, cod₁⟩ := ga
      obtain ⟨k₂, d₂, cod₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      refine sbounds_fun pol above (fun t => t.WellFormed ∧ OwnReads t) hk₁ hk₂
        (fun n1 k du cu hu => by
          rw [hu] at hwup hfup
          obtain ⟨hod, hoc⟩ := hfup.fn_frames
          exact ⟨⟨hwup.fn_domain, hod⟩, ⟨hwup.fn_codomain, hoc⟩⟩)
        (fun above' tx ty' tz t h1 h2 h3 hQ hb1 hb2 =>
          hfull (!pol) above' d₁ d₂ t (by simp at hfuel; omega) hgd₁ hgd₂ hQ.1 hQ.2 hfx.dom
            tx ty' tz h1 h2 h3 hb1 hb2)
        (fun tx ty' tz t h1 h2 h3 hQ hb1 hb2 =>
          hfull pol above cod₁ cod₂ t (by simp at hfuel; omega) hgc₁ hgc₂ hQ.1 hQ.2 hfx.cod
            tx ty' tz h1 h2 h3 hb1 hb2)
        ha hb hm hba hbb

/-- **Leastness at both sides, over types.** A type bounding both operands bounds the merge,
structurally and semantically, where the merge is exact (`MergeExact`) and the bound reads only its
own paths (`OwnReads`). -/
theorem bounds_merge (pol above : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hex : MergeExact T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T above u ta) (h2 : bounds T above u tb) : bounds T above u tm := by
  rw [bounds_iff] at h1 h2 ⊢
  have hs := sbounds_merge (sizeOf a + sizeOf b + 1) pol above a b u (by omega) hga hgb hwu hou.2
    hex.2 ta tb tm ha hb hm h1.1 h2.1
  have hwa : wellFormed a = true := by
    simp only [concrete, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concrete, Bool.and_eq_true] at hgb
    exact hgb.1
  exact ⟨hs, wbounds_merge pol above hwa hwb hwu hou.1 hex.1 ha hb hm hs h1.2 h2.2⟩

/-! ## Materialization produces well-formed types

`Ty.WellFormed` is the invariant the Rust builders maintain and the representation does not enforce:
uniquely-keyed records and variants, non-empty refinement sets, no refinement under a refinement.
`coalesce` maintains it out of `wellFormed`, which is the same invariant one level down — so a type
the solver reports is a type the
relation's theorems apply to. -/

theorem attachRefinements_wellFormed {base : Ty} (hnr : base.isRefined = false)
    (hw : base.WellFormed)
    (c : Option (List Predicate)) : (attachRefinements base c).WellFormed := by
  rcases c with _ | ps
  · exact hw
  rcases ps with _ | ⟨p, ps⟩
  · exact hw
  · rw [show attachRefinements base (some (p :: ps)) = .refined base (p :: ps) from by
      cases base <;> simp_all [attachRefinements, Ty.isRefined]]
    exact .refined (by simp) hnr hw

/-- A product is well-formed when its fields are and its names are unique — read
through the view, so the tuple and record shapes are one case. -/
theorem product_wellFormed {base : Ty} (hk : (productKind base).isSome = true)
    (hnd : ∀ gs : List (String × Ty), base = .record gs → (gs.map (·.1)).Nodup)
    (hpay : ∀ k t, productAt base k = some t → t.WellFormed) : base.WellFormed := by
  rcases hkb : productKind base with _ | pk
  · rw [hkb] at hk
    cases hk
  cases pk
  · obtain ⟨ts, rfl | rfl⟩ := productKind_positional hkb
    · exact .tuple fun t ht => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
        exact hpay (.idx i) t hi
    · exact .openTuple fun t ht => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
        exact hpay (.idx i) t hi
  · obtain ⟨fs, rfl⟩ := productKind_named hkb
    refine .record (hnd fs rfl) fun f hf => ?_
    obtain ⟨nm, t⟩ := f
    exact hpay (.name nm) t (by
      rw [productAt, ← lookupBy_eq_lookup]
      exact lookupBy_of_mem_nodup (hnd fs rfl) hf)

/-- A variant is well-formed when its payloads are and its tags are unique. -/
theorem variant_wellFormed {base : Ty} (hv : isVariant base = true)
    (hnd : ∀ tags : List (FieldKey × Ty), base = .variant tags → (tags.map (·.1)).Nodup)
    (hpay : ∀ k t, variantAt base k = some t → t.WellFormed) : base.WellFormed := by
  obtain ⟨tags, rfl⟩ := isVariant_ex hv
  refine .variant (hnd tags rfl) fun e he => ?_
  obtain ⟨k, t⟩ := e
  exact hpay k t (by
    rw [variantAt, ← lookupBy_eq_lookup]
    exact lookupBy_of_mem_nodup (hnd tags rfl) he)

/-- **Materialization is well-formed.** Fuel on `depth`, the measure `coalesce`'s
own recursion uses. -/
theorem coalesce_wellFormed : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty),
    depth t < n → wellFormed t = true → coalesce pol t = .ok (some ty) → ty.WellFormed := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro pol t ty hd hw hc
    obtain ⟨as, r, v, f, c, wd⟩ := t
    rcases coalesce_shape pol hc with ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨g, rfl⟩⟩
    · obtain ⟨s, -, rfl, hnrs, hws⟩ := coalesce_atoms_ok pol hc
      exact attachRefinements_wellFormed hnrs hws c
    · obtain ⟨hwk, hndk, -⟩ := wellFormed_record_parts hw
      obtain ⟨base, rfl, hnr, hne, hkind, -, hbw, hnp, -⟩ := coalesce_record_view pol hndk hc
      rw [withRows, attachRefinements_attachRefinements hnr]
      refine attachRefinements_wellFormed hnr (product_wellFormed ?_ hnp fun k t hpa => ?_) _
      · obtain ⟨k0, hk0⟩ := exists_mem_keys hne
        rw [hkind k0 hk0]
        rfl
      · obtain ⟨w, hwlk, hcw⟩ := hbw k t hpa
        have hdw : depth w < depth (CompactTy.mk [] (some (m, L)) none none c wd) :=
          depth_recordPayload_lt (mem_of_lookup hwlk)
        exact ih pol w t (by omega) (wfKeys_iff.mp hwk k (mem_keys_of_lookup hwlk) w hwlk) hcw
    · rw [wellFormed.eq_def] at hw
      simp only [Bool.and_eq_true] at hw
      obtain ⟨hwk, hndk⟩ := hw.1.1.2
      obtain ⟨base, rfl, hnr, hvb, -, hbw, hnp⟩ := coalesce_variant_view pol hndk hc
      refine attachRefinements_wellFormed hnr (variant_wellFormed hvb hnp fun k t hpa => ?_) c
      obtain ⟨w, hwlk, hcw⟩ := hbw k t hpa
      have hdw : depth w < depth (CompactTy.mk [] none (some m) none c wd) :=
        depth_variantPayload_lt (mem_of_lookup hwlk)
      exact ih pol w t (by omega) (wfKeys_iff.mp hwk k (mem_keys_of_lookup hwlk) w hwlk) hcw
    · obtain ⟨k, d, cod⟩ := g
      rw [wellFormed.eq_def] at hw
      simp only [Bool.and_eq_true] at hw
      obtain ⟨⟨hknc, hwd⟩, hwcod⟩ := hw.1.2
      have hdd : depth d < depth (CompactTy.mk [] none none (some (k, d, cod)) c wd) :=
        depth_dom_lt
      have hdc : depth cod < depth (CompactTy.mk [] none none (some (k, d, cod)) c wd) :=
        depth_cod_lt
      have hbuild : ∀ (kf : FunKind) (dt ct : Ty), coalesce (!pol) d = .ok (some dt) →
          coalesce pol cod = .ok (some ct) → (Ty.fn none kf dt ct).WellFormed :=
        fun kf dt ct hdt hct =>
          .fn (ih (!pol) d dt (by omega) hwd hdt) (ih pol cod ct (by omega) hwcod hct)
      cases k
      · obtain ⟨dt, ct, hdt, hct, rfl⟩ := coalesce_fun_data_ok pol hc
        exact attachRefinements_wellFormed (by simp [Ty.isRefined]) (hbuild _ dt ct hdt hct) c
      · obtain ⟨dt, ct, hdt, hct, rfl⟩ := coalesce_fun_compute_ok pol hc
        exact attachRefinements_wellFormed (by simp [Ty.isRefined]) (hbuild _ dt ct hdt hct) c
      · simp at hknc
      · obtain ⟨dt, ct, hdt, hct, rfl⟩ := coalesce_fun_unknown_ok pol hc
        exact attachRefinements_wellFormed (by simp [Ty.isRefined]) (hbuild _ dt ct hdt hct) c

/-! ## The two instances

`bounds_merge` quantifies the bound's side independently of the polarity, and the two settings of
that parameter are two different statements. The diagonal is leastness. The off-diagonal says a type
both operands bound is bounded by the merge, which a `data` function's domain consumes. It is not
leastness: at a positive merge leastness is about upper bounds, and the off-diagonal is about lower
ones. -/

/-- **Leastness, over types.** A type above both operands is above the merge at a positive
position, and one below both is below it at a negative one, over every well-formed type reading
only its own paths, in every theory where the merge is exact (`MergeExact`).

`Ty.WellFormed` is the same invariant transitivity and reflexivity assume: uniquely-keyed records
and variants, without which the find-first rules and the equality short-circuit disagree.

The statement covers every tuple width the merge materializes: a closed tuple bounded by `u` fixes
`u`'s width when `u` is closed, so both operands are closed at that width and so is the merge
(`TupleWidth.merge_eq_exactly`). Two closed tuples of different widths have no merge at either
polarity; the width conflicts and the merge does not materialize. -/
theorem merge_is_least_type (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hex : MergeExact T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T pol u ta) (h2 : bounds T pol u tb) : bounds T pol u tm :=
  bounds_merge pol pol hga hgb hwu hou hex ha hb hm h1 h2

/-- Leastness spelled with `Subtyping` at each polarity, which is `MergeIsLeastAt`'s
statement over one candidate. -/
theorem merge_is_least_type_pos {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hex : MergeExact T true a b)
    (ha : coalesce true a = .ok (some ta)) (hb : coalesce true b = .ok (some tb))
    (hm : coalesce true (merge true a b) = .ok (some tm))
    (h1 : Subtyping T ta u) (h2 : Subtyping T tb u) : Subtyping T tm u :=
  of_bounds_true
    (merge_is_least_type true hga hgb hwu hou hex ha hb hm (bounds_true h1) (bounds_true h2))

theorem merge_is_least_type_neg {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hex : MergeExact T false a b)
    (ha : coalesce false a = .ok (some ta)) (hb : coalesce false b = .ok (some tb))
    (hm : coalesce false (merge false a b) = .ok (some tm))
    (h1 : Subtyping T u ta) (h2 : Subtyping T u tb) : Subtyping T u tm :=
  of_bounds_false
    (merge_is_least_type false hga hgb hwu hou hex ha hb hm (bounds_false h1) (bounds_false h2))

/-! ## The sample -/

theorem pool_wellFormed : ∀ u ∈ pool, u.WellFormed := by
  intro u hu
  obtain ⟨pol, t, hwt, hct⟩ := mem_pool hu
  exact coalesce_wellFormed (depth t + 1) pol t u (by omega) hwt hct

-- The sample's leastness line, evaluated.
#guard ((cases concrete).filter fun c => !MergeIsLeastAt c.1 c.2.1 c.2.2).isEmpty

/-! ## A widened leaf keeps its bound

A positive merge keeps a narrower refined range's refinements under the range's bound. Even the free
theory reads `0..0`, which has no element: `{0..0 | 𝑝}` and `{0..5 | 𝑞}` are both below
`{0..5 | 𝑞}`, and so is their merge `{0..5 | (𝑝 ∧ 0 ≤ __elem ∧ __elem < 0) ∨ 𝑞}`. Joined
without the bound, the merge would be `{0..5 | 𝑝 ∨ 𝑞}`, which is not below `{0..5 | 𝑞}`. -/

#guard
  let a : CompactTy := .mk [.uintRange 0] none none none (some [.var "p"]) none
  let b : CompactTy := .mk [.uintRange 5] none none none (some [.var "q"]) none
  let u : Ty := .refined (.uintRange 5) [.var "q"]
  concrete a && concrete b &&
    match coalesce true a, coalesce true b, coalesce true (merge true a b) with
    | .ok (some ta), .ok (some tb), .ok (some tm) =>
        subtypeCheck freeAsk ta u && subtypeCheck freeAsk tb u && subtypeCheck freeAsk tm u
          && !subtypeCheck freeAsk (.refined (.uintRange 5) (mergeSets true [.var "p"] [.var "q"])) u
    | _, _, _ => false

end CompactTy
end CclFormal
