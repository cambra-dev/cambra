import CclFormal.MaterializedMergeIsABound
import CclFormal.SubtypingIsTransitive

/-!
# The materialized merge is the least bound, over types

`bounds_merge` varies the subtype-bound direction independently of merge polarity.
`merge_is_least_type` specializes their equality: a well-formed type bounding two
successfully materialized concrete operands also bounds their materialized merge.
This does not assert that the merge bounds those operands.

Both hold in every theory, with no hypothesis on the operands. A positive merge of two leaves keeps
the wider and joins the refinement sets over it, keeping a narrower range's set under the range's
bound (`widenSlot`), so every point of the join is a point of one operand's type (`bounds_atoms`).

`coalesce_wellFormed` establishes candidate-pool well-formedness; `leastness_failures_eq_nil`
then derives the sample's leastness assertion from the general theorem.
See `formal/design.md`, "Bound and leastness hypotheses" and "Checked samples and their limits".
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
function's domains need, since a domain
flips the polarity and the bound's side together. -/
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

/-! ## Refinements, on and off a materialized shape

`coalesce` builds every type it returns as `attachRefinements shape c`, and the shape is never
itself a refinement node. So the peel of what it returns is known outright, and the refinement half
of every case is `Subtyping`'s peel inversion read
against that. -/

/-- The refinement slot's set, with the identity reading as none. -/
def refinementsOf : Option (List Predicate) → List Predicate
  | none => []
  | some ps => ps

theorem attachRefinements_peel {t : Ty} (h : t.isRefined = false) (c : Option (List Predicate)) :
    (attachRefinements t c).peel = (t, refinementsOf c) := by
  rcases c with _ | ps
  · exact Ty.peel_of_not_refined h
  rcases ps with _ | ⟨p, ps⟩
  · exact Ty.peel_of_not_refined h
  · have : attachRefinements t (some (p :: ps)) = .refined t (p :: ps) := by
      cases t <;> simp_all [attachRefinements, Ty.isRefined]
    rw [this, Ty.peel, Ty.peel_of_not_refined h]
    simp [refinementsOf]

/-- A materialized type is its own peel when the slot contributes nothing. -/
theorem attachRefinements_peel_self {t : Ty} (h : t.isRefined = false)
    (c : Option (List Predicate)) :
    (attachRefinements t c).peel.2 = [] → (attachRefinements t c).peel.1
      = attachRefinements t c := by
  intro hnil
  rw [attachRefinements_peel h] at hnil ⊢
  rcases c with _ | ps
  · rfl
  rcases ps with _ | ⟨p, ps⟩
  · rfl
  · exact absurd hnil (by simp [refinementsOf])

/-- A subtyping edge from its peeled halves. The two hypotheses say a type is its
own peel when its refinement set is empty, which `Ty.peel_nil_self` supplies for
a well-formed type and `attachRefinements_peel_self` for a materialized one. -/
theorem subtyping_of_peel {x y : Ty} (hx : x.peel.2 = [] → x.peel.1 = x)
    (hy : y.peel.2 = [] → y.peel.1 = y)
    (hbase : Subtyping T x.peel.1 y.peel.1) (href : T.Entails x.peel.1 x.peel.2 y.peel.2) :
    Subtyping T x y := by
  by_cases h : x.peel.2 = [] ∧ y.peel.2 = []
  · rw [← hx h.1, ← hy h.2]
    exact hbase
  · exact .refined rfl rfl (by
      rcases not_and_or' h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h') href hbase

/-- Peel inversion and reconstruction together, where the peeled bases make no range demand: a
subtyping edge is its peeled base edge and the entailment of the refinements, and nothing else. -/
theorem subtyping_iff_peel {x y : Ty} (hx : x.peel.2 = [] → x.peel.1 = x)
    (hy : y.peel.2 = [] → y.peel.1 = y) (hrd : rangeDemand x.peel.1 y.peel.1 = false) :
    Subtyping T x y ↔ (Subtyping T x.peel.1 y.peel.1 ∧ T.Entails x.peel.1 x.peel.2 y.peel.2) := by
  constructor
  · intro h
    rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨hrd', _⟩
    · exact ⟨hbase, hent⟩
    · rw [hrd] at hrd'
      cases hrd'
  · intro ⟨hbase, href⟩
    exact subtyping_of_peel hx hy hbase href

/-! ## Products, viewed by key

A tuple and a record are the same shape read with two spellings of the key, and `coalesce`'s record
slot materializes to whichever its map's keys call for. `Subtyping`'s product rules differ in how the
key is written and in one more fact, the closed tuple's width: a closed tuple is above only a closed
tuple listing exactly its positions. So the statements below are about the key-indexed view plus that
closure (`ClosedBelow`), and the rules are recovered from it. -/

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

/-! ## Product subtyping, read through the view -/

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

/-- The positional half of every tuple rule: each position the upper tuple lists resolves in the
lower one, below it. -/
theorem positions_edge {ts bs : List Ty} (hlen : bs.length ≤ ts.length)
    (hget : ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 → Subtyping T t0 t1) :
    ∀ (i : Nat) t, bs[i]? = some t → ∃ s, ts[i]? = some s ∧ Subtyping T s t := by
  intro i t hk
  have hi : i < bs.length := by
    rcases Nat.lt_or_ge i bs.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hk
      cases hk
  obtain ⟨s, hs⟩ : ∃ s, ts[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlen)⟩
  exact ⟨s, hs, hget i s t hs hk⟩

/-- A product edge, inverted: with neither operand refined and one of them a
product, both are, at the same spelling, every field the supertype demands resolves above it in
the subtype, and the closure half holds. One statement for every product rule and for either
operand being the known one, since whether the product under discussion is
the subtype or the supertype depends on the bound's side. -/
theorem product_subtyping_edge {x y : Ty} (h : Subtyping T x y) (hx : x.peel.2 = [])
    (hy : y.peel.2 = [])
    (hprod : (productKind x).isSome = true ∨ (productKind y).isSome = true) :
    ∃ k, productKind x = some k ∧ productKind y = some k ∧
      (∀ key t, productAt y key = some t → ∃ s, productAt x key = some s ∧ Subtyping T s t) ∧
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
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
    rw [hpl] at hx
    rw [hpr] at hy
    rcases hg with hg | hg
    · exact absurd hx hg
    · exact absurd hy hg
  | _ => rcases hprod with hp | hp <;> simp [productKind] at hp

/-- Construction: matching spellings, a field of the subtype above every field the supertype
demands, and the closure half. `Ty.WellFormed` supplies the unique keys the record rule's
membership premise needs. -/
theorem product_subtyping_of {x y : Ty} {k : KeyKind} (hx : productKind x = some k)
    (hy : productKind y = some k)
    (hndy : ∀ gs : List (String × Ty), y = .record gs → (gs.map (·.1)).Nodup)
    (hfields : ∀ k t, productAt y k = some t → ∃ s, productAt x k = some s ∧ Subtyping T s t)
    (hcl : ClosedBelow x y) :
    Subtyping T x y := by
  cases k
  · -- The positional fields give the upper tuple's positions in the lower one.
    have hpos : ∀ {ts bs : List Ty},
        (∀ (i : Nat) (t : Ty), bs[i]? = some t → ∃ s, ts[i]? = some s ∧ Subtyping T s t) →
        bs.length ≤ ts.length ∧
          ∀ (i : Nat) t0 t1, ts[i]? = some t0 → bs[i]? = some t1 → Subtyping T t0 t1 := by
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
    have hstep : ∀ n t1, (n, t1) ∈ gs → ∃ s, lookupBy fs n = some s ∧ Subtyping T s t1 := by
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

/-! ## Variant subtyping, read through the view

The dual reading: a variant's tags run with the subtyping edge rather than against it, so the
quantifier is over the subtype's tags and the supertype is the
one that must resolve them. -/

def isVariant : Ty → Bool
  | .variant _ => true
  | _ => false

theorem isVariant_ex : ∀ {x : Ty}, isVariant x = true → ∃ tags, x = .variant tags
  | .variant tags, _ => ⟨tags, rfl⟩
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h
  | .tuple _, h | .openTuple _, h | .record _, h | .refined .., h => by simp [isVariant] at h

/-- A variant edge, inverted: with neither operand refined and one of them a
variant, both are, and every tag the subtype may produce the supertype accepts
above it. -/
theorem variant_subtyping_edge {x y : Ty} (h : Subtyping T x y) (hx : x.peel.2 = [])
    (hy : y.peel.2 = [])
    (hvar : isVariant x = true ∨ isVariant y = true) :
    isVariant x = true ∧ isVariant y = true ∧
      ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T s t := by
  cases h with
  | variant hacc hpay =>
    refine ⟨rfl, rfl, ?_⟩
    intro k s hk
    simp only [variantAt] at hk ⊢
    have hmem := mem_of_lookup hk
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hacc k s hmem)
    exact ⟨t, by rw [← lookupBy_eq_lookup]; exact ht, hpay k s t hmem ht⟩
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
    rw [hpl] at hx
    rw [hpr] at hy
    rcases hg with hg | hg
    · exact absurd hx hg
    · exact absurd hy hg
  | _ => rcases hvar with hv | hv <;> simp [isVariant] at hv

/-- Construction: a variant whose every tag the other accepts above it. `Ty.WellFormed`
supplies the unique tags the rule's membership premise needs, on the subtype
this time. -/
theorem variant_subtyping_of {x y : Ty} (hx : isVariant x = true) (hy : isVariant y = true)
    (hndx : ∀ tags : List (FieldKey × Ty), x = .variant tags → (tags.map (·.1)).Nodup)
    (htags : ∀ k s, variantAt x k = some s → ∃ t, variantAt y k = some t ∧ Subtyping T s t) :
      Subtyping T x y := by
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
  exact .variant (fun k s hmem => by obtain ⟨t, ht, -⟩ := hstep k s hmem; simp [ht])
    (fun k s t hmem hlk => by
      obtain ⟨t', ht, hsub⟩ := hstep k s hmem
      rw [hlk] at ht
      cases ht
      exact hsub)

/-! ## Function subtyping, read off the edge -/

/-- Whether a type is a function. -/
def isFn : Ty → Bool
  | .fn .. => true
  | _ => false

/-- A function edge, inverted: with neither operand refined and one of them a
function, both are, their kinds agree, the domain runs against the edge, a `data`
domain runs both ways, and the codomains run with it. -/
theorem fn_subtyping_edge {x y : Ty} (h : Subtyping T x y) (hx : x.peel.2 = []) (hy : y.peel.2 = [])
    (hfn : isFn x = true ∨ isFn y = true) :
    ∃ n0 n1 k d0 c0 d1 c1, x = .fn n0 k d0 c0 ∧ y = .fn n1 k d1 c1 ∧
      Subtyping T d1 d0 ∧ (k = .data → Subtyping T d0 d1) ∧ Subtyping T c0 c1 := by
  cases h with
  | fnCompute hk hnd hdom hcod =>
    rename_i n0 n1 k0 k1 d0 c0 d1 c1
    have hkk : k0 = k1 := by cases k0 <;> cases k1 <;> simp_all [kindOk]
    subst hkk
    exact ⟨n0, n1, k0, d0, c0, d1, c1, rfl, rfl, hdom, fun h0 => absurd ⟨h0, h0⟩ hnd, hcod⟩
  | fnData hdom hinv hcod =>
    exact ⟨_, _, _, _, _, _, _, rfl, rfl, hdom, fun _ => hinv, hcod⟩
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
    rw [hpl] at hx
    rw [hpr] at hy
    rcases hg with hg | hg
    · exact absurd hx hg
    · exact absurd hy hg
  | _ => rcases hfn with hf | hf <;> simp [isFn] at hf

/-- Construction: the same edge, assembled. -/
theorem fn_subtyping_of {n0 n1 : Option String} {k : FunKind} {d0 c0 d1 c1 : Ty}
    (hdom : Subtyping T d1 d0) (hinv : k = .data → Subtyping T d0 d1) (hcod : Subtyping T c0 c1) :
    Subtyping T (.fn n0 k d0 c0) (.fn n1 k d1 c1) := by
  cases k
  · exact .fnCompute trivial (by simp) hdom hcod
  · exact .fnData hdom (hinv rfl) hcod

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
carrying its payload's materialization, and takes its spelling from the keys. -/
theorem coalesce_record_view (pol : Bool) {m : List (FieldKey × CompactTy)}
    {c : Option (List Predicate)} {wd : Option TupleWidth}
    {ty : Ty} (hnd : nodupKeys (m.map Prod.fst) = true)
    (h : coalesce pol (.mk [] (some m) none none c wd) = .ok (some ty)) :
    ∃ base, ty = attachRefinements base c ∧ base.isRefined = false ∧ m ≠ [] ∧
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

/-! ## A function slot with more than one alternative

The merge accumulates domain alternatives at a positive position, so the merged slot is outside the
one-domain shape `wellFormed` guarantees of an input bound and the inversions `MaterializedMergeIsABound.lean`
states over that shape do not reach it. These two take the alternatives as they come: a `data`
slot's must all materialize to one type,
which is what its dedup demands, and a `compute` slot's are folded first. -/

theorem mapM_ok_mem {α β ε} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ a ∈ l, ∃ b, b ∈ l' ∧ f a = .ok b
  | [], _, h, a, ha => by simp at ha
  | x :: xs, l', h, a, ha => by
    obtain ⟨b, bs, hfx, hbs, rfl⟩ := mapM_ok_cons h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, by simp, hfx⟩
    · obtain ⟨b', hb', hfa⟩ := mapM_ok_mem hbs a ha'
      exact ⟨b', List.mem_cons_of_mem _ hb', hfa⟩

/-! ## Assembling one edge

Every case below ends the same way: the shapes are related and the refinement sets sit on the
bound's side. Both halves are stated once here, so the four cases
differ only in what they do to the shape. -/

/-- The refinement half of a bound at a materialized shape `base`: on the bound's side, the
supplied refinements entail the demanded ones, at the subtype's base. -/
def refinementsBound (T : Theory) (above : Bool) (u base : Ty) (c : Option (List Predicate)) :
    Prop :=
  if above then T.Entails base (refinementsOf c) u.peel.2
  else T.Entails u.peel.1 u.peel.2 (refinementsOf c)

/-- A bound on a materialized type whose shape is not a leaf is a bound on its shape together
with the refinement half, and nothing else: no range demand relates a shape that is not a leaf. -/
theorem bounds_attach_iff (above : Bool) {base u : Ty} {c : Option (List Predicate)}
    (hnr : base.isRefined = false) (hleaf : base.isLeaf = false) (hwu : u.WellFormed) :
    bounds T above u (attachRefinements base c) ↔
      (bounds T above u.peel.1 base ∧ refinementsBound T above u base c) := by
  have hrl : ∀ b, rangeDemand b base = false := fun b => by
    cases h : rangeDemand b base
    · rfl
    · rw [rangeDemand_leaf_right h] at hleaf
      cases hleaf
  have hrr : ∀ b, rangeDemand base b = false := fun b => by
    cases h : rangeDemand base b
    · rfl
    · rw [rangeDemand_leaf_left h] at hleaf
      cases hleaf
  cases above
  · simp only [bounds, refinementsBound, Bool.false_eq_true, if_false]
    rw [subtyping_iff_peel (Ty.peel_nil_self hwu) (attachRefinements_peel_self hnr c)
      (by rw [attachRefinements_peel hnr]; exact hrl _), attachRefinements_peel hnr]
  · simp only [bounds, refinementsBound, if_true]
    rw [subtyping_iff_peel (attachRefinements_peel_self hnr c) (Ty.peel_nil_self hwu)
      (by rw [attachRefinements_peel hnr]; exact hrr _), attachRefinements_peel hnr]

/-- The refinement half survives the merge at either polarity, at shapes that are not leaves. A
positive merge joins the two sets and a negative one conjoins them. Below the bound, the bound's
refinements entail each set and so entail either merge. Above it, each set entails the bound's
refinements at every point, since a theory reads no shape that is not a leaf, and so does either
merge. -/
theorem refinementsBound_merge (pol above : Bool) {u ba bb bm : Ty} {p q : List Predicate}
    (hla : ba.isLeaf = false) (hlb : bb.isLeaf = false)
    (h1 : refinementsBound T above u ba (some p)) (h2 : refinementsBound T above u bb (some q)) :
    refinementsBound T above u bm (mergeRefinements pol (some p) (some q)) := by
  cases above
  · simp only [refinementsBound, Bool.false_eq_true, if_false, refinementsOf,
      mergeRefinements] at h1 h2 ⊢
    intro x hx hU
    rw [allHold_mergeSets]
    have hp := h1 x hx hU
    have hq := h2 x hx hU
    cases pol <;> simp [hp, hq]
  · simp only [refinementsBound, if_true, refinementsOf, mergeRefinements] at h1 h2 ⊢
    intro x _ hm
    rw [allHold_mergeSets] at hm
    cases pol
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true] at hm
      exact h1 x (Theory.inBase_of_not_leaf hla x) hm.1
    · simp only [if_true, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · exact h1 x (Theory.inBase_of_not_leaf hla x) hm
      · exact h2 x (Theory.inBase_of_not_leaf hlb x) hm

/-- A product shape is not a leaf. -/
theorem isLeaf_of_productKind {x : Ty} (h : (productKind x).isSome = true) : x.isLeaf = false := by
  cases x <;> simp_all [productKind, Ty.isLeaf]

/-- A variant shape is not a leaf. -/
theorem isLeaf_of_isVariant {x : Ty} (h : isVariant x = true) : x.isLeaf = false := by
  cases x <;> simp_all [isVariant, Ty.isLeaf]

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
    (c₁ c₂ : Option (List Predicate)) :
    merge pol (.mk [] (some ma) none none c₁ wd₁) (.mk [] (some mb) none none c₂ wd₂)
      = .mk [] (some (if pol then intersectMap pol ma mb
          else unionMapGo pol ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone)))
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
    {ra va rb vb : Option (List (FieldKey × CompactTy))}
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

The three edge inversions above are stated on `Subtyping`, whose subtype and supertype swap with the
bound's side. Restated on `bounds`, the payload relation comes out the same on either side, and only
which of the two must resolve the other's keys flips — which is the whole difference the bound's
side makes in the keyed
cases. -/

theorem product_bounds_edge (above : Bool) {P y : Ty} (h : bounds T above y P)
    (hP : (productKind P).isSome = true) (hpP : P.peel.2 = []) (hpy : y.peel.2 = []) :
    ∃ k, productKind P = some k ∧ productKind y = some k ∧
      (if above then ∀ key t, productAt y key = some t → (productAt P key).isSome = true
        else ∀ key s, productAt P key = some s → (productAt y key).isSome = true) ∧
      (∀ key s t, productAt P key = some s → productAt y key = some t → bounds T above t s) ∧
      (if above then ClosedBelow P y else ClosedBelow y P) := by
  cases above
  · obtain ⟨k, hky, hkP, hfields, hcl⟩ :=
      product_subtyping_edge (of_bounds_false h) hpy hpP (Or.inr hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [Bool.false_eq_true, if_false]
      intro key s hs
      obtain ⟨t, ht, -⟩ := hfields key s hs
      simp [ht]
    · intro key s t hs ht
      obtain ⟨t', ht', hsub⟩ := hfields key s hs
      rw [ht] at ht'
      cases ht'
      exact bounds_false hsub
  · obtain ⟨k, hkP, hky, hfields, hcl⟩ :=
      product_subtyping_edge (of_bounds_true h) hpP hpy (Or.inl hP)
    refine ⟨k, hkP, hky, ?_, ?_, by simpa using hcl⟩
    · simp only [if_true]
      intro key t ht
      obtain ⟨s, hs, -⟩ := hfields key t ht
      simp [hs]
    · intro key s t hs ht
      obtain ⟨s', hs', hsub⟩ := hfields key t ht
      rw [hs] at hs'
      cases hs'
      exact bounds_true hsub

theorem product_bounds_of (above : Bool) {P y : Ty} {k : KeyKind}
    (hP : productKind P = some k) (hy : productKind y = some k)
    (hndP : ∀ gs : List (String × Ty), P = .record gs → (gs.map (·.1)).Nodup)
    (hndy : ∀ gs : List (String × Ty), y = .record gs → (gs.map (·.1)).Nodup)
    (hpres : if above then ∀ key t, productAt y key = some t → (productAt P key).isSome = true
      else ∀ key s, productAt P key = some s → (productAt y key).isSome = true)
    (hpay : ∀ key s t, productAt P key = some s → productAt y key = some t → bounds T above t s)
    (hcl : if above then ClosedBelow P y else ClosedBelow y P) :
    bounds T above y P := by
  cases above
  · simp only [Bool.false_eq_true, if_false] at hpres hcl
    refine bounds_false (product_subtyping_of hy hP hndP (fun key s hs => ?_) hcl)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hpres key s hs)
    exact ⟨t, ht, of_bounds_false (hpay key s t hs ht)⟩
  · simp only [if_true] at hpres hcl
    refine bounds_true (product_subtyping_of hP hy hndy (fun key t ht => ?_) hcl)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres key t ht)
    exact ⟨s, hs, of_bounds_true (hpay key s t hs ht)⟩

theorem variant_bounds_edge (above : Bool) {P y : Ty} (h : bounds T above y P)
    (hP : isVariant P = true) (hpP : P.peel.2 = []) (hpy : y.peel.2 = []) :
    isVariant y = true ∧
      (if above then ∀ key s, variantAt P key = some s → (variantAt y key).isSome = true
        else ∀ key t, variantAt y key = some t → (variantAt P key).isSome = true) ∧
      (∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T above t s) := by
  cases above
  · obtain ⟨hy, -, htags⟩ := variant_subtyping_edge (of_bounds_false h) hpy hpP (Or.inr hP)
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
  · obtain ⟨-, hy, htags⟩ := variant_subtyping_edge (of_bounds_true h) hpP hpy (Or.inl hP)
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

theorem variant_bounds_of (above : Bool) {P y : Ty}
    (hP : isVariant P = true) (hy : isVariant y = true)
    (hndP : ∀ tags : List (FieldKey × Ty), P = .variant tags → (tags.map (·.1)).Nodup)
    (hndy : ∀ tags : List (FieldKey × Ty), y = .variant tags → (tags.map (·.1)).Nodup)
    (hpres : if above then ∀ key s, variantAt P key = some s → (variantAt y key).isSome = true
      else ∀ key t, variantAt y key = some t → (variantAt P key).isSome = true)
    (hpay : ∀ key s t, variantAt P key = some s → variantAt y key = some t → bounds T above t s) :
    bounds T above y P := by
  cases above
  · simp only [Bool.false_eq_true, if_false] at hpres
    refine bounds_false (variant_subtyping_of hy hP hndy fun key t ht => ?_)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hpres key t ht)
    exact ⟨s, hs, of_bounds_false (hpay key s t hs ht)⟩
  · simp only [if_true] at hpres
    refine bounds_true (variant_subtyping_of hP hy hndP fun key s hs => ?_)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hpres key s hs)
    exact ⟨t, ht, of_bounds_true (hpay key s t hs ht)⟩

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

/-- The merged payload's bound: whatever bounds both operands' payloads at a key
bounds the merged one. Where only one operand carries the key the merge copies
its payload, so there is nothing to combine. -/
theorem keyed_payload_bounds (intersectKeys pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {k : FieldKey} {vw : CompactTy} {sm t : Ty}
    (ih : ∀ (v w : CompactTy) (tv tw tvw : Ty), ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      bounds T above t tv → bounds T above t tw → bounds T above t tvw)
    (hM : (mergeKeyed intersectKeys pol ma mb).lookup k = some vw)
    (hsm : coalesce pol vw = .ok (some sm))
    (hta : ∀ v, ma.lookup k = some v → ∃ sa, coalesce pol v = .ok (some sa) ∧ bounds T above t sa)
    (htb : ∀ w, mb.lookup k = some w → ∃ sb, coalesce pol w = .ok (some sb) ∧ bounds T above t sb) :
    bounds T above t sm := by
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

theorem bounds_record (pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {p q : List Predicate}
    {u ta tb tm : Ty}
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hwu : u.WellFormed)
    (ih : ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty),
      ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      t.WellFormed → bounds T above t tv → bounds T above t tw → bounds T above t tvw)
    (ha : coalesce pol (.mk [] (some ma) none none (some p) wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some mb) none none (some q) wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] (some ma) none none (some p) wda)
      (.mk [] (some mb) none none (some q) wdb)) = .ok (some tm))
    (hba : bounds T above u ta) (hbb : bounds T above u tb) : bounds T above u tm := by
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
  have hlf : ∀ {m : List (FieldKey × CompactTy)} {P : Ty}, m ≠ [] →
      (∀ k ∈ m.map Prod.fst, productKind P = some (keyKind k)) → P.isLeaf = false :=
    fun hne hk => by
      obtain ⟨k, hk'⟩ := exists_mem_keys hne
      exact isLeaf_of_productKind (by rw [hk k hk']; rfl)
  rw [bounds_attach_iff above hnra (hlf hnea hkia) hwu] at hba
  rw [bounds_attach_iff above hnrb (hlf hneb hkib) hwu] at hbb
  rw [bounds_attach_iff above hnrm (hlf hnem hkim) hwu]
  refine ⟨?_, refinementsBound_merge pol above (hlf hnea hkia) (hlf hneb hkib) hba.2 hbb.2⟩
  -- The shape half. Both operands' products and `u`'s peel share a spelling, and
  -- the merged map's keys come from the operands, so it shares theirs.
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  have hpu : u.peel.1.peel.2 = [] := by rw [Ty.peel_fst_peel]
  have hpPa : Pa.peel.2 = [] := by rw [Ty.peel_of_not_refined hnra]
  have hpPb : Pb.peel.2 = [] := by rw [Ty.peel_of_not_refined hnrb]
  have hpPm : Pm.peel.2 = [] := by rw [Ty.peel_of_not_refined hnrm]
  obtain ⟨k0, hk0⟩ := exists_mem_keys hnea
  obtain ⟨ka, hkPa, hkU, hpresa, hpaya, hcla⟩ :=
    product_bounds_edge above hba.1 (by rw [hkia k0 hk0]; rfl) hpPa hpu
  obtain ⟨k1, hk1⟩ := exists_mem_keys hneb
  obtain ⟨kb, hkPb, hkU', hpresb, hpayb, hclb⟩ :=
    product_bounds_edge above hbb.1 (by rw [hkib k1 hk1]; rfl) hpPb hpu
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
  refine product_bounds_of above hkPm hkU hnpm (fun gs hgs => by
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
    refine keyed_payload_bounds pol pol above ?_ hvw hcvw ?_ ?_
    · intro v w tv tw tvw hv hw hcv hcw hcvw' hbv hbw
      exact ih key v w tv tw tvw t hv hw hcv hcw hcvw' (productAt_wellFormed hwup ht) hbv hbw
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

The dual of the record case, and the same proof read with two things swapped: the polarity picks the
other map operation, and which of the two must resolve the other's keys is the mirror image, because
a variant's tags run with the subtyping
edge rather than against it. -/

theorem bounds_variant (pol above : Bool) {ma mb : List (FieldKey × CompactTy)}
    {p q : List Predicate}
    {u ta tb tm : Ty}
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hwu : u.WellFormed)
    (ih : ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty),
      ma.lookup k = some v → mb.lookup k = some w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      coalesce pol (merge pol v w) = .ok (some tvw) →
      t.WellFormed → bounds T above t tv → bounds T above t tw → bounds T above t tvw)
    (ha : coalesce pol (.mk [] none (some ma) none (some p) wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none (some mb) none (some q) wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none (some ma) none (some p) wda)
      (.mk [] none (some mb) none (some q) wdb)) = .ok (some tm))
    (hba : bounds T above u ta) (hbb : bounds T above u tb) : bounds T above u tm := by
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
  rw [bounds_attach_iff above hnra (isLeaf_of_isVariant hva) hwu] at hba
  rw [bounds_attach_iff above hnrb (isLeaf_of_isVariant hvb) hwu] at hbb
  rw [bounds_attach_iff above hnrm (isLeaf_of_isVariant hvm) hwu]
  refine ⟨?_, refinementsBound_merge pol above (isLeaf_of_isVariant hva)
    (isLeaf_of_isVariant hvb) hba.2 hbb.2⟩
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  have hpu : u.peel.1.peel.2 = [] := by rw [Ty.peel_fst_peel]
  have hpPa : Pa.peel.2 = [] := by rw [Ty.peel_of_not_refined hnra]
  have hpPb : Pb.peel.2 = [] := by rw [Ty.peel_of_not_refined hnrb]
  have hpPm : Pm.peel.2 = [] := by rw [Ty.peel_of_not_refined hnrm]
  obtain ⟨hvU, hpresa, hpaya⟩ := variant_bounds_edge above hba.1 hva hpPa hpu
  obtain ⟨-, hpresb, hpayb⟩ := variant_bounds_edge above hbb.1 hvb hpPb hpu
  refine variant_bounds_of above hvm hvU hnpm (fun tags htags => by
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
    refine keyed_payload_bounds (!pol) pol above ?_ hvw hcvw ?_ ?_
    · intro v w tv tw tvw hv hw hcv hcw hcvw' hbv hbw
      exact ih key v w tv tw tvw t hv hw hcv hcw hcvw' (variantAt_wellFormed hwup ht) hbv hbw
    · intro v hv
      obtain ⟨sa, hsa, hcv⟩ := hfwa key v hv
      exact ⟨sa, hcv, hpaya key sa t hsa ht⟩
    · intro w hw
      obtain ⟨sb, hsb, hcw⟩ := hfwb key w hw
      exact ⟨sb, hcw, hpayb key sb t hsb ht⟩

/-! ## The atoms case

Both operands materialize to one and the same atom, because the merge unions the atom lists and
materializing demands one after dedup. The shape half is then an
identity, and only the refinement sets move. -/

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

/-- An edge out of a refined leaf survives strengthening the leaf's refinements. -/
theorem up_strengthen {s u : Ty} {C M : List Predicate} (hs : s.isRefined = false)
    (hwu : u.WellFormed) (hM : PropEntails M C)
    (h : Subtyping T (attachRefinements s (some C)) u) :
    Subtyping T (attachRefinements s (some M)) u := by
  have hp := attachRefinements_peel hs (some C)
  have hpM := attachRefinements_peel hs (some M)
  rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨hrd, hent⟩
  · rw [hp] at hent hbase
    refine subtyping_of_peel (attachRefinements_peel_self hs _) (Ty.peel_nil_self hwu)
      (by rw [hpM]; exact hbase) ?_
    rw [hpM]
    exact fun x hx hm => hent x hx (hM _ hm)
  · rw [hp] at hrd hent
    refine Subtyping.of_peel_at (by rw [hpM]; exact hrd) ?_
    rw [hpM]
    exact fun x hx hm => hent x hx (hM _ hm)

/-- An edge into a refined leaf entails the leaf's refinements, whichever refinement rule derives
it. -/
theorem entails_of_down {s u : Ty} {C : List Predicate} (hs : s.isRefined = false)
    (h : Subtyping T u (attachRefinements s (some C))) : T.Entails u.peel.1 u.peel.2 C := by
  have hp := attachRefinements_peel hs (some C)
  rcases subtyping_peel_inv h with ⟨hent, _⟩ | ⟨_, hent⟩
  · rw [hp] at hent
    exact hent
  · rw [hp] at hent
    exact fun x hx hU => (hent x hx hU).2

/-- An edge into a refined leaf survives replacing the leaf's refinements by any the edge's source
entails together with them. -/
theorem down_weaken {s u : Ty} {C D M : List Predicate} (hs : s.isRefined = false)
    (hwu : u.WellFormed) (hD : T.Entails u.peel.1 u.peel.2 D)
    (hM : ∀ v, Predicate.allHold v C = true → Predicate.allHold v D = true →
      Predicate.allHold v M = true)
    (h : Subtyping T u (attachRefinements s (some C))) :
    Subtyping T u (attachRefinements s (some M)) := by
  have hp := attachRefinements_peel hs (some C)
  have hpM := attachRefinements_peel hs (some M)
  rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨hrd, hent⟩
  · rw [hp] at hent hbase
    refine subtyping_of_peel (Ty.peel_nil_self hwu) (attachRefinements_peel_self hs _)
      (by rw [hpM]; exact hbase) ?_
    rw [hpM]
    exact fun x hx hU => hM _ (hent x hx hU) (hD x hx hU)
  · rw [hp] at hrd hent
    refine Subtyping.of_peel_at (by rw [hpM]; exact hrd) ?_
    rw [hpM]
    exact fun x hx hU => ⟨(hent x hx hU).1, hM _ (hent x hx hU).2 (hD x hx hU)⟩

/-- An edge out of a refined leaf carries every point of the leaf where its refinements hold into the
bound's base, where the bound's refinements hold. -/
theorem points_of_up {t u : Ty} {P : List Predicate} (ht : t.isRefined = false)
    (h : Subtyping T (attachRefinements t (some P)) u) :
    ∀ x, T.inBase x t → Predicate.allHold (T.atom x) P = true →
      T.inBase x u.peel.1 ∧ Predicate.allHold (T.atom x) u.peel.2 = true := by
  have hp := attachRefinements_peel ht (some P)
  have hnu := Ty.peel_fst_not_refined u
  rcases subtyping_peel_inv h with ⟨hent, hbase⟩ | ⟨-, hent⟩
  · rw [hp] at hent hbase
    exact fun x hx hP => ⟨hbase.inBase_mono ht hnu hx, hent x hx hP⟩
  · rw [hp] at hent
    exact hent

/-- Two edges out of refined leaves join over the second's leaf `s`: `s` refined by `M` is below the
same bound when every point of `s` where `M` holds is a point of the first edge or of the second.
The joined edge is derived by the rule that derives the second, since both leave `s`. -/
theorem up_join_at {s t u : Ty} {P Q M : List Predicate} (hs : s.isRefined = false)
    (ht : t.isRefined = false) (hwu : u.WellFormed)
    (hM : ∀ x, T.inBase x s → Predicate.allHold (T.atom x) M = true →
      (T.inBase x t ∧ Predicate.allHold (T.atom x) P = true) ∨
        Predicate.allHold (T.atom x) Q = true)
    (h1 : Subtyping T (attachRefinements t (some P)) u)
    (h2 : Subtyping T (attachRefinements s (some Q)) u) :
    Subtyping T (attachRefinements s (some M)) u := by
  have hpQ := attachRefinements_peel hs (some Q)
  have hpM := attachRefinements_peel hs (some M)
  have hpts : ∀ x, T.inBase x s → Predicate.allHold (T.atom x) M = true →
      T.inBase x u.peel.1 ∧ Predicate.allHold (T.atom x) u.peel.2 = true := by
    intro x hx hm
    rcases hM x hx hm with ⟨hxt, hP⟩ | hQ
    · exact points_of_up ht h1 x hxt hP
    · exact points_of_up hs h2 x hx hQ
  rcases subtyping_peel_inv h2 with ⟨-, hb2⟩ | ⟨hd2, -⟩ <;> rw [hpQ] at *
  · refine subtyping_of_peel (attachRefinements_peel_self hs _) (Ty.peel_nil_self hwu)
      (by rw [hpM]; exact hb2) ?_
    rw [hpM]
    exact fun x hx hm => (hpts x hx hm).2
  · refine Subtyping.of_peel_at (by rw [hpM]; exact hd2) ?_
    rw [hpM]
    exact hpts

/-- At a positive merge, a point of the kept leaf where the merge keeps a narrower leaf's
refinements is a point of that leaf: the merge keeps them under the narrower leaf's own bound. -/
theorem inBase_of_keptBy {α β : Atom} {x : T.Point}
    (hrel : subtypeCheck freeAsk (atomTy α) (atomTy β) = true) (hx : T.inBase x (atomTy β))
    (hk : keptBy (T.atom x) true α.chainRank β.chainRank = true) : T.inBase x (atomTy α) := by
  -- Distinct atoms are related only along the `Int` chain.
  rcases α with (b | n | s | _) <;> rcases β with (b' | n' | s' | _) <;>
    (try cases b') <;>
    (try (simp [atomTy, subtypeCheck, Ty.peel] at hrel; done))
  all_goals simp only [atomTy, subtypeCheck, beq_iff_eq, decide_eq_true_eq] at hrel
  all_goals first
    | (subst hrel; exact hx)
    | exact hx
    | skip
  · -- `0..𝑛` below `Int`: the merge kept the range's refinements under its bound.
    simp only [Atom.chainRank, keptBy, ChainRank.keepsBy, ChainRank.lt, Bool.not_true,
      Bool.false_or, rankBound] at hk
    exact T.below_of_rangeBound hx hk
  · -- `0..𝑛` below `0..𝑛'`: a narrower range is kept under its bound, and an equal one shares its
    -- points.
    simp only [Atom.chainRank, keptBy, ChainRank.keepsBy, ChainRank.lt, rankBound] at hk
    by_cases hlt : n < n'
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_or] at hk
      exact T.below_of_rangeBound hx.1 hk
    · obtain rfl : n = n' := by omega
      exact hx

/-- A merged position of atoms bounds what both operands bound. A positive merge keeps the widest
leaf and joins the refinement sets over it, and keeps a narrower leaf's set under that leaf's bound
(`widenSlot`), so every point of the join is a point of one operand's type. A negative merge keeps
the narrowest leaf and appends the sets. -/
theorem bounds_atoms (pol above : Bool) {as bs : List Atom} {p q : List Predicate}
    {u ta tb tm : Ty} (hane : as ≠ []) (hbne : bs ≠ [])
    (hwu : u.WellFormed)
    (ha : coalesce pol (.mk as none none none (some p) wda) = .ok (some ta))
    (hb : coalesce pol (.mk bs none none none (some q) wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk as none none none (some p) wda)
      (.mk bs none none none (some q) wdb)) = .ok (some tm))
    (hba : bounds T above u ta) (hbb : bounds T above u tb) : bounds T above u tm := by
  obtain ⟨sa, hea, rfl, hnra, -⟩ := coalesce_atoms_ok pol ha
  obtain ⟨sb, heb, rfl, hnrb, -⟩ := coalesce_atoms_ok pol hb
  rw [merge_atoms_slot (has := hane) (hbs := hbne)] at hm
  obtain ⟨sm, hem, rfl, hnrm, -⟩ := coalesce_atoms_ok pol hm
  -- The union settles to an atom of one operand, and that operand settles to the same atom:
  -- each is related to the other in the polarity's direction, and atoms are antisymmetric.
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
  have hsm : sa = sm ∨ sb = sm := by
    rcases List.mem_append.mp hγ with hγa | hγb
    · exact .inl (hpick as sa hea (fun x hx => List.mem_append_left _ hx) ⟨γ, hγa, hγm⟩)
    · exact .inr (hpick bs sb heb (fun x hx => List.mem_append_right _ hx) ⟨γ, hγb, hγm⟩)
  -- The merged slot is a set `M`, read as the merge reads the two sides' (`slotRead_mergeSlot`).
  have hread := fun v => slotRead_mergeSlot v pol true (widestRank as) (some p) true
    (widestRank bs) (some q)
  obtain ⟨M, hMeq⟩ : ∃ M, mergeSlot pol true (widestRank as) (some p) true (widestRank bs)
      (some q) = some M := by
    rcases h : mergeSlot pol true (widestRank as) (some p) true (widestRank bs) (some q)
      with _ | M
    · have := hread (fun _ => false)
      rw [h] at this
      cases pol <;> simp [slotRead, contributed_shaped, mergeTruth] at this
    · exact ⟨M, rfl⟩
  rw [hMeq]
  simp only [hMeq, slotRead, contributed_shaped, Option.map_some, mergeTruth,
    Option.some.injEq] at hread
  cases above
  · -- Below both: the bound entails both sets, and a merge keeps at least one side's set whole,
    -- so it entails the merged one at the leaf the merge kept, through that leaf's own edge.
    simp only [bounds, Bool.false_eq_true, if_false] at hba hbb ⊢
    have hP := entails_of_down hnra hba
    have hQ := entails_of_down hnrb hbb
    have hboth : ∀ v, Predicate.allHold v p = true → Predicate.allHold v q = true →
        Predicate.allHold v M = true := by
      intro v hp hq
      rw [hread v, hp, hq]
      cases pol
      · simp [keptBy_false]
      · simpa using keptBy_or v true (widestRank as) (widestRank bs)
    rcases hsm with rfl | rfl
    · exact down_weaken hnra hwu hQ (fun v hp hq => hboth v hp hq) hba
    · exact down_weaken hnrb hwu hP (fun v hq hp => hboth v hp hq) hbb
  · simp only [bounds, if_true] at hba hbb ⊢
    cases pol
    · -- A meet above which the bound sits: the merged set entails the kept leaf's own.
      simp only [keptBy_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hread
      rcases hsm with rfl | rfl
      · refine up_strengthen hnra hwu (fun v hm => ?_) hba
        rw [hread v, Bool.and_eq_true] at hm
        exact hm.1
      · refine up_strengthen hnrb hwu (fun v hm => ?_) hbb
        rw [hread v, Bool.and_eq_true] at hm
        exact hm.2
    · -- A join: each side's leaf settles to its widest atom, which ranks the side, and a point of
      -- the kept leaf holding a narrower side's set is a point of that side's leaf.
      simp only [↓reduceIte] at hread
      obtain ⟨⟨α, hα, rfl⟩, htopa⟩ := atomShapes_singleton hea
      obtain ⟨⟨β, hβ, rfl⟩, htopb⟩ := atomShapes_singleton heb
      obtain ⟨-, htopm⟩ := atomShapes_singleton hem
      simp only [↓reduceIte] at htopa htopb htopm
      rw [widestRank_of_top hα htopa, widestRank_of_top hβ htopb] at hread
      rcases hsm with rfl | rfl
      · have hrel := htopm β (List.mem_append_right _ hβ)
        refine up_join_at hnra hnrb hwu (fun x hx hm => ?_) hbb hba
        rw [hread, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
        rcases hm with hm | hm
        · exact .inr hm.1
        · exact .inl ⟨inBase_of_keptBy hrel hx hm.2, hm.1⟩
      · have hrel := htopm α (List.mem_append_left _ hα)
        refine up_join_at hnrb hnra hwu (fun x hx hm => ?_) hba hbb
        rw [hread, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
        rcases hm with hm | hm
        · exact .inl ⟨inBase_of_keptBy hrel hx hm.2, hm.1⟩
        · exact .inr hm.1

/-! ## The function case

The domains merge at the flipped polarity and on the flipped side, since a function's domain runs
against the subtyping edge. That is what the second parameter is for: a `data` domain is invariant
and needs the bound carried both ways, which leastness alone does not supply.

A positive merge accumulates the alternatives rather than combining them, so the merged domain is
either an operand's outright or the two folded together; the `data` reading demands they materialize
alike and the `compute` reading folds
them. Either way the merged domain is one the induction hypothesis reaches. -/

theorem fn_bounds_edge (above : Bool) {n0 : Option String} {k : FunKind} {d0 c0 y : Ty}
    (h : bounds T above y (.fn n0 k d0 c0)) (hpy : y.peel.2 = []) :
    ∃ n1 du cu, y = .fn n1 k du cu ∧ bounds T (!above) du d0 ∧
      (k = .data → bounds T above du d0) ∧ bounds T above cu c0 := by
  cases above
  · obtain ⟨n1, n0', k', du, cu, d0', c0', rfl, heq, hdom, hinv, hcod⟩ :=
      fn_subtyping_edge (of_bounds_false h) hpy rfl (Or.inr rfl)
    cases heq
    exact ⟨n1, du, cu, rfl, bounds_true hdom, fun hk => bounds_false (hinv hk),
      bounds_false hcod⟩
  · obtain ⟨n0', n1, k', d0', c0', du, cu, heq, rfl, hdom, hinv, hcod⟩ :=
      fn_subtyping_edge (of_bounds_true h) rfl hpy (Or.inl rfl)
    cases heq
    exact ⟨n1, du, cu, rfl, bounds_false hdom, fun hk => bounds_true (hinv hk),
      bounds_true hcod⟩

theorem fn_bounds_of (above : Bool) {n0 n1 : Option String} {k : FunKind} {d0 c0 du cu : Ty}
    (hdom : bounds T (!above) du d0) (hinv : k = .data → bounds T above du d0)
    (hcod : bounds T above cu c0) :
    bounds T above (.fn n1 k du cu) (.fn n0 k d0 c0) := by
  cases above
  · exact bounds_false (fn_subtyping_of (of_bounds_true hdom) (fun hk => of_bounds_false (hinv hk))
      (of_bounds_false hcod))
  · exact bounds_true (fn_subtyping_of (of_bounds_false hdom) (fun hk => of_bounds_true (hinv hk))
      (of_bounds_true hcod))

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

theorem mergeFun_same (pol : Bool) {kf : KindMerge} (hkf : kf ≠ .conflict)
    (d₁ d₂ cod₁ cod₂ : CompactTy) :
    mergeFun pol (kf, d₁, cod₁) (kf, d₂, cod₂)
      = (kf, merge (!pol) d₁ d₂, merge pol cod₁ cod₂) := by
  rw [mergeFun, joinKind_idem]

/-- The `FunKind` a resolved kind slot materializes at, which
`coalesce_compact_go` writes as a literal at each of its arms. -/
def funKindOf : KindMerge → FunKind
  | .data => .data
  | _ => .compute

theorem bounds_fun (pol above : Bool) {k₁ k₂ : KindMerge} {d₁ d₂ cod₁ cod₂ : CompactTy}
    {p q : List Predicate} {u ta tb tm : Ty}
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hwu : u.WellFormed)
    (ihd : ∀ (above' : Bool) (tx ty' tz t : Ty),
      coalesce (!pol) d₁ = .ok (some tx) → coalesce (!pol) d₂ = .ok (some ty') →
      coalesce (!pol) (merge (!pol) d₁ d₂) = .ok (some tz) →
      t.WellFormed → bounds T above' t tx → bounds T above' t ty' → bounds T above' t tz)
    (ihc : ∀ (tx ty' tz t : Ty),
      coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
      coalesce pol (merge pol cod₁ cod₂) = .ok (some tz) →
      t.WellFormed → bounds T above t tx → bounds T above t ty' → bounds T above t tz)
    (ha : coalesce pol (.mk [] none none (some (k₁, d₁, cod₁)) (some p) wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k₂, d₂, cod₂)) (some q) wdb) = .ok (some tb))
    (hm : coalesce pol (merge pol (.mk [] none none (some (k₁, d₁, cod₁)) (some p) wda)
      (.mk [] none none (some (k₂, d₂, cod₂)) (some q) wdb)) = .ok (some tm))
    (hba : bounds T above u ta) (hbb : bounds T above u tb) : bounds T above u tm := by
  rw [merge_fn_slot] at hm
  -- Concrete kinds that disagree join to `conflict`, which has no type.
  have hkk : k₁ = k₂ := by
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> try rfl
    all_goals (exfalso; rw [mergeFun] at hm; exact coalesce_fun_conflict pol hm)
  subst hkk
  have hkf : k₁ ≠ .conflict := by rcases hk₁ with rfl | rfl <;> simp
  rw [mergeFun_same pol hkf] at hm
  -- Both operands, materialized.
  have hop : ∀ (d cod : CompactTy) (c : List Predicate) (t : Ty),
      ∀ wdc, coalesce pol (.mk [] none none (some (k₁, d, cod)) (some c) wdc) = .ok (some t) →
      ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
        t = attachRefinements (.fn none (funKindOf k₁) dt ct) (some c) := by
    intro d cod c t wdc ht
    rcases hk₁ with rfl | rfl
    · exact coalesce_fun_data_ok pol ht
    · exact coalesce_fun_compute_ok pol ht
  obtain ⟨D₁, C₁, hd₁, hc₁, rfl⟩ := hop d₁ cod₁ p ta _ ha
  obtain ⟨D₂, C₂, hd₂, hc₂, rfl⟩ := hop d₂ cod₂ q tb _ hb
  -- The merged slot: its codomain is the merged codomain and its domain is the merged
  -- domain, at both polarities and either kind — the domain is one position now, so a
  -- positive merge combines it like any other rather than accumulating alternatives.
  obtain ⟨Dm, Cm, hDm, hCm, rfl⟩ :
      ∃ dt ct, coalesce (!pol) (merge (!pol) d₁ d₂) = .ok (some dt) ∧
        coalesce pol (merge pol cod₁ cod₂) = .ok (some ct) ∧
        tm = attachRefinements (.fn none (funKindOf k₁) dt ct)
          (mergeRefinements pol (some p) (some q)) := by
    rcases hk₁ with rfl | rfl
    · exact coalesce_fun_data_ok pol (by simpa using hm)
    · exact coalesce_fun_compute_ok pol (by simpa using hm)
  -- The refinement half, and the edge's three parts.
  rw [bounds_attach_iff above (by simp [Ty.isRefined]) rfl hwu] at hba hbb
  rw [bounds_attach_iff above (by simp [Ty.isRefined]) rfl hwu]
  refine ⟨?_, refinementsBound_merge pol above rfl rfl hba.2 hbb.2⟩
  have hpu : u.peel.1.peel.2 = [] := by rw [Ty.peel_fst_peel]
  obtain ⟨n1, Du, Cu, hueq, hdoma, hinva, hcoda⟩ := fn_bounds_edge above hba.1 hpu
  obtain ⟨n1', Du', Cu', hueq', hdomb, hinvb, hcodb⟩ := fn_bounds_edge above hbb.1 hpu
  rw [hueq] at hueq'
  cases hueq'
  rw [hueq]
  have hwup : u.peel.1.WellFormed := Ty.WellFormed.peel_fst hwu
  rw [hueq] at hwup
  have hwDu : Du.WellFormed := hwup.fn_domain
  have hwCu : Cu.WellFormed := hwup.fn_codomain
  refine fn_bounds_of above ?_ ?_ (ihc C₁ C₂ Cm Cu hc₁ hc₂ hCm hwCu hcoda hcodb)
  · exact ihd (!above) D₁ D₂ Dm Du hd₁ hd₂ hDm hwDu hdoma hdomb
  · intro hkd
    have hkd' : k₁ = .data := by
      rcases hk₁ with rfl | rfl
      · rfl
      · exact absurd hkd (by simp [funKindOf])
    exact ihd above D₁ D₂ Dm Du hd₁ hd₂ hDm hwDu (hinva hkd) (hinvb hkd)

/-! ## The lemma, assembled

Fuel on the summed size, as `coalesce_monotone`. `coalesce_shape` pins each materializing operand to
one of the atom, record, variant, and function shapes, and this time what refutes a mismatched
pairing is the merge rather than the order: it leaves both slots populated and `combine` refuses two
contributions, so twelve of the
sixteen cases close on `merge_shape_agrees`. -/

/-- A position with content carries a refinement slot; `wellFormed` says so, and every
case reads the slot as a set. -/
theorem wellFormed_refs {as : List Atom} {r v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × CompactTy × CompactTy)} {c : Option (List Predicate)}
    (hw : wellFormed (.mk as r v f c wd) = true)
    (hcontent : as ≠ [] ∨ r ≠ none ∨ v ≠ none ∨ f ≠ none) : ∃ ps, c = some ps := by
  rcases c with _ | ps
  · exfalso
    rw [wellFormed.eq_def] at hw
    simp only [Bool.and_eq_true] at hw
    rcases hcontent with h | h | h | h <;> simp_all
  · exact ⟨ps, rfl⟩

theorem bounds_merge : ∀ (n : Nat) (pol above : Bool) (a b : CompactTy) (u : Ty),
    sizeOf a + sizeOf b < n → concrete a = true → concrete b = true → u.WellFormed →
    ∀ (ta tb tm : Ty),
      coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
      coalesce pol (merge pol a b) = .ok (some tm) →
      bounds T above u ta → bounds T above u tb → bounds T above u tm := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol above a b u hfuel hga hgb hwu ta tb tm ha hb hm hba hbb
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    -- `concrete`, projected onto a shared keyed payload, as the keyed cases want it.
    have hkeyed : ∀ (ma mb : List (FieldKey × CompactTy)),
        wellFormedKeys ma (ma.map Prod.fst) = true → wellFormedKeys mb (mb.map Prod.fst) = true →
        kindResolvedKeys ma (ma.map Prod.fst) = true →
        kindResolvedKeys mb (mb.map Prod.fst) = true →
        sizeOf ma + sizeOf mb < n →
        ∀ (k : FieldKey) (v w : CompactTy) (tv tw tvw t : Ty),
          ma.lookup k = some v → mb.lookup k = some w →
          coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
          coalesce pol (merge pol v w) = .ok (some tvw) →
          t.WellFormed → bounds T above t tv → bounds T above t tw → bounds T above t tvw := by
      intro ma mb hwa hwb hka hkb hsz k v w tv tw tvw t hv hw hcv hcw hcvw hwt hbv hbw
      have hsv := lookup_sizeOf hv
      have hsw := lookup_sizeOf hw
      refine ih pol above v w t (by omega) ?_ ?_ hwt tv tw tvw hcv hcw hcvw hbv hbw
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwa k (mem_keys_of_lookup hv) v hv,
          kindResolvedKeys_iff.mp hka k (mem_keys_of_lookup hv) v hv⟩
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwb k (mem_keys_of_lookup hw) w hw,
          kindResolvedKeys_iff.mp hkb k (mem_keys_of_lookup hw) w hw⟩
    rcases coalesce_shape pol ha with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨ma, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨mb, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    -- atoms / atoms
    · simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨p, rfl⟩ := wellFormed_refs hga.1 (Or.inl hane)
      obtain ⟨q, rfl⟩ := wellFormed_refs hgb.1 (Or.inl hbne)
      exact bounds_atoms pol above hane hbne hwu ha hb hm hba hbb
    -- atoms / record, variant, function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- record / atoms
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- record / record
    · obtain ⟨hwka, hkka⟩ := concrete_record_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_record_keys hgb
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨p, rfl⟩ := wellFormed_refs hga.1 (Or.inr (Or.inl (by simp)))
      obtain ⟨q, rfl⟩ := wellFormed_refs hgb.1 (Or.inr (Or.inl (by simp)))
      rw [wellFormed.eq_def] at hga hgb
      simp only [Bool.and_eq_true] at hga hgb
      exact bounds_record pol above hga.1.1.1.1.2 hgb.1.1.1.1.2 hwu
        (hkeyed ma mb hwka hwkb hkka hkkb hsz) ha hb hm hba hbb
    -- record / variant, function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / atoms, record
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- variant / variant
    · obtain ⟨hwka, hkka⟩ := concrete_variant_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_variant_keys hgb
      have hsz : sizeOf ma + sizeOf mb < n := by simp at hfuel; omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨p, rfl⟩ := wellFormed_refs hga.1 (Or.inr (Or.inr (Or.inl (by simp))))
      obtain ⟨q, rfl⟩ := wellFormed_refs hgb.1 (Or.inr (Or.inr (Or.inl (by simp))))
      rw [wellFormed.eq_def] at hga hgb
      simp only [Bool.and_eq_true] at hga hgb
      exact bounds_variant pol above hga.1.1.1.2.2 hgb.1.1.1.2.2 hwu
        (hkeyed ma mb hwka hwkb hkka hkkb hsz) ha hb hm hba hbb
    -- variant / function
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / atoms, record, variant
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    · exact absurd (merge_shape_agrees pol hm) (by simp_all)
    -- function / function
    · obtain ⟨k₁, d₁, cod₁⟩ := ga
      obtain ⟨k₂, d₂, cod₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      simp only [concrete, Bool.and_eq_true] at hga hgb
      obtain ⟨p, rfl⟩ := wellFormed_refs hga.1 (Or.inr (Or.inr (Or.inr (by simp))))
      obtain ⟨q, rfl⟩ := wellFormed_refs hgb.1 (Or.inr (Or.inr (Or.inr (by simp))))
      refine bounds_fun pol above hk₁ hk₂ hwu (fun above' tx ty' tz t h1 h2 h3 hwt hb1 hb2 =>
        ih (!pol) above' d₁ d₂ t (by simp at hfuel; omega) hgd₁ hgd₂ hwt tx ty' tz
          h1 h2 h3 hb1 hb2)
        (fun tx ty' tz t h1 h2 h3 hwt hb1 hb2 =>
          ih pol above cod₁ cod₂ t (by simp at hfuel; omega) hgc₁ hgc₂ hwt tx ty' tz
            h1 h2 h3 hb1 hb2)
        ha hb hm hba hbb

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

/-- An unpinned kind slot materializes by the `compute` reading, which is the
same branch of `funShapes` — the default is in the match, not in a second rule. -/
theorem funShapes_unknown_eq_compute (pol : Bool) (ds cod : CompactTy)
    (c : Option (List Predicate)) :
    funShapes pol (.mk [] none none (some (.unknown, ds, cod)) c wd)
      = funShapes pol (.mk [] none none (some (.compute, ds, cod)) c wd) := by
  rw [funShapes, funShapes]
  simp

theorem coalesce_fun_unknown_ok (pol : Bool) {d cod : CompactTy} {c : Option (List Predicate)}
    {wd : Option TupleWidth} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some (.unknown, d, cod)) c wd) = .ok (some ty)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      ty = attachRefinements (.fn none .compute dt ct) c := by
  refine coalesce_fun_compute_ok pol (wd := wd) ?_
  rw [coalesce_fun_only] at h ⊢
  rw [← funShapes_unknown_eq_compute]
  exact h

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
    rcases coalesce_shape pol hc with ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, ⟨m, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨g, rfl⟩⟩
    · obtain ⟨s, -, rfl, hnrs, hws⟩ := coalesce_atoms_ok pol hc
      exact attachRefinements_wellFormed hnrs hws c
    · rw [wellFormed.eq_def] at hw
      simp only [Bool.and_eq_true] at hw
      obtain ⟨hwk, hndk⟩ := hw.1.1.1
      obtain ⟨base, rfl, hnr, hne, hkind, -, hbw, hnp, -⟩ := coalesce_record_view pol hndk hc
      refine attachRefinements_wellFormed hnr (product_wellFormed ?_ hnp fun k t hpa => ?_) c
      · obtain ⟨k0, hk0⟩ := exists_mem_keys hne
        rw [hkind k0 hk0]
        rfl
      · obtain ⟨w, hwlk, hcw⟩ := hbw k t hpa
        have hdw : depth w < depth (CompactTy.mk [] (some m) none none c wd) :=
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
both operands bound is bounded by the merge, which the function case consumes; it is not leastness,
since at a positive
merge leastness is about upper bounds and that is about lower ones. -/

/-- **Leastness, over types.** A type above both operands is above the merge at a
positive position, and one below both is below it at a negative one — over every well-formed type,
with no position standing in for it, in every theory.

`Ty.WellFormed` is the same invariant transitivity and reflexivity assume: uniquely-keyed records
and variants, without which the find-first rules and the equality
short-circuit disagree.

The statement is the same with tuple widths in the model, and it covers every width the merge
materializes: a closed tuple bounded by `u` fixes `u`'s width when `u` is closed, so both operands
are closed at that width and so is the merge (`TupleWidth.merge_eq_exactly`). Two closed tuples of
different widths have no merge at either polarity; the width conflicts and the merge does not
materialize. -/
theorem merge_is_least_type (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T pol u ta) (h2 : bounds T pol u tb) : bounds T pol u tm :=
  bounds_merge (sizeOf a + sizeOf b + 1) pol pol a b u (by omega) hga hgb hwu
    ta tb tm ha hb hm h1 h2

/-- Leastness spelled with `Subtyping` at each polarity, which is `MergeIsLeastAt`'s
statement over one candidate. -/
theorem merge_is_least_type_pos {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed)
    (ha : coalesce true a = .ok (some ta)) (hb : coalesce true b = .ok (some tb))
    (hm : coalesce true (merge true a b) = .ok (some tm))
    (h1 : Subtyping T ta u) (h2 : Subtyping T tb u) : Subtyping T tm u :=
  of_bounds_true
    (merge_is_least_type true hga hgb hwu ha hb hm (bounds_true h1) (bounds_true h2))

theorem merge_is_least_type_neg {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed)
    (ha : coalesce false a = .ok (some ta)) (hb : coalesce false b = .ok (some tb))
    (hm : coalesce false (merge false a b) = .ok (some tm))
    (h1 : Subtyping T u ta) (h2 : Subtyping T u tb) : Subtyping T u tm :=
  of_bounds_false
    (merge_is_least_type false hga hgb hwu ha hb hm (bounds_false h1) (bounds_false h2))

/-! ## The sample, as a theorem

`MaterializedMergeIsABound.lean`'s sample states leastness as `MergeIsLeastAt` over a pool of candidate bounds.
Every candidate is a `wellFormed` position's materialization, so `coalesce_wellFormed` makes it a
well-formed type and `merge_is_least_type` applies to it: the sample's
leastness line is a corollary rather than a measurement. -/

theorem pool_wellFormed : ∀ u ∈ pool, u.WellFormed := by
  intro u hu
  obtain ⟨pol, t, hwt, hct⟩ := mem_pool hu
  exact coalesce_wellFormed (depth t + 1) pol t u (by omega) hwt hct

theorem merge_is_least_at_of_concrete (pol : Bool) {a b : CompactTy}
    (hga : concrete a = true) (hgb : concrete b = true) :
    MergeIsLeastAt pol a b = true := by
  rw [MergeIsLeastAt]
  rcases ha : coalesce pol a with ea | oa
  · rfl
  rcases oa with _ | ta
  · rfl
  rcases hb : coalesce pol b with eb | ob
  · rfl
  rcases ob with _ | tb
  · rfl
  rcases hm : coalesce pol (merge pol a b) with em | om
  · rfl
  rcases om with _ | tm
  · rfl
  refine List.all_eq_true.mpr fun u hu => ?_
  have hwu := pool_wellFormed u hu
  cases pol
  · by_cases hcond : (subtypeCheck freeAsk u ta && subtypeCheck freeAsk u tb) = true
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
      have hsub := subtypeCheck_of_subtyping freeAsk_decides
        (merge_is_least_type_neg hga hgb hwu ha hb hm
          (subtyping_of_subtypeCheck freeAsk_decides _ _ h1)
          (subtyping_of_subtypeCheck freeAsk_decides _ _ h2))
      simp [hsub]
    · simp [hcond]
  · by_cases hcond : (subtypeCheck freeAsk ta u && subtypeCheck freeAsk tb u) = true
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
      have hsub := subtypeCheck_of_subtyping freeAsk_decides
        (merge_is_least_type_pos hga hgb hwu ha hb hm
          (subtyping_of_subtypeCheck freeAsk_decides _ _ h1)
          (subtyping_of_subtypeCheck freeAsk_decides _ _ h2))
      simp [hsub]
    · simp [hcond]

/-- The sample's leastness line, proved rather than evaluated: no gated pair of the sample has a
candidate bound the merge fails to sit under. -/
theorem leastness_failures_eq_nil :
    ((cases concrete).filter fun c => !MergeIsLeastAt c.1 c.2.1 c.2.2) = [] := by
  refine List.filter_eq_nil_iff.mpr fun c hc => ?_
  obtain ⟨pol, a, b⟩ := c
  obtain ⟨hga, hgb⟩ := mem_cases hc
  simp [merge_is_least_at_of_concrete pol hga hgb]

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
