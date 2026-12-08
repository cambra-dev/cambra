import CclFormal.Ty

/-!
# The solver's polar merge and its algebra

This module defines `CompactTy`, fixed-polarity merge, representation equivalence and absorption.
Its correspondence with Rust and the hypotheses of its algebraic laws are specified in
`formal/design.md`, "The polar merge". The model omits solver state and several function-slot
fields; its equivalence is not equality of complete Rust compact types.
Rust retains a Pi binder name with `a.name.or(b.name)`, which depends on operand order.
Refinement references use `Name::PiBound` indices, so the surviving spelling is unobservable
to that binding representation and is omitted from this model.

`merge_comm` and `merge_assoc` apply at either polarity. Idempotence requires `wellFormed`.
`foldMerge_perm` fixes the seed and permutes the remaining contributions; `foldMerge_dup`
requires a well-formed repeated contribution. Least-absorber results concern `absorbedBy`,
not the independently defined `Subtyping` relation.
-/

namespace CclFormal

/-- Mirror of `compact.rs :: AtomKey` (concrete fragment — `ChanDom` excluded,
the same adjudication as `Ty`'s exclusion of pipeline transients). -/
inductive Atom where
  | prim (b : BaseTy)
  | uintRange (n : Nat)
  | source (s : String)
  | txn
deriving Repr, DecidableEq

/-- Mirror of `compact.rs :: KindMerge`: the flat semilattice
`unknown < {data, compute} < conflict`. `unknown` is a kind variable nothing pinned — the identity,
since nothing *required* a kind there — and `conflict` is the absorbing state a bad kind meeting
leaves behind (coalesce turns it into an
error; it never materializes). -/
inductive KindMerge where
  | data | compute | conflict | unknown
deriving Repr, DecidableEq

/-! ## The refinement slot

`compact.rs`'s `refinements` is an `Option<RefinementSet>`, and the two states are distinct. `none`
is "no refinement contribution here" and merges as the identity — a hole, or a bare variable whose
content is its identity alone — while `some []` is a *value* that guarantees nothing, which is
absorbing under the positive intersect. Collapsing them makes a bare variable erase the refinements
a sibling bound established, which is why the slot carries the same sentinel the
shape slots do. -/

/-- The refinement slot's merge: `none` is the identity, and two present sets
intersect at a positive position and unite at a negative one
(`merge_refinements`). -/
def mergeRefinements (pol : Bool) : Option (List Predicate) → Option (List Predicate) → Option
    (List Predicate)
  | none, c => c
  | c, none => c
  | some p1, some p2 => some (if pol then p1.filter (p2.contains ·) else p1 ++ p2)

/-- The refinements a side contributes to a merge, given whether it names a shape (`own`) and
whether the other side does (`other`), as Rust's `CompactType::contributed_refinements`. At a
positive position, a side naming no shape contributes none beside a side that names one. Coalesce
materializes such a position from the other side's shape and drops the variables this side stands
for, so its refinements describe none of the type's values. The test reads `own` first, so a side
naming a shape reduces to its own refinements whatever the polarity. -/
def contributed (pol own other : Bool) (c : Option (List Predicate)) : Option (List Predicate) :=
  if !own && pol && other then none else c

/-- A side naming a shape contributes its refinements. -/
theorem contributed_shaped (pol other : Bool) (c : Option (List Predicate)) :
    contributed pol true other c = c := rfl

/-- The refinement slot's merge between two positions, `s1` and `s2` saying whether each names a
shape. -/
def mergeSlot (pol s1 : Bool) (c1 : Option (List Predicate)) (s2 : Bool)
    (c2 : Option (List Predicate)) : Option (List Predicate) :=
  mergeRefinements pol (contributed pol s1 s2 c1) (contributed pol s2 s1 c2)

theorem mergeRefinements_none_left (pol : Bool) (c : Option (List Predicate)) :
    mergeRefinements pol none c = c := rfl

theorem mergeRefinements_none_right (pol : Bool) (c : Option (List Predicate)) :
    mergeRefinements pol c none = c := by
  cases c <;> rfl

/-- Set-semantic equality on the refinement slot, mirroring `RefinementSet`. -/
def refinementsEquiv : Option (List Predicate) → Option (List Predicate) → Bool
  | none, none => true
  | some p1, some p2 => p1.all (p2.contains ·) && p2.all (p1.contains ·)
  | _, _ => false

/-- `refinementsEquiv`, read as mutual membership. -/
theorem refinementsEquiv_iff {p q : List Predicate} :
    refinementsEquiv (some p) (some q) = true ↔ (∀ x ∈ p, x ∈ q) ∧ ∀ x ∈ q, x ∈ p := by
  simp only [refinementsEquiv, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]

theorem refinementsEquiv_refl (c : Option (List Predicate)) : refinementsEquiv c c = true := by
  rcases c with _ | p
  · rfl
  · exact refinementsEquiv_iff.mpr ⟨fun _ h => h, fun _ h => h⟩

theorem refinementsEquiv_symm {a b : Option (List Predicate)} (h : refinementsEquiv a b = true) :
    refinementsEquiv b a = true := by
  rcases a with _ | p <;> rcases b with _ | q
  · rfl
  · exact absurd h (by simp [refinementsEquiv])
  · exact absurd h (by simp [refinementsEquiv])
  · exact refinementsEquiv_iff.mpr (refinementsEquiv_iff.mp h).symm

theorem refinementsEquiv_trans {a b c : Option (List Predicate)} (hab : refinementsEquiv a b = true)
    (hbc : refinementsEquiv b c = true) : refinementsEquiv a c = true := by
  rcases a with _ | p <;> rcases b with _ | q <;> rcases c with _ | r
  case none.none.none => rfl
  case some.some.some =>
    obtain ⟨hpq, hqp⟩ := refinementsEquiv_iff.mp hab
    obtain ⟨hqr, hrq⟩ := refinementsEquiv_iff.mp hbc
    exact refinementsEquiv_iff.mpr ⟨fun x hx => hqr x (hpq x hx), fun x hx => hqp x (hrq x hx)⟩
  -- Every remaining case has one side `none` and the other `some`, which
  -- `refinementsEquiv` refuses.
  all_goals simp_all [refinementsEquiv]

/-- The two present-set cases, read as membership: what every law below reduces
to once the `none` identity arms are out of the way. -/
private theorem mergeRefinements_mem (pol : Bool) (p q : List Predicate) (x : Predicate) :
    (x ∈ (mergeRefinements pol (some p) (some q)).getD [] ↔
      if pol then x ∈ p ∧ x ∈ q else x ∈ p ∨ x ∈ q) := by
  cases pol <;>
    simp only [mergeRefinements, Bool.false_eq_true, reduceIte, Option.getD_some, List.mem_append,
      List.mem_filter, List.contains_iff_mem]

theorem mergeRefinements_comm (pol : Bool) (a b : Option (List Predicate)) :
    refinementsEquiv (mergeRefinements pol a b) (mergeRefinements pol b a) = true := by
  rcases a with _ | p <;> rcases b with _ | q <;>
    first
    | exact refinementsEquiv_refl _
    | skip
  cases pol <;>
    simp only [mergeRefinements, Bool.false_eq_true, reduceIte] <;>
    refine refinementsEquiv_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [List.mem_append, List.mem_filter, List.contains_iff_mem] at hx ⊢ <;>
    first
    | exact hx.symm
    | exact ⟨hx.2, hx.1⟩

theorem mergeRefinements_idem (pol : Bool) (a : Option (List Predicate)) :
    refinementsEquiv (mergeRefinements pol a a) a = true := by
  rcases a with _ | p
  · rfl
  cases pol <;>
    simp only [mergeRefinements, Bool.false_eq_true, reduceIte] <;>
    refine refinementsEquiv_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [List.mem_append, List.mem_filter, List.contains_iff_mem] at hx ⊢ <;>
    first
    | exact hx.elim id id
    | exact Or.inl hx
    | exact hx.1
    | exact ⟨hx, hx⟩

theorem mergeRefinements_assoc (pol : Bool) (a b c : Option (List Predicate)) :
    refinementsEquiv (mergeRefinements pol (mergeRefinements pol a b) c)
      (mergeRefinements pol a (mergeRefinements pol b c)) = true := by
  rcases a with _ | p <;> rcases b with _ | q <;> rcases c with _ | r <;>
    first
    | exact refinementsEquiv_refl _
    | skip
  cases pol <;>
    simp only [mergeRefinements, Bool.false_eq_true, reduceIte] <;>
    refine refinementsEquiv_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [List.mem_append, List.mem_filter, List.contains_iff_mem] at hx ⊢ <;>
    first
    | exact or_assoc.mp hx
    | exact or_assoc.mpr hx
    | exact and_assoc.mp hx
    | exact and_assoc.mpr hx

theorem mergeRefinements_congr_left (pol : Bool) {a a' : Option (List Predicate)}
    (b : Option (List Predicate)) (h : refinementsEquiv a a' = true) :
    refinementsEquiv (mergeRefinements pol a b) (mergeRefinements pol a' b) = true := by
  rcases a with _ | p <;> rcases a' with _ | p'
  · exact refinementsEquiv_refl _
  · exact absurd h (by simp [refinementsEquiv])
  · exact absurd h (by simp [refinementsEquiv])
  rcases b with _ | q
  · exact h
  obtain ⟨hpp, hpp'⟩ := refinementsEquiv_iff.mp h
  cases pol <;>
    simp only [mergeRefinements, Bool.false_eq_true, reduceIte] <;>
    refine refinementsEquiv_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp only [List.mem_append, List.mem_filter, List.contains_iff_mem] at hx ⊢
  · exact hx.imp (hpp x) id
  · exact hx.imp (hpp' x) id
  · exact ⟨hpp x hx.1, hx.2⟩
  · exact ⟨hpp' x hx.1, hx.2⟩

theorem mergeSlot_comm (pol s1 s2 : Bool) (c1 c2 : Option (List Predicate)) :
    refinementsEquiv (mergeSlot pol s1 c1 s2 c2) (mergeSlot pol s2 c2 s1 c1) = true :=
  mergeRefinements_comm pol _ _

theorem mergeSlot_idem (pol s : Bool) (c : Option (List Predicate)) :
    refinementsEquiv (mergeSlot pol s c s c) c = true := by
  have h : contributed pol s s c = c := by cases pol <;> cases s <;> rfl
  rw [mergeSlot, h]
  exact mergeRefinements_idem pol c

/-- Merging names a shape where either operand does, so a slot merged first is a side naming a
shape exactly when one of its operands names one. Every order then drops the refinements of the
sides naming no shape, unless no side names one. -/
theorem mergeSlot_assoc (pol s1 s2 s3 : Bool) (c1 c2 c3 : Option (List Predicate)) :
    refinementsEquiv (mergeSlot pol (s1 || s2) (mergeSlot pol s1 c1 s2 c2) s3 c3)
      (mergeSlot pol s1 c1 (s2 || s3) (mergeSlot pol s2 c2 s3 c3)) = true := by
  cases pol <;> cases s1 <;> cases s2 <;> cases s3 <;>
    simp only [mergeSlot, contributed, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, Bool.or_true, Bool.or_false, Bool.false_eq_true, reduceIte,
      mergeRefinements_none_left, mergeRefinements_none_right] <;>
    first
    | exact refinementsEquiv_refl _
    | exact mergeRefinements_assoc _ _ _ _

theorem mergeSlot_congr_left (pol s1 s2 : Bool) {c1 c1' : Option (List Predicate)}
    (c2 : Option (List Predicate)) (h : refinementsEquiv c1 c1' = true) :
    refinementsEquiv (mergeSlot pol s1 c1 s2 c2) (mergeSlot pol s1 c1' s2 c2) = true := by
  unfold mergeSlot contributed
  by_cases hc : (!s1 && pol && s2) = true
  · simp only [hc, reduceIte]
    exact refinementsEquiv_refl _
  · simp only [hc, Bool.false_eq_true, reduceIte]
    exact mergeRefinements_congr_left pol _ h

/-- The kind join at the head of `CompactFun::merge`: `unknown` is the identity
(nothing *required* a kind on that side, so the other side's answer stands), `conflict` is
absorbing, a kind meeting itself is itself, and the two concrete kinds are incomparable — neither
reading stands in for the other. One operation
for both polarities. -/
def joinKind : KindMerge → KindMerge → KindMerge
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .unknown, k => k
  | k, .unknown => k
  | k1, k2 => if k1 == k2 then k1 else .conflict

theorem joinKind_comm (a b : KindMerge) : joinKind a b = joinKind b a := by
  cases a <;> cases b <;> rfl

theorem joinKind_assoc (a b c : KindMerge) :
    joinKind (joinKind a b) c = joinKind a (joinKind b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem joinKind_idem (a : KindMerge) : joinKind a a = a := by
  cases a <;> rfl

/-! ## The tuple width

A tuple contributes its positions to the record slot and its width to this one, mirroring
`compact.rs`'s `TupleWidth` (`src/ccl/design/type-inference.md`, "Tuple width"). The key sets
already merge as the positions do, so the width is the fact the record slot cannot carry: whether
the listed positions are all of the tuple's.

The model's `conflict` carries no payload. Rust's `Conflict` keeps the first two widths found to
have no merge, which only the diagnostic reads; the encoder drops them. -/

/-- Mirror of `compact.rs :: TupleWidth`. `exactly n` is a closed tuple of `n` positions;
`atLeast listed closed` is an open tuple listing `listed` positions, with `closed` the closed width
a positive merge joined under it. -/
inductive TupleWidth where
  | exactly (n : Nat)
  | atLeast (listed : Nat) (closed : Option Nat)
  | conflict
deriving Repr, DecidableEq

/-- Mirror of `TupleWidth::merge`. A negative merge is the meet of the types the widths come
from: an open width meets a closed one at least as wide as the closed one, and two open widths
meet at the longer, keeping a closed width only when both recorded the same one. A positive merge joins, except that two closed widths that differ have no
join, so an open width records the closed width joined under it and a second, different closed
width conflicts whatever order the three arrive in. `conflict` absorbs at both polarities. -/
def TupleWidth.merge (pol : Bool) : TupleWidth → TupleWidth → TupleWidth
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .exactly m, .exactly n => if m = n then .exactly m else .conflict
  | .atLeast p c, .atLeast q d =>
      if pol then
        if c = none ∨ d = none ∨ c = d then .atLeast (min p q) (c.or d) else .conflict
      else .atLeast (max p q) (if c = d then c else none)
  | .exactly n, .atLeast p c =>
      if pol then
        if c = none ∨ c = some n then .atLeast (min n p) (some n) else .conflict
      else if p ≤ n then .exactly n else .conflict
  | .atLeast p c, .exactly n =>
      if pol then
        if c = none ∨ c = some n then .atLeast (min n p) (some n) else .conflict
      else if p ≤ n then .exactly n else .conflict

theorem TupleWidth.merge_comm (pol : Bool) (a b : TupleWidth) : a.merge pol b = b.merge pol a := by
  rcases a with m | ⟨p, _ | c⟩ | _ <;> rcases b with n | ⟨q, _ | d⟩ | _ <;> cases pol <;>
    simp only [merge, Bool.false_eq_true, if_true, if_false, Option.or] <;>
    (repeat' split) <;> simp_all [Nat.min_comm, Nat.max_comm] <;> omega

theorem TupleWidth.merge_idem (pol : Bool) (a : TupleWidth) : a.merge pol a = a := by
  rcases a with m | ⟨p, _ | c⟩ | _ <;> cases pol <;> simp [merge]

/-- A merge distributes over a conditional operand, which is what lets the associativity proof
reduce an inner merge before the outer one inspects it. -/
theorem TupleWidth.merge_ite_left (pol : Bool) {p : Prop} [Decidable p] (x y z : TupleWidth) :
    (if p then x else y).merge pol z = if p then x.merge pol z else y.merge pol z := by
  by_cases h : p <;> simp [h]

theorem TupleWidth.merge_ite_right (pol : Bool) {p : Prop} [Decidable p] (x y z : TupleWidth) :
    z.merge pol (if p then x else y) = if p then z.merge pol x else z.merge pol y := by
  by_cases h : p <;> simp [h]

theorem TupleWidth.merge_assoc (pol : Bool) (a b c : TupleWidth) :
    (a.merge pol b).merge pol c = a.merge pol (b.merge pol c) := by
  rcases a with m | ⟨p, _ | c1⟩ | _ <;> rcases b with n | ⟨q, _ | c2⟩ | _ <;>
    rcases c with o | ⟨r, _ | c3⟩ | _ <;> cases pol <;>
    simp only [merge.eq_1, merge.eq_2, merge.eq_3, merge.eq_4, merge.eq_5, merge.eq_6,
      merge_ite_left, merge_ite_right, Bool.false_eq_true, if_true, if_false, Option.or,
      Nat.min_def, Nat.max_def, reduceCtorEq, Option.some.injEq, or_false, false_or] <;>
    (repeat' split) <;> (try subst_vars) <;> (try simp_all) <;> (try omega)

/-- The width slot's merge: `none`, a position no tuple contributed to, is the identity. -/
def mergeWidth (pol : Bool) : Option TupleWidth → Option TupleWidth → Option TupleWidth
  | none, w => w
  | w, none => w
  | some a, some b => some (a.merge pol b)

theorem mergeWidth_comm (pol : Bool) (a b : Option TupleWidth) :
    mergeWidth pol a b = mergeWidth pol b a := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [mergeWidth, TupleWidth.merge_comm]

theorem mergeWidth_idem (pol : Bool) (a : Option TupleWidth) : mergeWidth pol a a = a := by
  rcases a with _ | a <;> simp [mergeWidth, TupleWidth.merge_idem]

theorem mergeWidth_assoc (pol : Bool) (a b c : Option TupleWidth) :
    mergeWidth pol (mergeWidth pol a b) c = mergeWidth pol a (mergeWidth pol b c) := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [mergeWidth, TupleWidth.merge_assoc]

/-- Compact atoms, optional keyed shapes, an optional function, a refinement contribution and a
tuple width.
A function contains one domain and one codomain. In optional slots, `none` is absence,
not a populated slot with empty content. See `formal/design.md`, "The polar merge". -/
inductive CompactTy where
  | mk (atoms : List Atom)
       (recF : Option (List (FieldKey × CompactTy)))
       (varT : Option (List (FieldKey × CompactTy)))
       (fn : Option (KindMerge × CompactTy × CompactTy))
       (refinements : Option (List Predicate))
       (width : Option TupleWidth)
deriving Repr

namespace CompactTy

/-- Whether a position names a shape (`CompactType::shapes` is not zero): an atom, a record, a
variant or a function. A position naming none stands for variables alone. -/
def namesShape : CompactTy → Bool
  | .mk atoms recF varT fn _ _ => !atoms.isEmpty || recF.isSome || varT.isSome || fn.isSome

/-- `sizeOf` of a looked-up payload is below the map's. -/
theorem lookup_sizeOf {m : List (FieldKey × CompactTy)} {k : FieldKey} {w : CompactTy}
    (h : m.lookup k = some w) : sizeOf w < sizeOf m := by
  induction m with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rw [List.lookup] at h
    split at h
    · cases h
      cases hd
      simp
      omega
    · have := ih h
      cases hd
      simp
      omega

/-! ## Representation equivalence

Compare modeled fields only; see `formal/design.md`, "Why the model carries `CompactTy` at all".
-/

mutual

/-- Atoms and refinements compare by membership; maps compare by lookup;
function kind, domain and codomain compare componentwise; the tuple width, which belongs to the
record slot, compares by equality alongside it. This is representation
equivalence, not a subtype test or equality of full Rust solver state. -/
def equiv : CompactTy → CompactTy → Bool
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 =>
    a1.all (a2.contains ·) && a2.all (a1.contains ·)
      && ((match r1, r2 with
          | none, none => true
          | some m1, some m2 =>
            subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)
          | _, _ => false)
          && wd1 == wd2)
      && (match v1, v2 with
          | none, none => true
          | some m1, some m2 =>
            subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)
          | _, _ => false)
      && (match f1, f2 with
          | none, none => true
          | some (k1, d1, c1), some (k2, d2, c2) =>
            k1 == k2 && equiv d1 d2 && equiv c1 c2
          | _, _ => false)
      && refinementsEquiv c1 c2
termination_by a b => (sizeOf a + sizeOf b, 0)

/-- Keyed containment over a key worklist: every key in `ks` resolves in both
maps to `equiv` payloads. Driven by `lookup` on **both** sides (not the peeled entry), so a shadowed
duplicate binding is unobservable — mirroring `BTreeMap`, which cannot hold one. `equiv` calls it
with `ks = m1.map Prod.fst`
in both directions. -/
def subtypeKeys (m1 m2 : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h1 : m1.lookup k, h2 : m2.lookup k with
     | some v, some w => equiv v w
     | _, _ => false)
      && subtypeKeys m1 m2 ks
termination_by ks => (sizeOf m1 + sizeOf m2, ks.length)
decreasing_by
  · have hv := lookup_sizeOf h1
    have hw := lookup_sizeOf h2
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

end

/-! ## Function domains

The function slot contains one recursively merged domain. There is no separate
domain-alternative list or domain-deduplication operation in this model.
-/

/-! ## The merge -/

mutual

/-- Mirror of `CompactType::merge` (concrete fragment). `pol` is the polarity:
positive merges are joins (types union, refinements/record-keys intersect, variant
tags union), negative merges are meets (the duals). The refinement slots merge through
`mergeSlot`, so at a positive merge a side naming no shape contributes no refinements beside one
that names a shape. -/
def merge (pol : Bool) : CompactTy → CompactTy → CompactTy
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 =>
    .mk (a1 ++ a2)
        (match r1, r2 with
         | none, r | r, none => r
         | some m1, some m2 =>
           some
             (if pol then intersectMap pol m1 m2
              else unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone)))
        (match v1, v2 with
         | none, v | v, none => v
         | some m1, some m2 =>
           some
             (if pol then unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone)
              else intersectMap pol m1 m2))
        (match f1, f2 with
         | none, f | f, none => f
         | some s1, some s2 => some (mergeFun pol s1 s2))
        (mergeSlot pol (CompactTy.mk a1 r1 v1 f1 c1 wd1).namesShape c1
          (CompactTy.mk a2 r2 v2 f2 c2 wd2).namesShape c2)
        (mergeWidth pol wd1 wd2)
termination_by a b => sizeOf a + sizeOf b

/-- Keyed merge, intersecting keys (records at positive polarity, variants at
negative): keep only keys present on both sides, payloads merged at the outer
polarity (covariant depth — `merge_keyed` with `intersect_keys = true`). -/
def intersectMap (pol : Bool) :
    List (FieldKey × CompactTy) → List (FieldKey × CompactTy) → List (FieldKey × CompactTy)
  | [], _ => []
  | (k, v) :: rest, m2 =>
    match h : m2.lookup k with
    | some w => (k, merge pol v w) :: intersectMap pol rest m2
    | none => intersectMap pol rest m2
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  · have := lookup_sizeOf h
    simp
    omega
  · simp
    omega
  · simp
    omega

/-- The `m1`-side of the key-uniting merge (records at negative polarity,
variants at positive — `merge_keyed` with `intersect_keys = false`): every key of `m1`, merged with
`m2`'s payload when present. The full union appends `m2`'s leftover keys: `unionMapGo pol m1 m2 ++
m2.filter (·.1 ∉ keys m1)` —
see [`unionMap`]. -/
def unionMapGo (pol : Bool) :
    List (FieldKey × CompactTy) → List (FieldKey × CompactTy) → List (FieldKey × CompactTy)
  | [], _ => []
  | (k, v) :: rest, m2 =>
    (k,
      match h : m2.lookup k with
      | some w => merge pol v w
      | none => v)
      :: unionMapGo pol rest m2
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  · have := lookup_sizeOf h
    simp
    omega
  · simp
    omega

/-- Merge kinds, domains at opposite polarity, and codomains at the current polarity.
The kind does not select the domain operation. A conflicting kind retains its merged children.
Rust's disagreement and diagnostic fields are omitted; see `formal/design.md`,
"The fn slot holds one domain". -/
def mergeFun (pol : Bool) :
    KindMerge × CompactTy × CompactTy → KindMerge × CompactTy × CompactTy → KindMerge ×
      CompactTy × CompactTy
  | (k1, d1, c1), (k2, d2, c2) =>
    (joinKind k1 k2, merge (!pol) d1 d2, merge pol c1 c2)
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp; omega)



end

/-- Keyed merge, uniting keys: keys of either side, payloads merged where both
are present. (Defined outside the mutual block — it makes no recursive call of its own, and the
well-founded measure cannot see through a same-size wrapper;
`merge` inlines this same expression.) -/
def unionMap (pol : Bool) (m1 m2 : List (FieldKey × CompactTy)) :
    List (FieldKey × CompactTy) :=
  unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone)

/-! ## The refinement slot of a merge -/

/-- A position's refinement slot. -/
def refinementSlot : CompactTy → Option (List Predicate)
  | .mk _ _ _ _ c _ => c

/-- A merge names a shape where either operand does: atoms concatenate, and a shape slot is
present where either operand's is. -/
theorem namesShape_merge (pol : Bool) (a b : CompactTy) :
    (merge pol a b).namesShape = (a.namesShape || b.namesShape) := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
  have happ : (a1 ++ a2).isEmpty = (a1.isEmpty && a2.isEmpty) := by cases a1 <;> rfl
  rw [merge.eq_def]
  rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> rcases v1 with _ | _ <;>
    rcases v2 with _ | _ <;> rcases f1 with _ | _ <;> rcases f2 with _ | _ <;>
    cases h1 : a1.isEmpty <;> cases h2 : a2.isEmpty <;>
    simp [namesShape, happ, h1, h2]

theorem refinementSlot_merge (pol : Bool) (a b : CompactTy) :
    (merge pol a b).refinementSlot =
      mergeSlot pol a.namesShape a.refinementSlot b.namesShape b.refinementSlot := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
  rw [merge.eq_def]
  rfl

-- A position naming no shape beside one naming `Int`: a positive merge keeps `Int`'s refinements
-- alone, in either order, and a negative merge keeps both sides'. Two positions naming no shape
-- join their refinement sets.
private def shapeless (c : List Predicate) : CompactTy := .mk [] none none none (some c) none
private def refinedInt (c : List Predicate) : CompactTy :=
  .mk [.prim .int] none none none (some c) none
#guard refinementsEquiv
  (merge true (shapeless [.var "p"]) (refinedInt [.var "p", .var "q"])).refinementSlot
  (some [.var "p", .var "q"])
#guard refinementsEquiv
  (merge true (refinedInt [.var "p", .var "q"]) (shapeless [.var "p"])).refinementSlot
  (some [.var "p", .var "q"])
#guard refinementsEquiv
  (merge false (shapeless [.var "r"]) (refinedInt [.var "q"])).refinementSlot
  (some [.var "q", .var "r"])
#guard refinementsEquiv
  (merge true (shapeless [.var "p"]) (shapeless [.var "p", .var "r"])).refinementSlot
  (some [.var "p"])

/-! ## Pointwise readings

Everything below reasons about maps through `lookup` — the merged maps are characterized pointwise
(`intersectMap_lookup`, `unionMap_lookup`), and `subtypeKeys` unfolds to a per-key statement
(`subtypeKeys_iff`), so the set-level proofs never
touch the association-list representation again. -/

/-- A `lookup` hit means the key occurs in the key list. -/
theorem mem_keys_of_lookup {m : List (FieldKey × CompactTy)} {k : FieldKey} {v : CompactTy}
    (h : m.lookup k = some v) : k ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rw [List.lookup] at h
    split at h
    · rename_i heq
      simp at heq
      simp [heq]
    · simp only [List.map_cons, List.mem_cons]
      exact Or.inr (ih h)

/-- A key in the key list has a `lookup` hit. -/
theorem lookup_of_mem_keys {m : List (FieldKey × CompactTy)} {k : FieldKey}
    (h : k ∈ m.map Prod.fst) : (m.lookup k).isSome := by
  induction m with
  | nil => simp at h
  | cons hd tl ih =>
    rw [List.lookup]
    split
    · simp
    · rename_i hne
      simp at hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hne
      · exact ih h

/-- `subtypeKeys`, read per key. -/
theorem subtypeKeys_iff {m1 m2 : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    subtypeKeys m1 m2 ks = true ↔
      ∀ k ∈ ks, ∃ v w, m1.lookup k = some v ∧ m2.lookup k = some w ∧ equiv v w = true := by
  induction ks with
  | nil => simp [subtypeKeys]
  | cons k ks ih =>
    rw [subtypeKeys, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhead, htail⟩ k' hk'
      rcases List.mem_cons.mp hk' with h | h
      · subst h
        split at hhead
        · rename_i v w h1 h2
          exact ⟨v, w, h1, h2, hhead⟩
        · exact absurd hhead (by simp)
      · exact htail k' h
    · intro h
      obtain ⟨v, w, h1, h2, hvw⟩ := h k (by simp)
      refine ⟨?_, fun k' hk' => h k' (by simp [hk'])⟩
      split
      · rename_i v' w' h1' h2'
        rw [h1] at h1'
        rw [h2] at h2'
        cases h1'
        cases h2'
        exact hvw
      · rename_i hno
        exact (hno v w (by rw [h1]) (by rw [h2])).elim

/-! ## `equiv` is an equivalence relation -/

theorem equiv_refl : (t : CompactTy) → equiv t t = true
  | .mk a r v f c wd => by
    have hmap : ∀ (m : List (FieldKey × CompactTy)), sizeOf m < sizeOf (CompactTy.mk a r v f c wd) →
        subtypeKeys m m (m.map Prod.fst) = true := by
      intro m hm
      rw [subtypeKeys_iff]
      intro k hk
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
      have hsz : sizeOf w < sizeOf (CompactTy.mk a r v f c wd) :=
        Nat.lt_trans (lookup_sizeOf hw) hm
      exact ⟨w, w, hw, hw, equiv_refl w⟩
    rw [equiv.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, by simp⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [List.all_eq_true]
    · simp [List.all_eq_true]
    · rcases r with _ | m
      · rfl
      · have hm : sizeOf m < sizeOf (CompactTy.mk a (some m) v f c wd) := by
          simp
          omega
        simp [hmap m hm]
    · rcases v with _ | m
      · rfl
      · have hm : sizeOf m < sizeOf (CompactTy.mk a r (some m) f c wd) := by
          simp
          omega
        simp [hmap m hm]
    · rcases f with _ | ⟨k, d, cod⟩
      · rfl
      · have hszd : sizeOf d < sizeOf (CompactTy.mk a r v (some (k, d, cod)) c wd) := by
          simp
          omega
        have hszc : sizeOf cod < sizeOf (CompactTy.mk a r v (some (k, d, cod)) c wd) := by
          simp
          omega
        simp [equiv_refl d, equiv_refl cod]
    · exact refinementsEquiv_refl c
termination_by t => sizeOf t
decreasing_by all_goals omega

/-- Unfolded, pointwise reading of the map clause both `equiv` map slots use. -/
theorem mapClause_iff {m1 m2 : List (FieldKey × CompactTy)} :
    (subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)) = true ↔
      (∀ k, (m1.lookup k).isSome ↔ (m2.lookup k).isSome) ∧
        (∀ k v w, m1.lookup k = some v → m2.lookup k = some w → equiv v w = true)
          ∧ ∀ k v w, m1.lookup k = some v → m2.lookup k = some w → equiv w v = true := by
  rw [Bool.and_eq_true, subtypeKeys_iff, subtypeKeys_iff]
  constructor
  · intro ⟨h12, h21⟩
    refine ⟨fun k => ?_, fun k v w hv hw => ?_, fun k v w hv hw => ?_⟩
    · constructor
      · intro h1
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨_, w, _, hw, _⟩ := h12 k (mem_keys_of_lookup hv)
        simp [hw]
      · intro h2
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
        obtain ⟨_, v, _, hv, _⟩ := h21 k (mem_keys_of_lookup hw)
        simp [hv]
    · obtain ⟨v', w', hv', hw', hvw⟩ := h12 k (mem_keys_of_lookup hv)
      rw [hv] at hv'
      rw [hw] at hw'
      cases hv'
      cases hw'
      exact hvw
    · obtain ⟨w', v', hw', hv', hwv⟩ := h21 k (mem_keys_of_lookup hw)
      rw [hv] at hv'
      rw [hw] at hw'
      cases hv'
      cases hw'
      exact hwv
  · intro ⟨hdom, hfwd, hbwd⟩
    constructor
    · intro k hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hdom k).mp (by simp [hv]))
      exact ⟨v, w, hv, hw, hfwd k v w hv hw⟩
    · intro k hk
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hdom k).mpr (by simp [hw]))
      exact ⟨w, v, hw, hv, hbwd k v w hv hw⟩

theorem equiv_symm : (a b : CompactTy) → equiv a b = true → equiv b a = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 => by
    intro h
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hr⟩, hv⟩, hf⟩, hc⟩ := h
    rw [equiv.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩, ?_⟩, refinementsEquiv_symm hc⟩
    · rcases r1 with _ | m1 <;> rcases r2 with _ | m2 <;> simp_all
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> simp_all
    · rcases f1 with _ | ⟨k1, d1, cod1⟩ <;> rcases f2 with _ | ⟨k2, d2, cod2⟩
      · rfl
      · simp at hf
      · simp at hf
      · simp only [Bool.and_eq_true] at hf
        obtain ⟨⟨hk, hd⟩, hcod⟩ := hf
        simp only [Bool.and_eq_true]
        have hszc : sizeOf cod2 + sizeOf cod1 <
            sizeOf (CompactTy.mk a2 r2 v2 (some (k2, d2, cod2)) c2 wd2) +
              sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) := by
          simp
          omega
        have hszd : sizeOf d2 + sizeOf d1 <
            sizeOf (CompactTy.mk a2 r2 v2 (some (k2, d2, cod2)) c2 wd2) +
              sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) := by
          simp
          omega
        refine ⟨⟨?_, equiv_symm d1 d2 hd⟩, equiv_symm cod1 cod2 hcod⟩
        · simp at hk
          simp [hk]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals omega

theorem equiv_trans : (a b c : CompactTy) → equiv a b = true → equiv b c = true → equiv a c = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2, .mk a3 r3 v3 f3 c3 wd3 => by
    intro hab hbc
    rw [equiv.eq_def] at hab hbc
    simp only [Bool.and_eq_true] at hab hbc
    obtain ⟨⟨⟨⟨⟨hab1, hab2⟩, habr⟩, habv⟩, habf⟩, habc⟩ := hab
    obtain ⟨⟨⟨⟨⟨hbc1, hbc2⟩, hbcr⟩, hbcv⟩, hbcf⟩, hbcc⟩ := hbc
    rw [equiv.eq_def]
    simp only [Bool.and_eq_true]
    have hsub : ∀ {α : Type} [inst : DecidableEq α] (x y z : List α),
        (x.all (y.contains ·)) = true → (y.all (z.contains ·)) = true →
          (x.all (z.contains ·)) = true := by
      intro α _ x y z hxy hyz
      simp only [List.all_eq_true] at *
      intro p hp
      have h1 := hxy p hp
      simp only [List.contains_iff_mem] at h1 ⊢
      have h2 := hyz _ h1
      simpa using h2
    have hmapTrans : ∀ (m1 m2 m3 : List (FieldKey × CompactTy)),
        sizeOf m1 < sizeOf (CompactTy.mk a1 r1 v1 f1 c1 wd1) →
        sizeOf m3 < sizeOf (CompactTy.mk a3 r3 v3 f3 c3 wd3) →
        (subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)) = true →
        (subtypeKeys m2 m3 (m2.map Prod.fst) && subtypeKeys m3 m2 (m3.map Prod.fst)) = true →
        (subtypeKeys m1 m3 (m1.map Prod.fst) && subtypeKeys m3 m1 (m3.map Prod.fst)) = true := by
      intro m1 m2 m3 hs1 hs3 h12 h23
      rw [mapClause_iff] at h12 h23 ⊢
      obtain ⟨hdom12, hfwd12, hbwd12⟩ := h12
      obtain ⟨hdom23, hfwd23, hbwd23⟩ := h23
      refine ⟨fun k => (hdom12 k).trans (hdom23 k), fun k x z hx hz => ?_, fun k x z hx hz => ?_⟩
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hdom12 k).mp (by simp [hx]))
        have hxy := hfwd12 k x y hx hy
        have hyz := hfwd23 k y z hy hz
        have hszx : sizeOf x < sizeOf (CompactTy.mk a1 r1 v1 f1 c1 wd1) :=
          Nat.lt_trans (lookup_sizeOf hx) hs1
        have hszz : sizeOf z < sizeOf (CompactTy.mk a3 r3 v3 f3 c3 wd3) :=
          Nat.lt_trans (lookup_sizeOf hz) hs3
        exact equiv_trans x y z hxy hyz
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hdom12 k).mp (by simp [hx]))
        have hzy := hbwd23 k y z hy hz
        have hyx := hbwd12 k x y hx hy
        have hszx : sizeOf x < sizeOf (CompactTy.mk a1 r1 v1 f1 c1 wd1) :=
          Nat.lt_trans (lookup_sizeOf hx) hs1
        have hszz : sizeOf z < sizeOf (CompactTy.mk a3 r3 v3 f3 c3 wd3) :=
          Nat.lt_trans (lookup_sizeOf hz) hs3
        exact equiv_trans z y x hzy hyx
    refine ⟨⟨⟨⟨⟨hsub a1 a2 a3 hab1 hbc1, hsub a3 a2 a1 hbc2 hab2⟩, ?_⟩, ?_⟩, ?_⟩,
      refinementsEquiv_trans habc hbcc⟩
    · refine ⟨?_, ?_⟩
      rotate_left
      · simp only [beq_iff_eq] at habr hbcr ⊢
        exact habr.2.trans hbcr.2
      replace habr := habr.1
      replace hbcr := hbcr.1
      rcases r1 with _ | m1 <;> rcases r2 with _ | m2 <;> rcases r3 with _ | m3 <;>
        first
        | rfl
        | (simp at habr; done)
        | (simp at hbcr; done)
        | (exact hmapTrans m1 m2 m3 (by simp; omega) (by simp; omega) habr hbcr)
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> rcases v3 with _ | m3 <;>
        first
        | rfl
        | (simp at habv; done)
        | (simp at hbcv; done)
        | (exact hmapTrans m1 m2 m3 (by simp; omega) (by simp; omega) habv hbcv)
    · rcases f1 with _ | ⟨k1, d1, cod1⟩ <;> rcases f2 with _ | ⟨k2, d2, cod2⟩ <;>
        rcases f3 with _ | ⟨k3, d3, cod3⟩ <;>
        first
        | rfl
        | (simp at habf; done)
        | (simp at hbcf; done)
        | skip
      simp only [Bool.and_eq_true] at habf hbcf
      obtain ⟨⟨habk, habd⟩, habcod⟩ := habf
      obtain ⟨⟨hbck, hbcd⟩, hbccod⟩ := hbcf
      simp only [Bool.and_eq_true]
      have hszc : sizeOf cod1 + sizeOf cod3 <
          sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) +
            sizeOf (CompactTy.mk a3 r3 v3 (some (k3, d3, cod3)) c3 wd3) := by
        simp
        omega
      have hszd : sizeOf d1 + sizeOf d3 <
          sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) +
            sizeOf (CompactTy.mk a3 r3 v3 (some (k3, d3, cod3)) c3 wd3) := by
        simp
        omega
      refine ⟨⟨?_, equiv_trans d1 d2 d3 habd hbcd⟩, equiv_trans cod1 cod2 cod3 habcod hbccod⟩
      · simp at habk hbck
        simp [habk, hbck]
termination_by a _ c => sizeOf a + sizeOf c
decreasing_by all_goals omega


/-- Equivalent positions name a shape alike: `equiv` compares the atoms by membership, so one list
is empty where the other is, and it refuses a shape slot present on one side only. -/
theorem namesShape_of_equiv : (a b : CompactTy) → equiv a b = true → a.namesShape = b.namesShape
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2, h => by
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, ⟨hr, -⟩⟩, hv⟩, hf⟩, -⟩ := h
    have ha : a1.isEmpty = a2.isEmpty := by
      rcases a1 with _ | ⟨x, xs⟩ <;> rcases a2 with _ | ⟨y, ys⟩
      · rfl
      · simp at h2
      · simp at h1
      · rfl
    have hr' : r1.isSome = r2.isSome := by
      rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> simp_all
    have hv' : v1.isSome = v2.isSome := by
      rcases v1 with _ | _ <;> rcases v2 with _ | _ <;> simp_all
    have hf' : f1.isSome = f2.isSome := by
      rcases f1 with _ | _ <;> rcases f2 with _ | _ <;> simp_all
    simp only [namesShape, ha, hr', hv', hf']

/-! ## Pointwise readings of the merged maps -/

/-- `intersectMap`, read through `lookup`: defined exactly when both sides have
the key, payload the merge of the two firsts. -/
theorem intersectMap_lookup {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {k : FieldKey} :
    (intersectMap pol m1 m2).lookup k =
      match m1.lookup k, m2.lookup k with
      | some v, some w => some (merge pol v w)
      | _, _ => none := by
  induction m1 with
  | nil => simp [intersectMap, List.lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    rw [intersectMap]
    rcases h2 : m2.lookup k' with _ | w'
    · rcases hk : k == k' with _ | _
      · rw [List.lookup_cons]
        simp only [hk, ih]
      · have : k = k' := by simpa using hk
        subst this
        rw [ih, List.lookup_cons]
        simp [h2]
    · rcases hk : k == k' with _ | _
      · rw [List.lookup_cons, List.lookup_cons]
        simp only [hk, ih]
      · have : k = k' := by simpa using hk
        subst this
        rw [List.lookup_cons, List.lookup_cons]
        simp [h2]

/-- `unionMapGo`, read through `lookup`: defined exactly on `m1`'s keys,
payload merged with `m2`'s when present. -/
theorem unionMapGo_lookup {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {k : FieldKey} :
    (unionMapGo pol m1 m2).lookup k =
      match m1.lookup k, m2.lookup k with
      | some v, some w => some (merge pol v w)
      | some v, none => some v
      | none, _ => none := by
  induction m1 with
  | nil => simp [unionMapGo, List.lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    rw [unionMapGo, List.lookup_cons, List.lookup_cons]
    rcases hk : k == k' with _ | _
    · simp only [ih]
    · have : k = k' := by simpa using hk
      subst this
      rcases h2 : m2.lookup k with _ | w' <;> simp

/-- Looking up in the `m2` leftovers (keys absent from `m1`): the filter
predicate depends only on the key, so the first `k`-entry survives exactly
when `m1` lacks `k`. -/
theorem lookup_filter_leftover {m1 m2 : List (FieldKey × CompactTy)} {k : FieldKey} :
    (m2.filter (fun kw => (m1.lookup kw.1).isNone)).lookup k =
      if (m1.lookup k).isNone then m2.lookup k else none := by
  induction m2 with
  | nil => simp [List.lookup]
  | cons hd tl ih =>
    obtain ⟨k', w'⟩ := hd
    rw [List.filter_cons]
    rcases h1 : (m1.lookup k').isNone with _ | _
    · simp only [Bool.false_eq_true, if_false, ih]
      rcases hk : k == k' with _ | _
      · rw [List.lookup_cons]
        simp [hk]
      · have : k = k' := by simpa using hk
        subst this
        rw [List.lookup_cons]
        simp [h1]
    · simp only [if_true]
      rw [List.lookup_cons, List.lookup_cons]
      rcases hk : k == k' with _ | _
      · simp only [ih]
      · have : k = k' := by simpa using hk
        subst this
        simp [h1]

/-- `unionMap`, read through `lookup`. -/
theorem unionMap_lookup {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {k : FieldKey} :
    (unionMap pol m1 m2).lookup k =
      match m1.lookup k, m2.lookup k with
      | some v, some w => some (merge pol v w)
      | some v, none => some v
      | none, some w => some w
      | none, none => none := by
  rw [unionMap, List.lookup_append, unionMapGo_lookup, lookup_filter_leftover]
  rcases h1 : m1.lookup k with _ | v <;> rcases h2 : m2.lookup k with _ | w <;> simp

/-- The merge leaves a slot absent only when both operands do: the atom lists
concatenate, each shape slot takes the other side's when one is the identity, and the refinement
slots merge. What a slot *holds* is the polarity's question; that
it is populated at all is not. -/
theorem merge_slots (pol : Bool) (a1 a2 : List Atom)
    (r1 r2 v1 v2 : Option (List (FieldKey × CompactTy)))
    (f1 f2 : Option (KindMerge × CompactTy × CompactTy)) (c1 c2 : Option (List Predicate)) :
    ∃ r v f, merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2)
        = .mk (a1 ++ a2) r v f
          (mergeSlot pol (CompactTy.mk a1 r1 v1 f1 c1 wd1).namesShape c1
            (CompactTy.mk a2 r2 v2 f2 c2 wd2).namesShape c2) (mergeWidth pol wd1 wd2) ∧
      (r = none ↔ r1 = none ∧ r2 = none) ∧ (v = none ↔ v1 = none ∧ v2 = none) ∧
      (f = none ↔ f1 = none ∧ f2 = none) := by
  rw [merge.eq_def]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
  · rcases r1 with _ | m1 <;> rcases r2 with _ | m2 <;> simp
  · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> simp
  · rcases f1 with _ | g1 <;> rcases f2 with _ | g2 <;> simp

/-! ## The merge algebra: commutativity -/

/-- Symmetry of the Boolean comparison, including its false result. -/
theorem equiv_comm_bool (x y : CompactTy) : equiv x y = equiv y x := by
  rcases h : equiv y x with _ | _
  · rcases h' : equiv x y with _ | _
    · rfl
    · rw [equiv_symm x y h'] at h
      exact h
  · exact equiv_symm y x h

/-- `subtypeKeys` is reflexive on any map (shadowed duplicates are unobservable). -/
theorem subtypeKeys_self (m : List (FieldKey × CompactTy)) : subtypeKeys m m (m.map Prod.fst) = true
    := by
  rw [subtypeKeys_iff]
  intro k hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
  exact ⟨v, v, hv, hv, equiv_refl v⟩

/-- The function-slot equivalence, as a `Prop` (the shape `equiv`'s fn clause
checks, lifted off the Bool so case analyses stay readable). -/
def FunEquiv : KindMerge × CompactTy × CompactTy → KindMerge × CompactTy × CompactTy →
    Prop
  | (k1, d1, c1), (k2, d2, c2) =>
    k1 = k2
      ∧ equiv d1 d2 = true
      ∧ equiv c1 c2 = true

/-- `FunEquiv` is exactly `equiv`'s fn clause. -/
theorem funClause_of_funEquiv {s1 s2 : KindMerge × CompactTy × CompactTy}
    (h : FunEquiv s1 s2) :
    (s1.1 == s2.1
      && equiv s1.2.1 s2.2.1
      && equiv s1.2.2 s2.2.2) = true := by
  obtain ⟨k1, d1, c1⟩ := s1
  obtain ⟨k2, d2, c2⟩ := s2
  obtain ⟨hk, hd, hc⟩ := h
  subst hk
  simp only [Bool.and_eq_true]
  refine ⟨⟨by simp, ?_⟩, hc⟩
  rcases d1 with _ | x <;> rcases d2 with _ | y <;> simp_all

mutual

theorem merge_comm (pol : Bool) : (a b : CompactTy) → equiv (merge pol a b) (merge pol b a) = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 => by
    -- Pointwise commutativity of the two keyed merges, packaged with the size
    -- bounds the recursive calls need.
    have hinter : ∀ (p : Bool) (m1 m2 : List (FieldKey × CompactTy)),
        (∀ x y k, m1.lookup k = some x → m2.lookup k = some y →
          equiv (merge p x y) (merge p y x) = true) →
        (subtypeKeys (intersectMap p m1 m2) (intersectMap p m2 m1)
            ((intersectMap p m1 m2).map Prod.fst) &&
          subtypeKeys (intersectMap p m2 m1) (intersectMap p m1 m2)
            ((intersectMap p m2 m1).map Prod.fst)) = true := by
      intro p m1 m2 hcomm
      rw [mapClause_iff]
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [intersectMap_lookup, intersectMap_lookup]
        rcases m1.lookup k with _ | v <;> rcases m2.lookup k with _ | w <;> simp
      · rw [intersectMap_lookup] at hx hy
        rcases h1 : m1.lookup k with _ | v <;> rcases h2 : m2.lookup k with _ | w <;>
            rw [h1, h2] at hx hy <;> dsimp only at hx hy
        · exact absurd hx (by simp)
        · exact absurd hx (by simp)
        · exact absurd hx (by simp)
        · cases hx
          cases hy
          exact hcomm v w k h1 h2
      · rw [intersectMap_lookup] at hx hy
        rcases h1 : m1.lookup k with _ | v <;> rcases h2 : m2.lookup k with _ | w <;>
            rw [h1, h2] at hx hy <;> dsimp only at hx hy
        · exact absurd hx (by simp)
        · exact absurd hx (by simp)
        · exact absurd hx (by simp)
        · cases hx
          cases hy
          exact equiv_symm _ _ (hcomm v w k h1 h2)
    have hunion : ∀ (p : Bool) (m1 m2 : List (FieldKey × CompactTy)),
        (∀ x y k, m1.lookup k = some x → m2.lookup k = some y →
          equiv (merge p x y) (merge p y x) = true) →
        (subtypeKeys (unionMap p m1 m2) (unionMap p m2 m1)
            ((unionMap p m1 m2).map Prod.fst) &&
          subtypeKeys (unionMap p m2 m1) (unionMap p m1 m2)
            ((unionMap p m2 m1).map Prod.fst)) = true := by
      intro p m1 m2 hcomm
      rw [mapClause_iff]
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [unionMap_lookup, unionMap_lookup]
        rcases m1.lookup k with _ | v <;> rcases m2.lookup k with _ | w <;> simp
      · rw [unionMap_lookup] at hx hy
        rcases h1 : m1.lookup k with _ | v <;> rcases h2 : m2.lookup k with _ | w <;>
            rw [h1, h2] at hx hy <;> dsimp only at hx hy
        · exact absurd hx (by simp)
        · cases hx
          cases hy
          exact equiv_refl _
        · cases hx
          cases hy
          exact equiv_refl _
        · cases hx
          cases hy
          exact hcomm v w k h1 h2
      · rw [unionMap_lookup] at hx hy
        rcases h1 : m1.lookup k with _ | v <;> rcases h2 : m2.lookup k with _ | w <;>
            rw [h1, h2] at hx hy <;> dsimp only at hx hy
        · exact absurd hx (by simp)
        · cases hx
          cases hy
          exact equiv_refl _
        · cases hx
          cases hy
          exact equiv_refl _
        · cases hx
          cases hy
          exact equiv_symm _ _ (hcomm v w k h1 h2)
    rw [merge.eq_def, merge.eq_def, equiv.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, by simp [mergeWidth_comm]⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      intro x hx
      exact hx.symm
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      intro x hx
      exact hx.symm
    · rcases r1 with _ | m1 <;> rcases r2 with _ | m2
      · rfl
      · simp [subtypeKeys_self]
      · simp [subtypeKeys_self]
      · have hpay : ∀ x y k, m1.lookup k = some x → m2.lookup k = some y →
            equiv (merge pol x y) (merge pol y x) = true := by
          intro x y k hx hy
          have hszx := lookup_sizeOf hx
          have hszy := lookup_sizeOf hy
          exact merge_comm pol x y
        cases pol
        · simpa [unionMap] using hunion false m1 m2 hpay
        · simpa [unionMap] using hinter true m1 m2 hpay
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2
      · rfl
      · simp [subtypeKeys_self]
      · simp [subtypeKeys_self]
      · have hpay : ∀ x y k, m1.lookup k = some x → m2.lookup k = some y →
            equiv (merge pol x y) (merge pol y x) = true := by
          intro x y k hx hy
          have hszx := lookup_sizeOf hx
          have hszy := lookup_sizeOf hy
          exact merge_comm pol x y
        cases pol
        · simpa [unionMap] using hinter false m1 m2 hpay
        · simpa [unionMap] using hunion true m1 m2 hpay
    · rcases f1 with _ | ⟨k1, d1, cod1⟩ <;> rcases f2 with _ | ⟨k2, d2, cod2⟩
      · rfl
      · simpa using funClause_of_funEquiv (s1 := (k2, d2, cod2)) (s2 := (k2, d2, cod2))
          ⟨rfl, equiv_refl d2, equiv_refl cod2⟩
      · simpa using funClause_of_funEquiv (s1 := (k1, d1, cod1)) (s2 := (k1, d1, cod1))
          ⟨rfl, equiv_refl d1, equiv_refl cod1⟩
      · have hsz : sizeOf (k1, d1, cod1) + sizeOf (k2, d2, cod2) <
            sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) +
              sizeOf (CompactTy.mk a2 r2 v2 (some (k2, d2, cod2)) c2 wd2) := by
          simp
          omega
        simpa using funClause_of_funEquiv
          (mergeFun_comm pol (k1, d1, cod1) (k2, d2, cod2))
    · exact mergeSlot_comm pol _ _ c1 c2
termination_by a b => (sizeOf a + sizeOf b, 1)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

theorem mergeFun_comm (pol : Bool) : (s1 s2 : KindMerge × CompactTy × CompactTy) →
    FunEquiv (mergeFun pol s1 s2) (mergeFun pol s2 s1)
  | (k1, d1, c1), (k2, d2, c2) => by
    have hszd : sizeOf d1 + sizeOf d2 < sizeOf (k1, d1, c1) + sizeOf (k2, d2, c2) := by
      simp
      omega
    have hszc : sizeOf c1 + sizeOf c2 < sizeOf (k1, d1, c1) + sizeOf (k2, d2, c2) := by
      simp
      omega
    rw [mergeFun, mergeFun]
    exact ⟨joinKind_comm k1 k2, merge_comm (!pol) d1 d2, merge_comm pol c1 c2⟩
termination_by a b => (sizeOf a + sizeOf b, 0)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

end

/-! ## Depth

`depth` bounds the child recursion used by materialization. Independently,
`merge_depth_le` proves that merging cannot exceed the larger operand depth.
The current materializer recurses into one function domain, not a folded alternative list.
-/

mutual

/-- Nesting depth: one for the position, plus the deepest child. Atoms and refinements
do not nest, so they do not count. -/
def depth : CompactTy → Nat
  | .mk _ recF varT fn _ _ =>
    1 + Nat.max (optMapDepth recF) (Nat.max (optMapDepth varT) (optFnDepth fn))

def optMapDepth : Option (List (FieldKey × CompactTy)) → Nat
  | none => 0
  | some m => mapDepth m

def mapDepth : List (FieldKey × CompactTy) → Nat
  | [] => 0
  | (_, w) :: rest => Nat.max (depth w) (mapDepth rest)

def optFnDepth : Option (KindMerge × CompactTy × CompactTy) → Nat
  | none => 0
  | some (_, d, cod) => Nat.max (depth d) (depth cod)

end

/-! ### Reading `depth` -/

theorem depth_pos (t : CompactTy) : 1 ≤ depth t := by
  rcases t with ⟨a, r, v, f, c, wd⟩
  rw [depth]
  omega

theorem le_mapDepth {m : List (FieldKey × CompactTy)} {p : FieldKey × CompactTy} (h : p ∈ m) :
    depth p.2 ≤ mapDepth m := by
  induction m with
  | nil => exact absurd h (by simp)
  | cons hd tl ih =>
    rw [mapDepth]
    rcases List.mem_cons.mp h with h' | h'
    · rcases hd with ⟨k, w⟩
      rw [h']
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (by rcases hd with ⟨k, w⟩; exact Nat.le_max_right _ _)

theorem mapDepth_le {m : List (FieldKey × CompactTy)} {b : Nat}
    (h : ∀ p ∈ m, depth p.2 ≤ b) : mapDepth m ≤ b := by
  induction m with
  | nil => simp [mapDepth]
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    rw [mapDepth]
    exact Nat.max_le.mpr ⟨h (k, w) (by simp), ih fun p hp => h p (by simp [hp])⟩

/-- A resolved key names a real binding. Over an arbitrary key type, since the
model looks keys up in `Ty`-valued and `CompactTy`-valued maps alike. -/
theorem mem_of_lookup {α β} [BEq α] [LawfulBEq α] {m : List (α × β)} {k : α} {w : β}
    (h : m.lookup k = some w) : (k, w) ∈ m := by
  induction m with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rw [List.lookup] at h
    split at h
    · rename_i heq
      cases h
      rcases hd with ⟨k', w'⟩
      simp only [beq_iff_eq] at heq
      rw [heq]
      simp
    · exact List.mem_cons.mpr (Or.inr (ih h))

/-- Every entry of `intersectMap` is a merge of one from each side. -/
theorem mem_intersectMap {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)}
    {p : FieldKey × CompactTy}
    (hp : p ∈ intersectMap pol m1 m2) :
    ∃ v w, (p.1, v) ∈ m1 ∧ (p.1, w) ∈ m2 ∧ p.2 = merge pol v w := by
  induction m1 with
  | nil => exact absurd hp (by simp [intersectMap])
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [intersectMap] at hp
    split at hp
    · rename_i w hw
      rcases List.mem_cons.mp hp with h' | h'
      · subst h'
        exact ⟨v, w, by simp, mem_of_lookup hw, rfl⟩
      · obtain ⟨v', w', hv', hw', he⟩ := ih h'
        exact ⟨v', w', List.mem_cons.mpr (Or.inr hv'), hw', he⟩
    · obtain ⟨v', w', hv', hw', he⟩ := ih hp
      exact ⟨v', w', List.mem_cons.mpr (Or.inr hv'), hw', he⟩

/-- Every entry of `unionMapGo` is one of `m1`'s, merged with `m2`'s when present. -/
theorem mem_unionMapGo {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {p : FieldKey × CompactTy}
    (hp : p ∈ unionMapGo pol m1 m2) :
    ∃ v, (p.1, v) ∈ m1 ∧
      (p.2 = v ∨ ∃ w, (p.1, w) ∈ m2 ∧ p.2 = merge pol v w) := by
  induction m1 with
  | nil => exact absurd hp (by simp [unionMapGo])
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [unionMapGo] at hp
    rcases List.mem_cons.mp hp with h' | h'
    · subst h'
      rcases hw : m2.lookup k with _ | w
      · exact ⟨v, by simp, Or.inl (by simp)⟩
      · exact ⟨v, by simp, Or.inr ⟨w, mem_of_lookup hw, by simp⟩⟩
    · obtain ⟨v', hv', hrest⟩ := ih h'
      exact ⟨v', List.mem_cons.mpr (Or.inr hv'), hrest⟩

/-- The codomain is merged whatever else the slots do. -/
theorem mergeFun_cod (pol : Bool) (s1 s2 : KindMerge × CompactTy × CompactTy) :
    (mergeFun pol s1 s2).2.2 = merge pol s1.2.2 s2.2.2 := by
  obtain ⟨k1, d1, c1⟩ := s1
  obtain ⟨k2, d2, c2⟩ := s2
  rw [mergeFun]

/-- A slot whose kinds join to a conflict merges to the conflicted slot, at either polarity. Its
domain is merged like any other, since `CompactFun::merge` computes the domain before the kinds
join. -/
theorem mergeFun_of_conflict (pol : Bool) (s1 s2 : KindMerge × CompactTy × CompactTy)
    (h : joinKind s1.1 s2.1 = .conflict) :
    mergeFun pol s1 s2
      = (.conflict, merge (!pol) s1.2.1 s2.2.1, merge pol s1.2.2 s2.2.2) := by
  obtain ⟨k1, d1, c1⟩ := s1
  obtain ⟨k2, d2, c2⟩ := s2
  rw [mergeFun, h]

/-! ### `merge` does not deepen a position

Each component of the merged position is built from components of the inputs, so the whole is no
deeper than the deeper input. The three lemmas below take the recursion as a hypothesis, which keeps
them out of any mutual block; `merge_depth_le`
supplies it by induction on a depth bound. -/

theorem intersectMap_depth_le {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {bnd : Nat}
    (h1 : mapDepth m1 ≤ bnd) (h2 : mapDepth m2 ≤ bnd)
    (hrec : ∀ v w, depth v ≤ mapDepth m1 → depth w ≤ mapDepth m2 →
      depth (merge pol v w) ≤ Nat.max (depth v) (depth w)) :
    mapDepth (intersectMap pol m1 m2) ≤ bnd := by
  refine mapDepth_le fun p hp => ?_
  obtain ⟨v, w, hv, hw, he⟩ := mem_intersectMap hp
  rw [he]
  exact Nat.le_trans (hrec v w (le_mapDepth (p := (p.1, v)) hv) (le_mapDepth (p := (p.1, w)) hw))
    (Nat.max_le.mpr ⟨Nat.le_trans (le_mapDepth (p := (p.1, v)) hv) h1,
      Nat.le_trans (le_mapDepth (p := (p.1, w)) hw) h2⟩)

theorem unionMap_depth_le {pol : Bool} {m1 m2 : List (FieldKey × CompactTy)} {bnd : Nat}
    (h1 : mapDepth m1 ≤ bnd) (h2 : mapDepth m2 ≤ bnd)
    (hrec : ∀ v w, depth v ≤ mapDepth m1 → depth w ≤ mapDepth m2 →
      depth (merge pol v w) ≤ Nat.max (depth v) (depth w)) :
    mapDepth (unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone))
      ≤ bnd := by
  refine mapDepth_le fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨v, hv, hcase⟩ := mem_unionMapGo hp
    rcases hcase with he | ⟨w, hw, he⟩
    · rw [he]
      exact Nat.le_trans (le_mapDepth (p := (p.1, v)) hv) h1
    · rw [he]
      exact Nat.le_trans
        (hrec v w (le_mapDepth (p := (p.1, v)) hv) (le_mapDepth (p := (p.1, w)) hw))
        (Nat.max_le.mpr ⟨Nat.le_trans (le_mapDepth (p := (p.1, v)) hv) h1,
          Nat.le_trans (le_mapDepth (p := (p.1, w)) hw) h2⟩)
  · exact Nat.le_trans (le_mapDepth (List.mem_filter.mp hp).1) h2

theorem mergeFun_depth_le {pol : Bool} {k1 k2 : KindMerge} {d1 d2 c1 c2 : CompactTy}
    (hdom : depth (merge (!pol) d1 d2) ≤ Nat.max (depth d1) (depth d2))
    (hcod : depth (merge pol c1 c2) ≤ Nat.max (depth c1) (depth c2)) :
    optFnDepth (some (mergeFun pol (k1, d1, c1) (k2, d2, c2)))
      ≤ Nat.max (optFnDepth (some (k1, d1, c1))) (optFnDepth (some (k2, d2, c2))) := by
  rw [mergeFun, optFnDepth, optFnDepth, optFnDepth]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · refine Nat.le_trans hdom (Nat.max_le.mpr ⟨?_, ?_⟩)
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · refine Nat.le_trans hcod (Nat.max_le.mpr ⟨?_, ?_⟩)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem succ_max_le (A B : Nat) : 1 + Nat.max A B ≤ Nat.max (1 + A) (1 + B) := by
  simp only [Nat.max_def]
  split <;> split <;> omega

/-- A position is one deeper than its deepest component. -/
theorem depth_mk_le {a1 : List Atom} {r v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × CompactTy × CompactTy)} {c : Option (List Predicate)} {bnd : Nat}
    (hr : optMapDepth r ≤ bnd) (hv : optMapDepth v ≤ bnd) (hf : optFnDepth f ≤ bnd) :
    depth (CompactTy.mk a1 r v f c wd) ≤ 1 + bnd := by
  rw [depth]
  exact Nat.add_le_add_left (Nat.max_le.mpr ⟨hr, Nat.max_le.mpr ⟨hv, hf⟩⟩) 1

/-- A merge has depth at most the larger input depth.
Induct on a common depth bound; map payloads and function children use smaller bounds. -/
theorem merge_depth_le_bounded : ∀ (n : Nat) (pol : Bool) (a b : CompactTy),
    depth a ≤ n → depth b ≤ n →
      depth (merge pol a b) ≤ Nat.max (depth a) (depth b) := by
  intro n
  induction n with
  | zero =>
    intro _ a _ ha _
    exact absurd (Nat.le_trans (depth_pos a) ha) (by omega)
  | succ n ih =>
    intro pol a b ha hb
    rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
    rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
    -- Children are shallower than their position, so the bound drops by one and the
    -- induction hypothesis applies to any pair of them.
    have hchild : ∀ x y : CompactTy,
        depth x ≤ Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) →
        depth y ≤ Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) →
        depth (merge pol x y) ≤ Nat.max (depth x) (depth y) := by
      intro x y hx hy
      have hA : Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) ≤ n := by
        rw [depth] at ha
        omega
      have hB : Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) ≤ n := by
        rw [depth] at hb
        omega
      exact ih pol x y (Nat.le_trans hx hA) (Nat.le_trans hy hB)
    -- The domain merges **contravariantly**, so the child bound is needed at `!pol` too.
    have hchild' : ∀ x y : CompactTy,
        depth x ≤ Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) →
        depth y ≤ Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) →
        depth (merge (!pol) x y) ≤ Nat.max (depth x) (depth y) := by
      intro x y hx hy
      have hA : Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) ≤ n := by
        rw [depth] at ha
        omega
      have hB : Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) ≤ n := by
        rw [depth] at hb
        omega
      exact ih (!pol) x y (Nat.le_trans hx hA) (Nat.le_trans hy hB)
    -- The three components, each bounded by the deeper input's deepest component.
    have hB1 := Nat.le_max_left
      (Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
      (Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)))
    have hB2 := Nat.le_max_right
      (Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
      (Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)))
    rw [merge.eq_def]
    dsimp only
    refine Nat.le_trans
      (depth_mk_le
        (bnd := Nat.max (Nat.max (optMapDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
          (Nat.max (optMapDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2))))
        ?_ ?_ ?_) ?_
    · -- Records: intersected at a positive position, united at a negative one.
      rcases r1 with _ | m1
      · rcases r2 with _ | m2
        · simp [optMapDepth]
        · exact Nat.le_trans (Nat.le_max_left _ _) hB2
      · rcases r2 with _ | m2
        · exact Nat.le_trans (Nat.le_max_left _ _) hB1
        · have h1 : mapDepth m1 ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hB1
          have h2 : mapDepth m2 ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hB2
          have hr : ∀ v w, depth v ≤ mapDepth m1 → depth w ≤ mapDepth m2 →
              depth (merge pol v w) ≤ Nat.max (depth v) (depth w) := fun v w hv hw =>
            hchild v w (Nat.le_trans hv (Nat.le_max_left _ _))
              (Nat.le_trans hw (Nat.le_max_left _ _))
          cases pol
          · simpa [optMapDepth] using unionMap_depth_le h1 h2 hr
          · simpa [optMapDepth] using intersectMap_depth_le h1 h2 hr
    · -- Variants: the dual.
      rcases v1 with _ | m1
      · rcases v2 with _ | m2
        · simp [optMapDepth]
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hB2
      · rcases v2 with _ | m2
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hB1
        · have h1 : mapDepth m1 ≤ _ :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hB1
          have h2 : mapDepth m2 ≤ _ :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hB2
          have hr : ∀ v w, depth v ≤ mapDepth m1 → depth w ≤ mapDepth m2 →
              depth (merge pol v w) ≤ Nat.max (depth v) (depth w) := fun v w hv hw =>
            hchild v w
              (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
              (Nat.le_trans hw (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
          cases pol
          · simpa [optMapDepth] using intersectMap_depth_le h1 h2 hr
          · simpa [optMapDepth] using unionMap_depth_le h1 h2 hr
    · -- The function slot.
      rcases f1 with _ | ⟨k1, d1, cod1⟩
      · rcases f2 with _ | s2
        · simp [optFnDepth]
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB2
      · rcases f2 with _ | ⟨k2, d2, cod2⟩
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB1
        · have hin1 : optFnDepth (some (k1, d1, cod1)) ≤ _ :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB1
          have hin2 : optFnDepth (some (k2, d2, cod2)) ≤ _ :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB2
          have hdom : depth (merge (!pol) d1 d2) ≤ Nat.max (depth d1) (depth d2) :=
            hchild' d1 d2
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          have hcodb : depth (merge pol cod1 cod2) ≤ Nat.max (depth cod1) (depth cod2) :=
            hchild cod1 cod2
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          exact Nat.le_trans (mergeFun_depth_le hdom hcodb)
            (Nat.max_le.mpr ⟨hin1, hin2⟩)
    · rw [depth, depth]
      exact succ_max_le _ _

/-- `merge` does not deepen a position, with no bound to supply. -/
theorem merge_depth_le (pol : Bool) (a b : CompactTy) :
    depth (merge pol a b) ≤ Nat.max (depth a) (depth b) :=
  merge_depth_le_bounded (Nat.max (depth a) (depth b)) pol a b
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-! ## Well-formedness of input bounds

`wellFormed` requires unique map keys, recursively well-formed children, non-conflicting
function kinds, and a refinement slot whenever content is present. It permits `unknown`
kinds; `kindResolved` adds the concrete-kind requirement.

Idempotence and duplicate-invariance assume this invariant. Their hypotheses do not establish
that every Rust intermediate compact value satisfies it.
-/

mutual

/-- Keys are duplicate-free, mirroring the `BTreeMap` the map stands for, which
cannot hold two bindings for one key. `equiv` is blind to a shadowed duplicate because it compares
by `lookup`, but `coalesce` materializes every entry and
`subtypeTags` checks every one, so a duplicate is observable in the type. -/
def nodupKeys : List FieldKey → Bool
  | [] => true
  | k :: ks => !ks.contains k && nodupKeys ks

/-- The input-bound invariant (see the section header). -/
def wellFormed : CompactTy → Bool
  | .mk atoms r v f c _ =>
    (match r with
     | none => true
     | some m => wellFormedKeys m (m.map Prod.fst) && nodupKeys (m.map Prod.fst))
      && (match v with
          | none => true
          | some m => wellFormedKeys m (m.map Prod.fst) && nodupKeys (m.map Prod.fst))
      && (match f with
          | none => true
          | some (k, d, cod) =>
            -- One domain is the slot's *type*, so well-formedness only asks that it be
            -- well-formed.
            (k != .conflict) && wellFormed d && wellFormed cod)
      -- The refinement slot's `none` is the merge identity, and `compact_go` gives it
      -- only to the two contributions that are not values: a hole and a bare
      -- variable, neither of which carries content. A position with content and
      -- no refinement slot would absorb a sibling bound's refinements instead of
      -- intersecting with none of its own, so `Int` joined with `{Int | p}` would
      -- keep `p`.
      && (match c with
          | none => atoms.isEmpty && r.isNone && v.isNone && f.isNone
          | some _ => true)
termination_by t => (sizeOf t, 0)

/-- All payloads of a map are `wellFormed` (worklist form, like `subtypeKeys`). -/
def wellFormedKeys (m : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h : m.lookup k with
     | some v => wellFormed v
     | none => true)
      && wellFormedKeys m ks
termination_by ks => (sizeOf m, ks.length)
decreasing_by
  · have := lookup_sizeOf h
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

end

/-- Pointwise reading of `wellFormedKeys`. -/
theorem wfKeys_iff {m : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    wellFormedKeys m ks = true ↔ ∀ k ∈ ks, ∀ v, m.lookup k = some v → wellFormed v = true := by
  induction ks with
  | nil => simp [wellFormedKeys]
  | cons k ks ih =>
    rw [wellFormedKeys, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhead, htail⟩ k' hk'
      rcases List.mem_cons.mp hk' with h | h
      · subst h
        intro v hv
        rw [hv] at hhead
        exact hhead
      · exact htail k' h
    · intro h
      refine ⟨?_, fun k' hk' => h k' (by simp [hk'])⟩
      rcases hv : m.lookup k with _ | v
      · rfl
      · exact h k (by simp) v hv

/-! ## Idempotence -/

theorem merge_idem (pol : Bool) : (a : CompactTy) → wellFormed a = true → equiv (merge pol a a) a =
    true
  | .mk a1 r1 v1 f1 c1 wd1 => by
    intro hwf
    rw [wellFormed.eq_def] at hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨hwr, hwv⟩, hwfn⟩, _hwc⟩ := hwf
    -- Both keyed self-merges are pointwise `merge pol v v`, closed by the
    -- recursive call on the (wellFormed) payload.
    have hmap : ∀ (p : Bool) (m : List (FieldKey × CompactTy)),
        (∀ x k, m.lookup k = some x → equiv (merge p x x) x = true) →
        ∀ (mm : List (FieldKey × CompactTy)),
          (∀ k, mm.lookup k =
            match m.lookup k, m.lookup k with
            | some v, some w => some (merge p v w)
            | some v, none => some v
            | none, some _ => none
            | none, none => none) →
        (subtypeKeys mm m (mm.map Prod.fst) && subtypeKeys m mm (m.map Prod.fst)) = true := by
      intro p m hidem mm hmm
      rw [mapClause_iff]
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [hmm k]
        rcases m.lookup k with _ | v <;> simp
      · rw [hmm k] at hx
        cases h1 : m.lookup k with
        | none =>
          rw [h1] at hx
          exact absurd hx (by simp)
        | some v =>
          rw [h1] at hx
          dsimp only at hx
          cases hx
          rw [h1] at hy
          cases hy
          exact hidem _ k h1
      · rw [hmm k] at hx
        cases h1 : m.lookup k with
        | none =>
          rw [h1] at hx
          exact absurd hx (by simp)
        | some v =>
          rw [h1] at hx
          dsimp only at hx
          cases hx
          rw [h1] at hy
          cases hy
          exact equiv_symm _ _ (hidem _ k h1)
    rw [merge.eq_def, equiv.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, by simp [mergeWidth_idem]⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => hx.elim id id
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => Or.inl hx
    · rcases r1 with _ | m
      · rfl
      · have hpay : ∀ x k, m.lookup k = some x → equiv (merge pol x x) x = true := by
          intro x k hx
          have hszx := lookup_sizeOf hx
          have hwx : wellFormed x = true :=
            (wfKeys_iff.mp (by simp only [Bool.and_eq_true] at hwr; simpa using hwr.1)) k
            (mem_keys_of_lookup hx) x hx
          exact merge_idem pol x hwx
        cases pol
        · simpa [unionMap] using hmap false m hpay (unionMap false m m)
            (fun k => by
              rw [unionMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
        · simpa using hmap true m hpay (intersectMap true m m)
            (fun k => by
              rw [intersectMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
    · rcases v1 with _ | m
      · rfl
      · have hpay : ∀ x k, m.lookup k = some x → equiv (merge pol x x) x = true := by
          intro x k hx
          have hszx := lookup_sizeOf hx
          have hwx : wellFormed x = true :=
            (wfKeys_iff.mp (by simp only [Bool.and_eq_true] at hwv; simpa using hwv.1)) k
            (mem_keys_of_lookup hx) x hx
          exact merge_idem pol x hwx
        cases pol
        · simpa using hmap false m hpay (intersectMap false m m)
            (fun k => by
              rw [intersectMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
        · simpa [unionMap] using hmap true m hpay (unionMap true m m)
            (fun k => by
              rw [unionMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
    · rcases f1 with _ | ⟨k1, d1, cod1⟩
      · rfl
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hwfn
        obtain ⟨⟨_, hwd⟩, hwcod⟩ := hwfn
        have hszd : sizeOf d1 < sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) := by
          simp
          omega
        have hszc : sizeOf cod1 <
            sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) := by
          simp
          omega
        have hd : equiv (merge (!pol) d1 d1) d1 = true := merge_idem (!pol) d1 hwd
        have hcod : equiv (merge pol cod1 cod1) cod1 = true := merge_idem pol cod1 hwcod
        dsimp only
        rw [mergeFun]
        simpa [joinKind_idem] using funClause_of_funEquiv
          (s1 := (k1, merge (!pol) d1 d1, merge pol cod1 cod1))
          (s2 := (k1, d1, cod1)) ⟨rfl, hd, hcod⟩
    · exact mergeSlot_idem pol _ c1
termination_by a => sizeOf a
decreasing_by all_goals (simp; omega)

/-! ## Congruence: `merge` respects `equiv`

Equivalent inputs yield equivalent merged representations. The proof treats shape slots
componentwise; there is no domain-deduplication branch in the current `merge`.
-/

/-- Replacing a comparison operand with an equivalent value preserves its Boolean result. -/
theorem equiv_congr_bool {x x' : CompactTy} (h : equiv x x' = true) (y : CompactTy) :
    equiv x y = equiv x' y := by
  rcases hg : equiv x' y with _ | _
  · rcases hg' : equiv x y with _ | _
    · rfl
    · rw [equiv_trans x' x y (equiv_symm x x' h) hg'] at hg
      exact hg
  · exact equiv_trans x x' y h hg

/-- `FunEquiv` is reflexive. -/
theorem funEquiv_refl (s : KindMerge × CompactTy × CompactTy) : FunEquiv s s := by
  obtain ⟨k, d, c⟩ := s
  exact ⟨rfl, equiv_refl d, equiv_refl c⟩

mutual

theorem merge_congr_left (pol : Bool) :
    (a a' b : CompactTy) → equiv a a' = true → equiv (merge pol a b) (merge pol a' b) = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a1' r1' v1' f1' c1' wd1', .mk b1 rb vb fb cb wdb => by
    intro h
    have hs := namesShape_of_equiv _ _ h
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, ⟨hr, hwd⟩⟩, hv⟩, hf⟩, hcl⟩ := h
    -- Pointwise congruence for the two keyed merges.
    have hinterC : ∀ (p : Bool) (m1 m1' m2 : List (FieldKey × CompactTy)),
        (subtypeKeys m1 m1' (m1.map Prod.fst) && subtypeKeys m1' m1 (m1'.map Prod.fst)) = true →
        (∀ x x' y k, m1.lookup k = some x → m1'.lookup k = some x' → m2.lookup k = some y →
          equiv (merge p x y) (merge p x' y) = true) →
        (subtypeKeys (intersectMap p m1 m2) (intersectMap p m1' m2)
            ((intersectMap p m1 m2).map Prod.fst) &&
          subtypeKeys (intersectMap p m1' m2) (intersectMap p m1 m2)
            ((intersectMap p m1' m2).map Prod.fst)) = true := by
      intro p m1 m1' m2 hcl hcong
      rw [mapClause_iff] at hcl ⊢
      obtain ⟨hdom, hfwd, hbwd⟩ := hcl
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [intersectMap_lookup, intersectMap_lookup]
        rcases hl1 : m1.lookup k with _ | v <;> rcases hl2 : m2.lookup k with _ | w <;>
          rcases hl1' : m1'.lookup k with _ | v' <;>
          first
          | (simp; done)
          | (have hcontra := hdom k; simp [hl1, hl1'] at hcontra)
      · rw [intersectMap_lookup] at hx hy
        cases hl1 : m1.lookup k with
        | none =>
          rw [hl1] at hx
          exact absurd hx (by simp)
        | some v =>
          rw [hl1] at hx
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hx
            exact absurd hx (by simp)
          | some w =>
            rw [hl2] at hx
            dsimp only at hx
            obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((hdom k).mp (by simp [hl1]))
            rw [hv', hl2] at hy
            dsimp only at hy
            cases hx
            cases hy
            exact hcong _ _ _ k hl1 hv' hl2
      · rw [intersectMap_lookup] at hx hy
        cases hl1' : m1'.lookup k with
        | none =>
          rw [hl1'] at hy
          exact absurd hy (by simp)
        | some v' =>
          rw [hl1'] at hy
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hy
            exact absurd hy (by simp)
          | some w =>
            rw [hl2] at hy
            dsimp only at hy
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hdom k).mpr (by simp [hl1']))
            rw [hv, hl2] at hx
            dsimp only at hx
            cases hx
            cases hy
            exact equiv_symm _ _ (hcong _ _ _ k hv hl1' hl2)
    have hunionC : ∀ (p : Bool) (m1 m1' m2 : List (FieldKey × CompactTy)),
        (subtypeKeys m1 m1' (m1.map Prod.fst) && subtypeKeys m1' m1 (m1'.map Prod.fst)) = true →
        (∀ x x' y k, m1.lookup k = some x → m1'.lookup k = some x' → m2.lookup k = some y →
          equiv (merge p x y) (merge p x' y) = true) →
        (subtypeKeys (unionMap p m1 m2) (unionMap p m1' m2)
            ((unionMap p m1 m2).map Prod.fst) &&
          subtypeKeys (unionMap p m1' m2) (unionMap p m1 m2)
            ((unionMap p m1' m2).map Prod.fst)) = true := by
      intro p m1 m1' m2 hcl hcong
      have hpay : ∀ x x' k, m1.lookup k = some x → m1'.lookup k = some x' →
          equiv x x' = true := (mapClause_iff.mp hcl).2.1 |> fun hh => fun x x' k hx hx' =>
            hh k x x' hx hx'
      rw [mapClause_iff] at hcl ⊢
      obtain ⟨hdom, hfwd, hbwd⟩ := hcl
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [unionMap_lookup, unionMap_lookup]
        rcases hl1 : m1.lookup k with _ | v <;> rcases hl2 : m2.lookup k with _ | w <;>
          rcases hl1' : m1'.lookup k with _ | v' <;>
          first
          | (simp; done)
          | (have hcontra := hdom k; simp [hl1, hl1'] at hcontra)
      · rw [unionMap_lookup] at hx hy
        cases hl1 : m1.lookup k with
        | none =>
          rw [hl1] at hx
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hx
            exact absurd hx (by simp)
          | some w =>
            rw [hl2] at hx
            dsimp only at hx
            have hno : m1'.lookup k = none := by
              rcases hl1' : m1'.lookup k with _ | v'
              · rfl
              · exact absurd ((hdom k).mpr (by simp [hl1'])) (by simp [hl1])
            rw [hno, hl2] at hy
            dsimp only at hy
            cases hx
            cases hy
            exact equiv_refl _
        | some v =>
          rw [hl1] at hx
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((hdom k).mp (by simp [hl1]))
          rw [hv'] at hy
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hx hy
            dsimp only at hx hy
            cases hx
            cases hy
            exact hpay _ _ k hl1 hv'
          | some w =>
            rw [hl2] at hx hy
            dsimp only at hx hy
            cases hx
            cases hy
            exact hcong _ _ _ k hl1 hv' hl2
      · rw [unionMap_lookup] at hx hy
        cases hl1' : m1'.lookup k with
        | none =>
          rw [hl1'] at hy
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hy
            exact absurd hy (by simp)
          | some w =>
            rw [hl2] at hy
            dsimp only at hy
            have hno : m1.lookup k = none := by
              rcases hl1 : m1.lookup k with _ | v
              · rfl
              · exact absurd ((hdom k).mp (by simp [hl1])) (by simp [hl1'])
            rw [hno, hl2] at hx
            dsimp only at hx
            cases hx
            cases hy
            exact equiv_refl _
        | some v' =>
          rw [hl1'] at hy
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hdom k).mpr (by simp [hl1']))
          rw [hv] at hx
          cases hl2 : m2.lookup k with
          | none =>
            rw [hl2] at hx hy
            dsimp only at hx hy
            cases hx
            cases hy
            exact equiv_symm _ _ (hpay _ _ k hv hl1')
          | some w =>
            rw [hl2] at hx hy
            dsimp only at hx hy
            cases hx
            cases hy
            exact equiv_symm _ _ (hcong _ _ _ k hv hl1' hl2)
    rw [merge.eq_def, merge.eq_def, equiv.eq_def]
    simp only [Bool.and_eq_true]
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 h2
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, by simp only [beq_iff_eq] at hwd ⊢; rw [hwd]⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => hx.imp (fun hm => by simpa using h1 x hm) id
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => hx.imp (fun hm => by simpa using h2 x hm) id
    · rcases r1 with _ | m1 <;> rcases r1' with _ | m1' <;>
        first
        | (simp at hr; done)
        | skip
      · rcases rb with _ | mb
        · rfl
        · simp [subtypeKeys_self]
      · rcases rb with _ | mb
        · simpa using hr
        · have hcong : ∀ x x' y k, m1.lookup k = some x → m1'.lookup k = some x' →
              mb.lookup k = some y → equiv (merge pol x y) (merge pol x' y) = true := by
            intro x x' y k hx hx' hy
            have hszx := lookup_sizeOf hx
            have hszx' := lookup_sizeOf hx'
            have hszy := lookup_sizeOf hy
            have hxx' : equiv x x' = true :=
              (mapClause_iff.mp (by simpa using hr)).2.1 k x x' hx hx'
            exact merge_congr_left pol x x' y hxx'
          cases pol
          · simpa [unionMap] using hunionC false m1 m1' mb (by simpa using hr) hcong
          · simpa using hinterC true m1 m1' mb (by simpa using hr) hcong
    · rcases v1 with _ | m1 <;> rcases v1' with _ | m1' <;>
        first
        | (simp at hv; done)
        | skip
      · rcases vb with _ | mb
        · rfl
        · simp [subtypeKeys_self]
      · rcases vb with _ | mb
        · simpa using hv
        · have hcong : ∀ x x' y k, m1.lookup k = some x → m1'.lookup k = some x' →
              mb.lookup k = some y → equiv (merge pol x y) (merge pol x' y) = true := by
            intro x x' y k hx hx' hy
            have hszx := lookup_sizeOf hx
            have hszx' := lookup_sizeOf hx'
            have hszy := lookup_sizeOf hy
            have hxx' : equiv x x' = true :=
              (mapClause_iff.mp (by simpa using hv)).2.1 k x x' hx hx'
            exact merge_congr_left pol x x' y hxx'
          cases pol
          · simpa using hinterC false m1 m1' mb (by simpa using hv) hcong
          · simpa [unionMap] using hunionC true m1 m1' mb (by simpa using hv) hcong
    · rcases f1 with _ | s1 <;> rcases f1' with _ | s1' <;>
        first
        | (simp at hf; done)
        | skip
      · rcases fb with _ | sb
        · rfl
        · simpa using funClause_of_funEquiv (funEquiv_refl sb)
      · rcases fb with _ | sb
        · simpa using hf
        · obtain ⟨k1, d1, cod1⟩ := s1
          obtain ⟨k1', d1', cod1'⟩ := s1'
          simp only [Bool.and_eq_true] at hf
          obtain ⟨⟨hk, hd⟩, hcod⟩ := hf
          have hk' : k1 = k1' := by simpa using hk
          have hsz : sizeOf (k1, d1, cod1) + sizeOf (k1', d1', cod1') + sizeOf sb <
              sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) +
                sizeOf (CompactTy.mk a1' r1' v1' (some (k1', d1', cod1')) c1' wd1') +
                sizeOf (CompactTy.mk b1 rb vb (some sb) cb wdb) := by
            simp
            omega
          have hde : FunEquiv (k1, d1, cod1) (k1', d1', cod1') := ⟨hk', hd, hcod⟩
          simpa using funClause_of_funEquiv
            (mergeFun_congr_left pol (k1, d1, cod1) (k1', d1', cod1') sb hde)
    · rw [hs]
      exact mergeSlot_congr_left pol _ _ cb hcl
termination_by a a' b => (sizeOf a + sizeOf a' + sizeOf b, 1)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

theorem mergeFun_congr_left (pol : Bool) :
    (s1 s1' sb : KindMerge × CompactTy × CompactTy) → FunEquiv s1 s1' →
      FunEquiv (mergeFun pol s1 sb) (mergeFun pol s1' sb)
  | (k1, d1, c1), (k1', d1', c1'), (kb, db, cb) => by
    intro ⟨hk, hd, hc⟩
    subst hk
    have hszd : sizeOf d1 + sizeOf d1' + sizeOf db <
        sizeOf (k1, d1, c1) + sizeOf (k1, d1', c1') + sizeOf (kb, db, cb) := by
      simp
      omega
    have hszc : sizeOf c1 + sizeOf c1' + sizeOf cb <
        sizeOf (k1, d1, c1) + sizeOf (k1, d1', c1') + sizeOf (kb, db, cb) := by
      simp
      omega
    rw [mergeFun, mergeFun]
    exact ⟨rfl, merge_congr_left (!pol) d1 d1' db hd, merge_congr_left pol c1 c1' cb hc⟩
termination_by s1 s1' sb => (sizeOf s1 + sizeOf s1' + sizeOf sb, 0)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; assumption)
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

end

/-- Congruence in the right argument (via commutativity). -/
theorem merge_congr_right (pol : Bool) (a b b' : CompactTy) (h : equiv b b' = true) :
    equiv (merge pol a b) (merge pol a b') = true :=
  equiv_trans _ _ _ (merge_comm pol a b)
    (equiv_trans _ _ _ (merge_congr_left pol b b' a h) (merge_comm pol b' a))

/-- Full congruence. -/
theorem merge_congr (pol : Bool) {a a' b b' : CompactTy}
    (ha : equiv a a' = true) (hb : equiv b b' = true) :
    equiv (merge pol a b) (merge pol a' b') = true :=
  equiv_trans _ _ _ (merge_congr_left pol a a' b ha) (merge_congr_right pol a' b b' hb)

/-! ## Associativity

The kinds join in a semilattice and the domains are combined by polarity alone ([`mergeFun`]), so no
step of the fold reads a value that a later step can change, and the merge is associative with no
side condition. That is what makes the fold below a function of the bound *set*.

An earlier rule selected the domain combination from the slot's kind, and that was **not**
associative: three bounds at one position — a `data` function over one domain and two whose kind
variable nothing had pinned, over two others — merged to a conflict in one association and to an
accepted `data` function in another, whose domain was the meet of two of the three. `compact.rs` now
defers that choice to `coalesce_compact_go`, where the kind is resolved
(`undetermined_kinds_join_without_deciding_the_domain_rule` pins the exhibit). -/

/-- A merged slot's kind is the kinds' join. Nothing else can force a conflict: the domain
merges like any other position, so it has no verdict of its own to contribute. -/
theorem mergeFun_kind (pol : Bool) (s1 s2 : KindMerge × CompactTy × CompactTy) :
    (mergeFun pol s1 s2).1 = joinKind s1.1 s2.1 := by
  obtain ⟨k1, d1, c1⟩ := s1
  obtain ⟨k2, d2, c2⟩ := s2
  rw [mergeFun]

/-- `joinKind` is absorbed by a conflict on either side. -/
theorem joinKind_conflict_left (k : KindMerge) : joinKind .conflict k = .conflict := by
  cases k <;> rfl

theorem joinKind_conflict_right (k : KindMerge) : joinKind k .conflict = .conflict := by
  cases k <;> rfl

mutual

theorem merge_assoc (pol : Bool) :
    (a b c : CompactTy) →
      equiv (merge pol (merge pol a b) c) (merge pol a (merge pol b c)) = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2, .mk a3 r3 v3 f3 c3 wd3 => by
    -- Pointwise associativity for the two keyed merges.
    have hinterA : ∀ (p : Bool) (m1 m2 m3 : List (FieldKey × CompactTy)),
        (∀ x y z k, m1.lookup k = some x → m2.lookup k = some y → m3.lookup k = some z →
          equiv (merge p (merge p x y) z) (merge p x (merge p y z)) = true) →
        (subtypeKeys (intersectMap p (intersectMap p m1 m2) m3) (intersectMap p m1 (intersectMap p m2 m3))
            ((intersectMap p (intersectMap p m1 m2) m3).map Prod.fst) &&
          subtypeKeys (intersectMap p m1 (intersectMap p m2 m3))
            (intersectMap p (intersectMap p m1 m2) m3)
            ((intersectMap p m1 (intersectMap p m2 m3)).map Prod.fst)) = true := by
      intro p m1 m2 m3 hassoc
      rw [mapClause_iff]
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [intersectMap_lookup, intersectMap_lookup, intersectMap_lookup, intersectMap_lookup]
        rcases m1.lookup k with _ | v <;> rcases m2.lookup k with _ | w <;>
          rcases m3.lookup k with _ | u <;> simp
      · rw [intersectMap_lookup, intersectMap_lookup] at hx
        rw [intersectMap_lookup, intersectMap_lookup] at hy
        rcases h1 : m1.lookup k with _ | v <;> rw [h1] at hx hy <;>
          rcases h2 : m2.lookup k with _ | w <;> rw [h2] at hx hy <;>
          rcases h3 : m3.lookup k with _ | u <;> rw [h3] at hx hy <;>
          dsimp only at hx hy <;>
          first
          | (simp only [reduceCtorEq] at hx)
          | (cases hx; cases hy; exact hassoc _ _ _ k h1 h2 h3)
      · rw [intersectMap_lookup, intersectMap_lookup] at hx
        rw [intersectMap_lookup, intersectMap_lookup] at hy
        rcases h1 : m1.lookup k with _ | v <;> rw [h1] at hx hy <;>
          rcases h2 : m2.lookup k with _ | w <;> rw [h2] at hx hy <;>
          rcases h3 : m3.lookup k with _ | u <;> rw [h3] at hx hy <;>
          dsimp only at hx hy <;>
          first
          | (simp only [reduceCtorEq] at hx)
          | (cases hx; cases hy; exact equiv_symm _ _ (hassoc _ _ _ k h1 h2 h3))
    have hunionA : ∀ (p : Bool) (m1 m2 m3 : List (FieldKey × CompactTy)),
        (∀ x y z k, m1.lookup k = some x → m2.lookup k = some y → m3.lookup k = some z →
          equiv (merge p (merge p x y) z) (merge p x (merge p y z)) = true) →
        (subtypeKeys (unionMap p (unionMap p m1 m2) m3) (unionMap p m1 (unionMap p m2 m3))
            ((unionMap p (unionMap p m1 m2) m3).map Prod.fst) &&
          subtypeKeys (unionMap p m1 (unionMap p m2 m3)) (unionMap p (unionMap p m1 m2) m3)
            ((unionMap p m1 (unionMap p m2 m3)).map Prod.fst)) = true := by
      intro p m1 m2 m3 hassoc
      rw [mapClause_iff]
      refine ⟨fun k => ?_, fun k x y hx hy => ?_, fun k x y hx hy => ?_⟩
      · rw [unionMap_lookup, unionMap_lookup, unionMap_lookup, unionMap_lookup]
        rcases m1.lookup k with _ | v <;> rcases m2.lookup k with _ | w <;>
          rcases m3.lookup k with _ | u <;> simp
      · rw [unionMap_lookup, unionMap_lookup] at hx
        rw [unionMap_lookup, unionMap_lookup] at hy
        rcases h1 : m1.lookup k with _ | v <;> rw [h1] at hx hy <;>
          rcases h2 : m2.lookup k with _ | w <;> rw [h2] at hx hy <;>
          rcases h3 : m3.lookup k with _ | u <;> rw [h3] at hx hy <;>
          dsimp only at hx hy <;>
          first
          | (simp only [reduceCtorEq] at hx)
          | (cases hx; cases hy;
             first
             | exact equiv_refl _
             | exact hassoc _ _ _ k h1 h2 h3)
      · rw [unionMap_lookup, unionMap_lookup] at hx
        rw [unionMap_lookup, unionMap_lookup] at hy
        rcases h1 : m1.lookup k with _ | v <;> rw [h1] at hx hy <;>
          rcases h2 : m2.lookup k with _ | w <;> rw [h2] at hx hy <;>
          rcases h3 : m3.lookup k with _ | u <;> rw [h3] at hx hy <;>
          dsimp only at hx hy <;>
          first
          | (simp only [reduceCtorEq] at hx)
          | (cases hx; cases hy;
             first
             | exact equiv_refl _
             | exact equiv_symm _ _ (hassoc _ _ _ k h1 h2 h3))
    -- The refinement slot, read off the merges before they unfold.
    have hslot : refinementsEquiv
        (merge pol (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2))
          (.mk a3 r3 v3 f3 c3 wd3)).refinementSlot
        (merge pol (.mk a1 r1 v1 f1 c1 wd1)
          (merge pol (.mk a2 r2 v2 f2 c2 wd2) (.mk a3 r3 v3 f3 c3 wd3))).refinementSlot
        = true := by
      rw [refinementSlot_merge, refinementSlot_merge, namesShape_merge, refinementSlot_merge,
        refinementSlot_merge, namesShape_merge]
      exact mergeSlot_assoc pol _ _ _ c1 c2 c3
    rw [merge.eq_def, merge.eq_def, merge.eq_def, merge.eq_def] at hslot
    dsimp only [refinementSlot] at hslot
    rw [merge.eq_def, merge.eq_def, merge.eq_def, merge.eq_def, equiv.eq_def]
    dsimp only
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, by simp [mergeWidth_assoc]⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => by simpa [or_assoc] using hx
    · simp only [List.all_eq_true, List.contains_iff_mem, List.mem_append]
      exact fun x hx => by simpa [or_assoc] using hx
    · rcases r1 with _ | m1 <;> rcases r2 with _ | m2 <;> rcases r3 with _ | m3 <;>
        first
        | rfl
        | (simp [subtypeKeys_self]; done)
        | skip
      have hassoc : ∀ x y z k, m1.lookup k = some x → m2.lookup k = some y →
          m3.lookup k = some z →
          equiv (merge pol (merge pol x y) z) (merge pol x (merge pol y z)) = true := by
        intro x y z k hx hy hz
        have hszx := lookup_sizeOf hx
        have hszy := lookup_sizeOf hy
        have hszz := lookup_sizeOf hz
        exact merge_assoc pol x y z
      cases pol
      · simpa [unionMap] using hunionA false m1 m2 m3 hassoc
      · simpa using hinterA true m1 m2 m3 hassoc
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> rcases v3 with _ | m3 <;>
        first
        | rfl
        | (simp [subtypeKeys_self]; done)
        | skip
      have hassoc : ∀ x y z k, m1.lookup k = some x → m2.lookup k = some y →
          m3.lookup k = some z →
          equiv (merge pol (merge pol x y) z) (merge pol x (merge pol y z)) = true := by
        intro x y z k hx hy hz
        have hszx := lookup_sizeOf hx
        have hszy := lookup_sizeOf hy
        have hszz := lookup_sizeOf hz
        exact merge_assoc pol x y z
      cases pol
      · simpa using hinterA false m1 m2 m3 hassoc
      · simpa [unionMap] using hunionA true m1 m2 m3 hassoc
    · rcases f1 with _ | s1 <;> rcases f2 with _ | s2 <;> rcases f3 with _ | s3 <;>
        first
        | rfl
        | (simpa using funClause_of_funEquiv (funEquiv_refl _))
        | skip
      obtain ⟨k1, d1, cod1⟩ := s1
      obtain ⟨k2, d2, cod2⟩ := s2
      obtain ⟨k3, d3, cod3⟩ := s3
      have hsz : sizeOf (k1, d1, cod1) + sizeOf (k2, d2, cod2) + sizeOf (k3, d3, cod3) <
          sizeOf (CompactTy.mk a1 r1 v1 (some (k1, d1, cod1)) c1 wd1) +
            sizeOf (CompactTy.mk a2 r2 v2 (some (k2, d2, cod2)) c2 wd2) +
            sizeOf (CompactTy.mk a3 r3 v3 (some (k3, d3, cod3)) c3 wd3) := by
        simp
        omega
      simpa using funClause_of_funEquiv
        (mergeFun_assoc pol (k1, d1, cod1) (k2, d2, cod2) (k3, d3, cod3))
    · exact hslot
termination_by a b c => (sizeOf a + sizeOf b + sizeOf c, 1)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

theorem mergeFun_assoc (pol : Bool) :
    (s1 s2 s3 : KindMerge × CompactTy × CompactTy) →
      FunEquiv (mergeFun pol (mergeFun pol s1 s2) s3) (mergeFun pol s1 (mergeFun pol s2 s3))
  | (k1, d1, c1), (k2, d2, c2), (k3, d3, c3) => by
    have hszd : sizeOf d1 + sizeOf d2 + sizeOf d3 <
        sizeOf (k1, d1, c1) + sizeOf (k2, d2, c2) + sizeOf (k3, d3, c3) := by
      simp
      omega
    have hszc : sizeOf c1 + sizeOf c2 + sizeOf c3 <
        sizeOf (k1, d1, c1) + sizeOf (k2, d2, c2) + sizeOf (k3, d3, c3) := by
      simp
      omega
    rw [mergeFun, mergeFun, mergeFun, mergeFun]
    exact ⟨joinKind_assoc k1 k2 k3, merge_assoc (!pol) d1 d2 d3, merge_assoc pol c1 c2 c3⟩
termination_by s1 s2 s3 => (sizeOf s1 + sizeOf s2 + sizeOf s3, 0)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

end

/-! ## The fold: coalescing a bound list is order- and duplicate-invariant

`foldMerge` merges a list into an explicit seed. Permutation fixes that seed.
Duplication requires `wellFormed` for the repeated contribution.
The empty position is also a merge identity; a first-bound seed does not imply its absence.
-/

/-- The fold `compact_go` performs over a variable's bound list, seeded at the
first bound. -/
def foldMerge (pol : Bool) (t : CompactTy) (ts : List CompactTy) : CompactTy :=
  ts.foldl (merge pol) t

/-- The fold respects `equiv` in its seed (any polarity). -/
theorem foldMerge_congr (pol : Bool) {t t' : CompactTy} (ts : List CompactTy)
    (h : equiv t t' = true) :
    equiv (foldMerge pol t ts) (foldMerge pol t' ts) = true := by
  induction ts generalizing t t' with
  | nil => exact h
  | cons x ts ih => exact ih (merge_congr_left pol t t' x h)

/-- Permuting contributions preserves the merged compact result up to `equiv`,
for any fixed seed and either polarity. This theorem does not invoke `coalesce`. -/
theorem foldMerge_perm (pol : Bool) {l1 l2 : List CompactTy} (h : l1.Perm l2) :
    ∀ (t : CompactTy), equiv (foldMerge pol t l1) (foldMerge pol t l2) = true := by
  induction h with
  | nil => exact fun t => equiv_refl _
  | @cons x l1 l2 hp ih => exact fun t => ih (merge pol t x)
  | @swap x y l =>
    intro t
    -- merge (merge t y) x ~ merge t (merge y x) ~ merge t (merge x y)
    --   ~ merge (merge t x) y
    have hseed : equiv (merge pol (merge pol t y) x) (merge pol (merge pol t x) y) = true :=
      equiv_trans _ _ _ (merge_assoc pol t y x)
        (equiv_trans _ _ _ (merge_congr_right pol t _ _ (merge_comm pol y x))
          (equiv_symm _ _ (merge_assoc pol t x y)))
    simpa [foldMerge, List.foldl_cons] using foldMerge_congr pol l hseed
  | @trans l1 l2 l3 h12 h23 ih1 ih2 => exact fun t => equiv_trans _ _ _ (ih1 t) (ih2 t)

/-- **Duplicate-invariance**: a bound occurring twice contributes once — the
other half of \"the outcome is a function of the bound set\". Needs `wellFormed` for
the duplicated bound (idempotence does). -/
theorem foldMerge_dup (pol : Bool) {t x : CompactTy} (l : List CompactTy)
    (hwx : wellFormed x = true) :
    equiv (foldMerge pol t (x :: x :: l)) (foldMerge pol t (x :: l)) = true := by
  -- merge (merge t x) x ~ merge t (merge x x) ~ merge t x
  have hseed : equiv (merge pol (merge pol t x) x) (merge pol t x) = true :=
    equiv_trans _ _ _ (merge_assoc pol t x x)
      (merge_congr_right pol t _ _ (merge_idem pol x hwx))
  simpa [foldMerge, List.foldl_cons] using foldMerge_congr pol l hseed

/-! ## The order the merge induces, and uniqueness

`absorbedBy pol a b` means merging `a` into `b` preserves `b` up to `equiv`.
On well-formed operands, `merge_is_least_absorber` and `least_absorber_unique` establish
leastness and uniqueness in that induced order.

The relationship with materialized `Subtyping` has separate hypotheses; see
`formal/design.md`, "Bound and leastness hypotheses". These fixed-polarity laws do not
establish cross-polarity absorption or distributivity.
-/

/-- The empty position: no contribution at any slot, which is what a `Hole`
compacts to (`CompactType::empty`). -/
def emptyPosition : CompactTy := .mk [] none none none none none

/-- The empty position is the merge identity, at either polarity. Every slot's
`none` is its own identity, the atom list unions, and the refinement slot's sentinel supplies the
one the refinement *set* cannot (an empty set is absorbing under the positive intersect, not
neutral) — so the merged position is the other side itself, not merely `equiv` to it. `compact_go`
still folds from the first bound,
but nothing in the algebra requires that any more. -/
theorem merge_cempty_left (pol : Bool) (a : CompactTy) : merge pol emptyPosition a = a := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rw [merge.eq_def]
  dsimp only [emptyPosition]
  cases pol <;> cases (CompactTy.mk a1 r1 v1 f1 c1 wd1).namesShape <;> rfl

theorem merge_cempty_right (pol : Bool) (a : CompactTy) : equiv (merge pol a emptyPosition) a = true
    := by
  exact equiv_trans _ _ _ (merge_comm pol a emptyPosition)
    (by rw [merge_cempty_left]; exact equiv_refl a)

/-- `b` absorbs `a` when their merge is equivalent to `b`.
This relates representations at one polarity, not types under `Subtyping`.
Transport to materialized subtype relations requires separate assumptions. -/
def absorbedBy (pol : Bool) (a b : CompactTy) : Prop := equiv (merge pol a b) b = true

theorem absorbedBy_refl (pol : Bool) {a : CompactTy} (h : wellFormed a = true) : absorbedBy pol a a
    :=
  merge_idem pol a h

theorem absorbedBy_trans (pol : Bool) {a b c : CompactTy} (hab : absorbedBy pol a b)
    (hbc : absorbedBy pol b c) :
    absorbedBy pol a c := by
  -- a ⊔ c ~ a ⊔ (b ⊔ c) ~ (a ⊔ b) ⊔ c ~ b ⊔ c ~ c
  have h1 : equiv (merge pol a c) (merge pol a (merge pol b c)) = true :=
    merge_congr_right pol a c (merge pol b c) (equiv_symm _ _ hbc)
  have h2 : equiv (merge pol a (merge pol b c)) (merge pol (merge pol a b) c) = true :=
    equiv_symm _ _ (merge_assoc pol a b c)
  have h3 : equiv (merge pol (merge pol a b) c) c = true :=
    equiv_trans _ _ _ (merge_congr_left pol (merge pol a b) b c hab) hbc
  exact equiv_trans _ _ _ h1 (equiv_trans _ _ _ h2 h3)

/-- Antisymmetry up to `equiv`: the order is a partial order on the quotient. -/
theorem absorbedBy_antisymm (pol : Bool) {a b : CompactTy} (hab : absorbedBy pol a b)
    (hba : absorbedBy pol b a) :
    equiv a b = true :=
  equiv_trans _ _ _ (equiv_symm _ _ hba) (equiv_trans _ _ _ (merge_comm pol b a) hab)

/-- `merge pol a b` is an upper bound of `a`. -/
theorem absorbedBy_merge_left (pol : Bool) (a b : CompactTy) (ha : wellFormed a = true) :
    absorbedBy pol a (merge pol a b) := by
  -- a ⊔ (a ⊔ b) ~ (a ⊔ a) ⊔ b ~ a ⊔ b
  exact equiv_trans _ _ _ (equiv_symm _ _ (merge_assoc pol a a b))
    (merge_congr_left pol (merge pol a a) a b (merge_idem pol a ha))

/-- …and of `b`. -/
theorem absorbedBy_merge_right (pol : Bool) (a b : CompactTy) (hb : wellFormed b = true) :
    absorbedBy pol b (merge pol a b) :=
  equiv_trans _ _ _ (merge_congr_right pol b (merge pol a b) (merge pol b a)
      (merge_comm pol a b))
    (equiv_trans _ _ _ (absorbedBy_merge_left pol b a hb) (merge_comm pol b a))

/-- …and it is the *least* one: anything above both is above it. No side
condition — this is associativity and congruence alone. -/
theorem merge_absorbedBy (pol : Bool) {a b c : CompactTy} (ha : absorbedBy pol a c)
    (hb : absorbedBy pol b c) :
    absorbedBy pol (merge pol a b) c :=
  equiv_trans _ _ _ (merge_assoc pol a b c)
    (equiv_trans _ _ _ (merge_congr_right pol a (merge pol b c) c hb) ha)

/-- Least upper bound **of the absorption order**, spelled out: `m` absorbs both
and is absorbed by anything that absorbs both. Not a statement about subtyping —
see [`absorbedBy`]. -/
def IsLeastAbsorber (pol : Bool) (a b m : CompactTy) : Prop :=
  absorbedBy pol a m ∧ absorbedBy pol b m ∧
    ∀ u : CompactTy, absorbedBy pol a u → absorbedBy pol b u → absorbedBy pol m u

/-- `emptyPosition` is the order's least element: it is below everything, with no side
condition (`absorbedBy_refl` needs `wellFormed`; this does not). -/
theorem absorbedBy_cempty (pol : Bool) (a : CompactTy) : absorbedBy pol emptyPosition a := by
  rw [absorbedBy, merge_cempty_left]
  exact equiv_refl a

theorem merge_is_least_absorber (pol : Bool) (a b : CompactTy) (ha : wellFormed a = true)
    (hb : wellFormed b = true) :
    IsLeastAbsorber pol a b (merge pol a b) :=
  ⟨absorbedBy_merge_left pol a b ha, absorbedBy_merge_right pol a b hb, fun _ hau hbu =>
    merge_absorbedBy pol hau hbu⟩

/-- **Uniqueness**: a least upper bound of two positions is the merge, up to
`equiv`. The merge is not *a* way to combine two bounds; it is the only one the
order admits. -/
theorem least_absorber_unique (pol : Bool) {a b m : CompactTy} (ha : wellFormed a = true)
    (hb : wellFormed b = true)
    (h : IsLeastAbsorber pol a b m) : equiv m (merge pol a b) = true :=
  absorbedBy_antisymm pol
    (h.2.2 (merge pol a b) (absorbedBy_merge_left pol a b ha) (absorbedBy_merge_right pol a b hb))
    (merge_absorbedBy pol h.1 h.2.1)

end CompactTy

end CclFormal
