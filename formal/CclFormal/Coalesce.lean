import CclFormal.Merge
import CclFormal.Subtyping

/-!
# `coalesce`: materializing a compact type back out as a `Ty`

The result distinguishes a concrete type, an unresolved position and rejection.
Slot rules and comparison exclusions are specified in `formal/design.md`,
"Materialization: the merge is a bound, and the least one".

Recursion decreases `(depth t, phase)`: `coalesce` has phase 1, and same-position shape
helpers have phase 0. Calls back into `coalesce` use shallower children.
The function slot has one domain; no folded-domain recursion occurs.
-/

namespace CclFormal
namespace CompactTy

/-- Rejections of the modeled materializer, not semantic nonexistence proofs. -/
inductive CoalesceError where
  /-- Bounds with no common shape at one position (`IncompatibleBounds`). Two or
  more concrete contributions is one way; a product with no fields is the same thing read one level
  down, since a positive merge intersects field sets and
  there is no zero-field product for the empty map to be. A conflicted tuple width is a third: two
  closed tuples of different widths have no merge. -/
  | incompatible
  /-- A `Data` slot whose alternatives do not reconcile (`DomainJoinConflict`). -/
  | domainJoin
  /-- A conflicted `fn` slot (`KindConflict` or `DomainJoinConflict`). -/
  | conflictedSlot
  /-- A record with mixed `Index`/`Name` keys (`UnresolvedPartial`). -/
  | partialRecord
  /-- An index-keyed position whose keys are not the dense prefix its width names, or which has no
  width. `materialize_record` asserts both away (`debug_assert!`, `unreachable!`), so no Rust
  outcome agrees with this one and the differential reports it if it is ever reached. -/
  | malformedTuple
deriving Repr, DecidableEq

/-- The type an atom contributes (`AtomKey::to_type`). -/
def atomTy : Atom → Ty
  | .prim b => .base b
  | .uintRange n => .uintRange n
  | .source s => .dataSource s
  | .txn => .txn

/-- The order on the `Int` chain: `0..𝑚 <: 0..𝑛` for `𝑚 ≤ 𝑛`, and every range below `Int`. -/
def intChainLe : Ty → Ty → Bool
  | .uintRange a, .uintRange b => decide (a ≤ b)
  | .uintRange _, .base .int => true
  | .base .int, .base .int => true
  | _, _ => false

/-- `u` is below `t` in the polarity's direction: a join keeps the greatest, a meet the least. -/
def intChainToward (pol : Bool) (u t : Ty) : Bool :=
  if pol then intChainLe u t else intChainLe t u

/-- Mirror of `absorb_uint_ranges` (`coalesce.rs`): where `Int` and ranges meet, the position
settles by `0..𝑚 <: 0..𝑛 <: Int`. A chain atom survives only when every chain atom beside it is
toward it, so a join keeps the greatest and a meet the least. -/
def absorbUIntRanges (pol : Bool) (ts : List Ty) : List Ty :=
  ts.filter fun t => !inIntChain t || ts.all fun u => !inIntChain u || intChainToward pol u t

/-- The atom contributions a position materializes: one type per distinct atom, then
`absorbUIntRanges`. -/
def atomShapes (pol : Bool) (atoms : List Atom) : List Ty :=
  absorbUIntRanges pol (atoms.map atomTy).eraseDups

/-- Re-attach the position's refinements, flattening as `Type::refined` does: an empty
refinement set is the bare type. -/
def attachRefinements (t : Ty) : Option (List Predicate) → Ty
  | none => t
  | some [] => t
  | some ps => match t with
    | .refined b qs => .refined b (qs ++ ps)
    | _ => .refined t ps

/-- A dense index-keyed map's payloads in *index* order.

A tuple is positional and the map's list order carries no information — `equiv` compares maps as
sets, mirroring the `BTreeMap` the Rust holds, whose iteration order is the key order. So the
payloads are read by index rather than by position. -/
def byIndex (n : Nat) (kvs : List (Nat × Ty)) : Option (List Ty) :=
  (List.range n).mapM (fun i => List.lookup i kvs)

/-- The tuple a width names, over its positions: `Ty.tuple` for a closed width and `Ty.openTuple`
for an open one. `none` for a conflict, which has no type. -/
def _root_.CclFormal.TupleWidth.shape : TupleWidth → Option (Nat × (List Ty → Ty))
  | .exactly n => some (n, Ty.tuple)
  | .atLeast n _ => some (n, Ty.openTuple)
  | .conflict => none

/-- Mirror of `materialize_record`'s index-keyed branch, given the payloads: a conflicted width is
`IncompatibleBounds`, and otherwise the keys must be exactly the positions `0..𝑛` the width lists,
which the Rust asserts. -/
def tupleShape (width : Option TupleWidth) (idxs : List Nat) (payloads : List (Option Ty)) :
    Except CoalesceError (Option Ty) :=
  match width with
  | some .conflict => .error .incompatible
  | none => .error .malformedTuple
  | some w =>
    match w.shape with
    | none => .error .malformedTuple
    | some (n, mkShape) =>
      if idxs.length == n && (List.range n).all (idxs.contains ·) then
        pure ((payloads.mapM id).bind fun ts => (byIndex n (idxs.zip ts)).map mkShape)
      else .error .malformedTuple

/-- The index keys of a map, if every key is one. -/
def indexKeys : List (FieldKey × CompactTy) → Option (List Nat)
  | [] => some []
  | (.idx n, _) :: rest => (indexKeys rest).map (n :: ·)
  | (.name _, _) :: _ => none

/-- The name keys of a map, if every key is one. -/
def nameKeys : List (FieldKey × CompactTy) → Option (List String)
  | [] => some []
  | (.name s, _) :: rest => (nameKeys rest).map (s :: ·)
  | (.idx _, _) :: _ => none

/-! ### Depth bounds for recursive child materialization

Shape helpers use these strict child-depth bounds. Same-position helper calls instead
decrease the second component of the lexicographic termination measure.
-/

theorem depth_cod_lt {a : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {c : Option (List Predicate)} {k : KindMerge} {ds cod : CompactTy} :
    depth cod < depth (CompactTy.mk a r v (some (k, ds, cod)) c wd) := by
  have h1 : depth cod ≤ optFnDepth (some (k, ds, cod)) := by
    simp only [optFnDepth]
    exact Nat.le_max_right _ _
  have h2 : optFnDepth (some (k, ds, cod))
      ≤ Nat.max (optRecDepth r) (Nat.max (optMapDepth v) (optFnDepth (some (k, ds, cod)))) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [depth]
  omega

theorem depth_dom_lt {a : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {c : Option (List Predicate)} {k : KindMerge} {cod d : CompactTy} :
    depth d < depth (CompactTy.mk a r v (some (k, d, cod)) c wd) := by
  have h1 : depth d ≤ optFnDepth (some (k, d, cod)) := by
    simp only [optFnDepth]
    exact Nat.le_max_left _ _
  have h2 : optFnDepth (some (k, d, cod))
      ≤ Nat.max (optRecDepth r) (Nat.max (optMapDepth v) (optFnDepth (some (k, d, cod)))) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [depth]
  omega

theorem depth_recordPayload_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)}
    {v : Option (List (FieldKey × CompactTy))} {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} {p : FieldKey × CompactTy} (h : p ∈ m) :
    depth p.2 < depth (CompactTy.mk a (some (m, L)) v f c wd) := by
  have h1 : depth p.2 ≤ optRecDepth (some (m, L)) := by
    simp only [optRecDepth]
    exact le_mapDepth h
  have h2 : optRecDepth (some (m, L))
      ≤ Nat.max (optRecDepth (some (m, L))) (Nat.max (optMapDepth v) (optFnDepth f)) :=
    Nat.le_max_left _ _
  rw [depth]
  omega

theorem depth_variantPayload_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} {p : FieldKey × CompactTy} (h : p ∈ m) :
    depth p.2 < depth (CompactTy.mk a r (some m) f c wd) := by
  have h1 : depth p.2 ≤ optMapDepth (some m) := by
    simp only [optMapDepth]
    exact le_mapDepth h
  have h2 : optMapDepth (some m)
      ≤ Nat.max (optRecDepth r) (Nat.max (optMapDepth (some m)) (optFnDepth f)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  rw [depth]
  omega

/-! The same three bounds phrased over an `attach` element, so `decreasing_by` can
find them without naming the lambda's binder. -/

theorem depth_recordAttach_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)}
    {v : Option (List (FieldKey × CompactTy))} {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} (rp : {x : FieldKey × CompactTy // x ∈ m}) :
    depth rp.1.2 < depth (CompactTy.mk a (some (m, L)) v f c wd) :=
  depth_recordPayload_lt rp.2

theorem depth_variantAttach_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} (vp : {x : FieldKey × CompactTy // x ∈ m}) :
    depth vp.1.2 < depth (CompactTy.mk a r (some m) f c wd) :=
  depth_variantPayload_lt vp.2

/-- Whether `π` is a path of `t`'s product tree: the root, or a position or field followed by a path
of its type. Paths stop at every type that is not a product (`docs/chl-spec.md`, "Joining tuples and
records"). -/
def _root_.CclFormal.Ty.hasPath : Ty → Path → Bool
  | _, [] => true
  | .refined b _, π => b.hasPath π
  | .tuple ts, .idx i :: π =>
    match h : ts[i]? with
    | some t => t.hasPath π
    | none => false
  | .openTuple ts, .idx i :: π =>
    match h : ts[i]? with
    | some t => t.hasPath π
    | none => false
  | .record fs, .name n :: π =>
    match h : lookupBy fs n with
    | some t => t.hasPath π
    | none => false
  | _, _ :: _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · omega
  · have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h); omega
  · have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h); omega
  · have := lookupBy_sizeOf h; omega

/-- A product's materialized type with its rows' refinements (`rowsRefinements`): the rows read
through the product's paths, beside the description its positions' and fields' types give, their
lifted refinements and range bounds. -/
def withRows (L : List (List Predicate)) (bare : Ty) : Ty :=
  attachRefinements bare
    (some (rowsRefinements bare.hasPath (bare.liftedRefinements [] ++ bare.leafBounds) L))

/-- Build a function type from two materialized halves, unresolved if either is. -/
def funTy (kind : FunKind) : Option Ty → Option Ty → Option Ty
  | some d, some c => some (.fn none kind d c)
  | _, _ => none

/-- Combine occupied-shape entries: zero is unresolved, one retains that entry,
and multiple entries are incompatible. An occupied but unresolved shape still counts.
Successful results retain the position's predicates. -/
def combine (shapes : List (Option Ty)) (refinements : Option (List Predicate)) :
    Except CoalesceError (Option Ty) :=
  match shapes with
  | [] => .ok none
  | [t] => .ok (t.map (attachRefinements · refinements))
  | _ => .error .incompatible

mutual

/-- Materialize occupied shapes and attach refinements.
Named helpers expose individual contributions to proofs. Passing the whole position
retains the termination measure across same-position calls. -/
def coalesce (pol : Bool) : CompactTy → Except CoalesceError (Option Ty)
  | t => do
    -- The position is passed whole to each contribution and destructured only
    -- afterwards: the measure below is stated on `t`, and matching on the
    -- constructor first would specialize it out from under the recursive calls.
    let recShape ← recordShapes pol t
    let varShape ← variantShapes pol t
    let funShape ← funShapes pol t
    match t with
    | .mk atoms recF varT fn refinements _ =>
      -- Whether a contribution is read is the *slot's* question, so the list's
      -- length is manifest here rather than something a lemma has to recover
      -- from the helper's branches. An absent slot's helper answers `none` and
      -- is not read.
      combine ((atomShapes pol atoms).map some
        ++ (if recF.isSome then [recShape] else [])
        ++ (if varT.isSome then [varShape] else [])
        ++ (if fn.isSome then [funShape] else [])) refinements
termination_by t => (depth t, 1)
decreasing_by all_goals (apply Prod.Lex.right; omega)

/-- Empty or mixed-key records are rejected before payload traversal.
Index keys produce the tuple the width names (`tupleShape`); names produce a record and ignore the
width, as `materialize_record` does. Payload failures propagate before the width is read. -/
def recordShapes (pol : Bool) : CompactTy → Except CoalesceError (Option Ty)
  | .mk _ none _ _ _ _ => pure none
  | .mk _ (some (m, L)) _ _ _ width =>
    if m.isEmpty then .error .incompatible
    else
      match indexKeys m with
      | some idxs => do
        let payloads ← m.attach.mapM fun rp => coalesce pol rp.1.2
        let shape ← tupleShape width idxs payloads
        pure (shape.map (withRows L))
      | none =>
        match nameKeys m with
        | some names => do
          let payloads ← m.attach.mapM fun rp => coalesce pol rp.1.2
          pure ((payloads.mapM id).map (fun ts => withRows L (Ty.record (names.zip ts))))
        | none => .error .partialRecord
termination_by t => (depth t, 0)
decreasing_by all_goals (apply Prod.Lex.left; exact depth_recordAttach_lt _)

/-- The variant slot's contribution: its arms, materialized in the map's order. -/
def variantShapes (pol : Bool) : CompactTy → Except CoalesceError (Option Ty)
  | .mk _ _ none _ _ _ => pure none
  | .mk _ _ (some m) _ _ _ => do
    let payloads ← m.attach.mapM fun vp => coalesce pol vp.1.2
    pure ((payloads.mapM id).map (fun ts => Ty.variant ((m.map Prod.fst).zip ts)))
termination_by t => (depth t, 0)
decreasing_by all_goals (apply Prod.Lex.left; exact depth_variantAttach_lt _)

/-- Whether this position **denotes several domains**: bare atoms, more than one distinct.
A `data` domain's atoms are alternatives, one candidate each, so several is the domain join.
Mirrors `denoted_domains` and `denotes_several_domains_ty` (`compact.rs`), including the shape
they read it on — atoms and nothing else. -/
def denotesSeveralDomains : CompactTy → Bool
  | .mk atoms none none none _ _ => atoms.eraseDups.length > 1
  | _ => false

/-- Materialize the codomain, check the kind, then materialize the domain.
Data functions reject bare domains with multiple distinct atoms. Rust's operand-level
disagreement flag is omitted; see `formal/design.md`, "The fn slot holds one domain". -/
def funShapes (pol : Bool) : CompactTy → Except CoalesceError (Option Ty)
  | .mk _ _ _ none _ _ => pure none
  | .mk _ _ _ (some (k, d, cod)) _ _ => do
    let c ← coalesce pol cod
    match k with
    | .conflict => .error .conflictedSlot
    | k =>
      if k == .data && denotesSeveralDomains d then
        .error .domainJoin
      else do
        let dt ← coalesce (!pol) d
        pure (funTy (if k == .data then .data else .compute) dt c)
termination_by t => (depth t, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    first
    | exact depth_cod_lt
    | exact depth_dom_lt

end

/-! ## Reading a contribution back

Each slot contributes an empty list when it is absent and a one-element list when it is present, and
`combine` accepts the concatenation only when it is a singleton. Together those are the shape
argument: materializing means exactly one
slot carries the position. -/

theorem combine_ok : ∀ {shapes : List (Option Ty)} {refinements : Option (List Predicate)}
    {ty : Ty},
    combine shapes refinements = .ok (some ty) → ∃ t, shapes = [some t] ∧ ty = attachRefinements t
      refinements
  | [], _, _, h => by simp [combine] at h
  | [x], refinements, ty, h => by
    rcases x with _ | t
    · simp [combine] at h
    · refine ⟨t, rfl, ?_⟩
      simp only [combine, Option.map_some, Except.ok.injEq, Option.some.injEq] at h
      exact h.symm
  | _ :: _ :: _, _, _, h => by simp [combine] at h

theorem recordShapes_none (pol : Bool) {as v f c} : recordShapes pol (.mk as none v f c wd) = .ok none
    := by
  rw [recordShapes]
  rfl

theorem variantShapes_none (pol : Bool) {as r f c} : variantShapes pol (.mk as r none f c wd) = .ok
    none := by
  rw [variantShapes]
  rfl

theorem funShapes_none (pol : Bool) {as r v c} : funShapes pol (.mk as r v none c wd) = .ok none := by
  rw [funShapes]
  rfl

/-! ## Reading a `mapM` back

`coalesce` materializes a keyed slot's payloads with `mapM` over `attach`, and every proof about a
keyed slot has to invert that. Two cases are enough: a proof
inducts on the map and peels one entry at a time. -/

theorem mapM_ok_nil {α β ε} {f : α → Except ε β} {l' : List β}
    (h : ([] : List α).mapM f = .ok l') : l' = [] := by
  simp only [List.mapM_nil] at h
  cases h
  rfl

theorem mapM_ok_cons {α β ε} {f : α → Except ε β} {a : α} {as : List α} {l' : List β}
    (h : (a :: as).mapM f = .ok l') :
    ∃ b bs, f a = .ok b ∧ as.mapM f = .ok bs ∧ l' = b :: bs := by
  rw [List.mapM_cons] at h
  rcases hfa : f a with e | b <;> rw [hfa] at h
  · cases h
  · rcases hbs : as.mapM f with e | bs <;> rw [hbs] at h
    · cases h
    · cases h
      exact ⟨b, bs, rfl, rfl, rfl⟩

theorem mapM_some_nil {α β} {f : α → Option β} {l' : List β}
    (h : ([] : List α).mapM f = some l') : l' = [] := by
  simp only [List.mapM_nil] at h
  cases h
  rfl

theorem mapM_some_cons {α β} {f : α → Option β} {a : α} {as : List α} {l' : List β}
    (h : (a :: as).mapM f = some l') :
    ∃ b bs, f a = some b ∧ as.mapM f = some bs ∧ l' = b :: bs := by
  rw [List.mapM_cons] at h
  rcases hfa : f a with _ | b <;> rw [hfa] at h
  · cases h
  · rcases hbs : as.mapM f with _ | bs <;> rw [hbs] at h
    · cases h
    · cases h
      exact ⟨b, bs, rfl, rfl, rfl⟩

theorem mapM_some_get {α β} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      l'.length = l.length ∧
        ∀ (i : Nat) (x : α) (y : β), l[i]? = some x → l'[i]? = some y → f x = some y
  | [], l', h => by
    cases mapM_some_nil h
    exact ⟨rfl, fun i x y hx _ => absurd hx (by simp)⟩
  | a :: as, l', h => by
    obtain ⟨b, bs, hfa, hbs, rfl⟩ := mapM_some_cons h
    obtain ⟨hlen, hget⟩ := mapM_some_get hbs
    refine ⟨by simp [hlen], fun i x y hx hy => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx
      subst hy
      exact hfa
    | succ n =>
      simp only [List.getElem?_cons_succ] at hx hy
      exact hget n x y hx hy

/-! ## Reading a tuple back

`tupleShape` succeeds only on an index-keyed map whose keys are the positions its width lists, so
what it returns is a tuple of exactly those positions: closed at a closed width and open at an open
one. -/

/-- The tuple a width names over positions `us`: closed at `exactly n`, open at `atLeast n _`. -/
def TupleOf (wd : Option TupleWidth) (n : Nat) (us : List Ty) (base : Ty) : Prop :=
  (wd = some (.exactly n) ∧ base = .tuple us) ∨ (∃ c, wd = some (.atLeast n c) ∧ base = .openTuple us)

theorem tupleShape_ok {wd : Option TupleWidth} {idxs : List Nat} {payloads : List (Option Ty)}
    {base : Ty} (h : tupleShape wd idxs payloads = .ok (some base)) :
    ∃ ts us, payloads.mapM id = some ts ∧ byIndex idxs.length (idxs.zip ts) = some us ∧
      TupleOf wd idxs.length us base := by
  have hgen : ∀ (n : Nat) (mkShape : List Ty → Ty),
      (if (idxs.length == n && (List.range n).all (idxs.contains ·)) = true then
        (pure ((payloads.mapM id).bind fun ts => (byIndex n (idxs.zip ts)).map mkShape) :
          Except CoalesceError (Option Ty))
      else .error .malformedTuple) = .ok (some base) →
      n = idxs.length ∧ ∃ ts us, payloads.mapM id = some ts ∧ byIndex n (idxs.zip ts) = some us ∧
        base = mkShape us := by
    intro n mkShape hn
    by_cases hd : (idxs.length == n && (List.range n).all (idxs.contains ·)) = true
    · rw [if_pos hd] at hn
      have hlen : idxs.length = n := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        exact hd.1
      refine ⟨hlen.symm, ?_⟩
      rcases hts : payloads.mapM id with _ | ts <;> rw [hts] at hn
      · cases hn
      · rcases hus : byIndex n (idxs.zip ts) with _ | us <;>
          simp only [hus, Option.bind_some, Option.map_none, Option.map_some] at hn
        · cases hn
        · cases hn
          exact ⟨ts, us, rfl, hus, rfl⟩
    · rw [if_neg hd] at hn
      cases hn
  rcases wd with _ | (n | ⟨n, c⟩ | _)
  · cases h
  · obtain ⟨rfl, ts, us, hts, hus, rfl⟩ := hgen n .tuple h
    exact ⟨ts, us, hts, hus, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, ts, us, hts, hus, rfl⟩ := hgen n .openTuple h
    exact ⟨ts, us, hts, hus, .inr ⟨c, rfl, rfl⟩⟩
  · cases h

/-! ## Keys of a materialized map

`indexKeys`/`nameKeys` succeed exactly when every key is of one kind, so the map's
key list is the returned list re-tagged. -/

theorem indexKeys_keys : ∀ {m : List (FieldKey × CompactTy)} {idxs : List Nat},
    indexKeys m = some idxs → m.map Prod.fst = idxs.map FieldKey.idx
  | [], idxs, h => by simp [indexKeys] at h; simp [← h]
  | (.idx n, v) :: m, idxs, h => by
    simp only [indexKeys, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    simpa using indexKeys_keys hrest
  | (.name s, v) :: m, idxs, h => by simp [indexKeys] at h

theorem nameKeys_keys : ∀ {m : List (FieldKey × CompactTy)} {names : List String},
    nameKeys m = some names → m.map Prod.fst = names.map FieldKey.name
  | [], names, h => by simp [nameKeys] at h; simp [← h]
  | (.name s, v) :: m, names, h => by
    simp only [nameKeys, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    simpa using nameKeys_keys hrest
  | (.idx n, v) :: m, names, h => by simp [nameKeys] at h

/-! ## The comparison the differential uses

Refinements compare as propositions, each atom read as itself (`propEquiv`): the Rust's refinement
set is deduplicated and insertion-ordered, and the model appends, so a positional comparison would
report an order difference as a divergence. A product's rows reach both sides as one disjunction,
which the comparison reads up to the order of its rows and conjuncts. Binders compare normally. The
harness erases them on its side, because `CompactTy` has no binder slot and the model can only ever
emit `none`. -/

mutual

def tyEquiv : Ty → Ty → Bool
  | .base a, .base b => a == b
  | .uintRange a, .uintRange b => a == b
  | .dataSource a, .dataSource b => a == b
  | .txn, .txn => true
  | .fn n0 k0 d0 c0, .fn n1 k1 d1 c1 => n0 == n1 && k0 == k1 && tyEquiv d0 d1 && tyEquiv c0 c1
  | .tuple a, .tuple b => tyEquivSeq a b
  | .openTuple a, .openTuple b => tyEquivSeq a b
  | .record a, .record b => tyEquivRec a b
  | .variant a, .variant b => tyEquivVar a b
  | .refined b1 p1, .refined b2 p2 => tyEquiv b1 b2 && propEquiv p1 p2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

def tyEquivSeq : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => tyEquiv x y && tyEquivSeq xs ys
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

def tyEquivRec : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (n1, t1) :: xs, (n2, t2) :: ys => n1 == n2 && tyEquiv t1 t2 && tyEquivRec xs ys
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

def tyEquivVar : List (FieldKey × Ty) → List (FieldKey × Ty) → Bool
  | [], [] => true
  | (k1, t1) :: xs, (k2, t2) :: ys => k1 == k2 && tyEquiv t1 t2 && tyEquivVar xs ys
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

end

/-- The outcome the harness reports, and whether the model agrees with it. -/
inductive CoalesceOutcome where
  | ok (t : Ty)
  | unresolved
  | err (kind : String)

def coalesceAgrees (want : Except CoalesceError (Option Ty)) (got : CoalesceOutcome) : Bool :=
  match want, got with
  | .ok (some t), .ok u => tyEquiv t u
  | .ok none, .unresolved => true
  | .error e, .err kind =>
      match e with
      | .incompatible => kind == "IncompatibleBounds"
      | .domainJoin => kind == "DomainJoinConflict"
      -- The comparison admits these Rust error categories for a conflicted model slot.
      -- Rust materializes the domain before selecting its final kind error; the model's
      -- conflict branch runs before domain materialization. This is not exact diagnostic
      -- equivalence, and no domain-list payload is omitted by the current representation.
      | .conflictedSlot =>
          kind == "KindConflict" || kind == "DomainJoinConflict"
            || kind == "IncompatibleBounds"
      | .partialRecord => kind == "UnresolvedPartial"
      | .malformedTuple => false
  | _, _ => false

end CompactTy
end CclFormal
