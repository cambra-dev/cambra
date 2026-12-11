import CclFormal.Merge
import CclFormal.Subtyping

/-!
# `coalesce`: materializing a compact type back out as a `Ty`

The result distinguishes a concrete type, an unresolved position and rejection.
Slot rules and comparison exclusions are specified in `formal/design.md`,
"Materialization: the merge is a bound, and the least one".

Recursion decreases `(depth t, phase)`: `coalesce` has phase 1, and same-position shape
helpers have phase 0. Calls back into `coalesce` use shallower children.
Function-slot recursion reads the operands' merged domain and codomain, no deeper than the
operands themselves (`depth_opsDomain_lt`, `depth_opsCodomain_lt`).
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

/-! ### A function slot's operands

A function slot keeps each operand's domain and codomain (`MergeTree`). It materializes as one
function. The domain is the operands' domains merged at the domain's polarity (`opsDomain`). At
positive polarity the codomain is the operands' codomains merged. At negative polarity a `compute`
slot's codomain is the meet of each operand's codomain conditioned on that operand's domain: where
the argument lies in the operand's domain, the operand's codomain, and elsewhere no constraint
(`conditionedOperand`). Each condition is read off its own operand alone, so the meet does not
depend on the other operands' domains. The materialized codomain is then read under the merged
domain's facts (`Ty.underFacts`), which drops what every argument satisfies. See
`formal/design.md`, "The function slot keeps its operands". -/

/-- `p` where `g` holds, and true elsewhere: `not g or p`. -/
def _root_.CclFormal.Predicate.implies (g p : Predicate) : Predicate :=
  .binop "or" (.unop "not" g) p

/-- The bounds of the widest atom of the `Int` chain among `atoms`, where that atom is a range. A
position's range leaf is that atom at positive polarity and a narrower one at negative polarity
(`absorbUIntRanges`), so its values satisfy these bounds at either. -/
def widestBound (atoms : List Atom) : List Predicate :=
  match widestRank atoms with
  | some (.range n) => rangeBound n
  | _ => []

mutual

/-- What a position states about its value, read at its root: its refinements, the bounds of its
widest range atom (`widestBound`), and for a product each field's description at the field's path
beside the refinements its rows give (`rowsRefinements`). The `CompactTy` counterpart of
`type_description` (`rows.rs`) on the materialized type. -/
def description : CompactTy → List Predicate
  | .mk atoms recF _ _ c _ => c.getD [] ++ widestBound atoms ++ recordDescription recF

/-- A record slot's description: its fields', then what its rows give beside them. -/
def recordDescription :
    Option (List (FieldKey × CompactTy) × List (List Predicate)) → List Predicate
  | none => []
  | some (m, L) => fieldsDescription m ++ rowsRefinements (mapHasPath m) (fieldsDescription m) L

/-- Each field's and position's description, read at the root (`Predicate.liftPart`). -/
def fieldsDescription : List (FieldKey × CompactTy) → List Predicate
  | [] => []
  | (k, v) :: m => (description v).map (Predicate.liftPart k) ++ fieldsDescription m

end

/-- What a domain states about its function's argument, read in the codomain's frame: its
description at the binder. -/
def binderFacts (d : CompactTy) : List Predicate := d.description.map Predicate.atBinder

/-- A range atom released to `Int`, every other atom as it is. -/
def releaseRange : Atom → Atom
  | .uintRange _ => .prim .int
  | a => a

/-- The bounds of every range atom of a list. -/
def rangeBounds : List Atom → List Predicate
  | [] => []
  | .uintRange n :: as => rangeBound n ++ rangeBounds as
  | _ :: as => rangeBounds as

/-- A domain restricted to where `g` holds: `g` joins its refinements. -/
def restrictedTo (g : Predicate) : CompactTy → CompactTy
  | .mk atoms recF varT fn c wd => .mk atoms recF varT fn (c.map (g :: ·)) wd

mutual

/-- A negative position constraining its value where `g` holds and nowhere else. Each refinement
`p` becomes `not g or p`. A range atom is released to `Int` beside its bounds conditioned the same
way, because a range leaf has no spelling for a condition. Fields, positions and arms are
conditioned in turn, a tuple's position `𝑖` under the `𝑖` positions before it
(`Predicate.weakenAt`). A function's codomain is conditioned under its binder (`Predicate.weaken`),
and a `compute` function's domain is restricted to `g` (`restrictedTo`). A `data` function's domain
is the map's own and is kept as it is, so there the result constrains more than `g` names. -/
def conditioned (g : Predicate) : CompactTy → CompactTy
  | .mk atoms recF varT fn c wd =>
    .mk (atoms.map releaseRange) (conditionedRecord g recF) (conditionedVariant g varT)
      (conditionedFn g fn) (c.map fun ps => (ps ++ rangeBounds atoms).map (Predicate.implies g)) wd

def conditionedRecord (g : Predicate) :
    Option (List (FieldKey × CompactTy) × List (List Predicate)) →
      Option (List (FieldKey × CompactTy) × List (List Predicate))
  | none => none
  | some (m, L) => some (conditionedFields g m, L.map (·.map (Predicate.implies g)))

def conditionedVariant (g : Predicate) :
    Option (List (FieldKey × CompactTy)) → Option (List (FieldKey × CompactTy))
  | none => none
  | some m => some (conditionedArms g m)

def conditionedFields (g : Predicate) : List (FieldKey × CompactTy) → List (FieldKey × CompactTy)
  | [] => []
  | (k, v) :: m => (k, conditioned (g.weakenAt k) v) :: conditionedFields g m

def conditionedArms (g : Predicate) : List (FieldKey × CompactTy) → List (FieldKey × CompactTy)
  | [] => []
  | (k, v) :: m => (k, conditioned g v) :: conditionedArms g m

def conditionedFn (g : Predicate) :
    Option (KindMerge × MergeTree (CompactTy × CompactTy)) →
      Option (KindMerge × MergeTree (CompactTy × CompactTy))
  | none => none
  | some (k, t) => some (k, conditionedOps g (k == .data) t)

def conditionedOps (g : Predicate) (data : Bool) :
    MergeTree (CompactTy × CompactTy) → MergeTree (CompactTy × CompactTy)
  | .leaf (d, c) => .leaf (if data then d else restrictedTo g d, conditioned g.weaken c)
  | .node l r => .node (conditionedOps g data l) (conditionedOps g data r)

end

/-- An operand's codomain conditioned on its domain `d`'s binder facts, and as it is where `d`
states nothing. -/
def conditionedOperand (d c : CompactTy) : CompactTy :=
  match binderFacts d with
  | [] => c
  | gs => conditioned (andAll gs) c

/-- The operands' domains, merged at polarity `pol`, the domain's. -/
def opsDomain (pol : Bool) : MergeTree (CompactTy × CompactTy) → CompactTy
  | .leaf (d, _) => d
  | .node l r => merge pol (opsDomain pol l) (opsDomain pol r)

/-- The operands' codomains merged at polarity `pol`, the slot's. At negative polarity a slot of
any kind but `data` conditions each on its own domain (`conditionedOperand`). -/
def opsCodomain (pol : Bool) (k : KindMerge) : MergeTree (CompactTy × CompactTy) → CompactTy
  | .leaf (d, c) => if pol || k == .data then c else conditionedOperand d c
  | .node l r => merge pol (opsCodomain pol k l) (opsCodomain pol k r)

/-! ### Reading a codomain under its binder's facts

Where the argument lies in the merged domain, every one of the domain's binder facts holds, so a
condition's conjunct that one of them entails holds as well. Reading the codomain under those facts
drops such conjuncts; where a condition is left with none, the conditioned refinement is the
refinement alone. A range bound released by a condition the facts discharge (`conditioned`) goes
back into its leaf, so a function whose operands' domains agree materializes as the unconditioned
meet would. -/

/-- Whether one of `facts` entails `q` propositionally (`propEntails`). A merged domain's facts
are joins, each the disjunction of what the operands' domains state there, so an operand's own
predicate is rarely one of them but is entailed by one where every operand states it. -/
def discharges (facts : List Predicate) (q : Predicate) : Bool :=
  facts.any fun f => propEntails [f] [q]

/-- `p` read with every part that one of `facts` discharges (`discharges`) taken as true, where it
stands under `and`, `or` and `not`: `.inl b` where that settles `p` to `b`, and otherwise `.inr` of
what remains. Any other predicate is an atom, read as itself. -/
def _root_.CclFormal.Predicate.underFacts (facts : List Predicate) :
    Predicate → Bool ⊕ Predicate
  | .binop op a b =>
    if discharges facts (.binop op a b) then .inl true
    else if op = "and" then
      match a.underFacts facts, b.underFacts facts with
      | .inl false, _ => .inl false
      | _, .inl false => .inl false
      | .inl true, r => r
      | r, .inl true => r
      | .inr a', .inr b' => .inr (.binop "and" a' b')
    else if op = "or" then
      match a.underFacts facts, b.underFacts facts with
      | .inl true, _ => .inl true
      | _, .inl true => .inl true
      | .inl false, r => r
      | r, .inl false => r
      | .inr a', .inr b' => .inr (.binop "or" a' b')
    else .inr (.binop op a b)
  | .unop op a =>
    if discharges facts (.unop op a) then .inl true
    else if op = "not" then
      match a.underFacts facts with
      | .inl v => .inl (!v)
      | .inr a' => .inr (.unop "not" a')
    else .inr (.unop op a)
  | p => if discharges facts p then .inl true else .inr p

/-- The `𝑛` of a range's upper bound `ltBound 𝑛`. -/
def _root_.CclFormal.Predicate.rangeLimit? : Predicate → Option Nat
  | .binop "lt" .elem (.litInt (.ofNat n)) => some n
  | _ => none

/-- Whether reading `p` under the facts left one of a range's bounds that `p` was not as written: a
bound a discharged condition released. -/
def freedBound (p : Predicate) : Bool ⊕ Predicate → Bool
  | .inr q => q != p && (q == geZero || q.rangeLimit?.isSome)
  | .inl _ => false

/-- A refinement as the facts leave it: dropped where they settle it true, kept as written where
they settle it false, and otherwise what remains of it. -/
def settled : Predicate × (Bool ⊕ Predicate) → Option Predicate
  | (_, .inl true) => none
  | (p, .inl false) => some p
  | (_, .inr q) => some q

/-- A leaf of the `Int` chain, with its range's limit: `some none` for `Int`, `some (some 𝑛)` for
`0..𝑛`, and `none` off the chain. -/
def chainLimit : Ty → Option (Option Nat)
  | .base .int => some none
  | .uintRange n => some (some n)
  | _ => none

/-- A refinement layer over `b` read under the facts. Where the facts free both of a range's bounds
at a leaf of the `Int` chain, the leaf becomes the narrowest range they and the leaf name, and the
freed bounds leave the refinements. -/
def refinedUnder (facts : List Predicate) (b : Ty) (ps : List Predicate) : Ty :=
  let read := ps.map fun p => (p, p.underFacts facts)
  let freed := read.filter fun e => freedBound e.1 e.2
  let limits := freed.filterMap fun e => match e.2 with
    | .inr q => q.rangeLimit?
    | .inl _ => none
  let freesFloor := freed.any fun e => match e.2 with
    | .inr q => q == geZero
    | .inl _ => false
  match chainLimit b, limits.min?, freesFloor with
  | some leaf, some n, true =>
    attachRefinements (.uintRange (match leaf with | none => n | some m => min m n))
      (some ((read.filter fun e => !freedBound e.1 e.2).filterMap settled))
  | _, _, _ => attachRefinements b (some (read.filterMap settled))

mutual

/-- A materialized type read under `facts`, predicates about the binders around it: each refinement
layer by `refinedUnder`, and a function's codomain and a tuple's position after the first under the
facts read one binder further out than the one before (`Predicate.weaken`). -/
def _root_.CclFormal.Ty.underFacts (facts : List Predicate) : Ty → Ty
  | .refined b ps => refinedUnder facts (Ty.underFacts facts b) ps
  | .fn n k d c => .fn n k (Ty.underFacts facts d) (Ty.underFacts (facts.map Predicate.weaken) c)
  | .tuple ts => .tuple (Ty.underFactsSeq facts ts)
  | .openTuple ts => .openTuple (Ty.underFactsSeq facts ts)
  | .record fs => .record (Ty.underFactsFields facts fs)
  | .variant kvs => .variant (Ty.underFactsTags facts kvs)
  | .base b => .base b
  | .uintRange n => .uintRange n
  | .dataSource s => .dataSource s
  | .txn => .txn

def _root_.CclFormal.Ty.underFactsSeq (facts : List Predicate) : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.underFacts facts t :: Ty.underFactsSeq (facts.map Predicate.weaken) ts

def _root_.CclFormal.Ty.underFactsFields (facts : List Predicate) :
    List (String × Ty) → List (String × Ty)
  | [] => []
  | (n, t) :: fs => (n, Ty.underFacts facts t) :: Ty.underFactsFields facts fs

def _root_.CclFormal.Ty.underFactsTags (facts : List Predicate) :
    List (FieldKey × Ty) → List (FieldKey × Ty)
  | [] => []
  | (k, t) :: kvs => (k, Ty.underFacts facts t) :: Ty.underFactsTags facts kvs

end

/-- A materialized codomain read under its function's binder: a negative `compute` slot's under the
merged domain `dm`'s binder facts, and every other as it is. -/
def codomainUnder (pol : Bool) (k : KindMerge) (dm : CompactTy) (c : Ty) : Ty :=
  if pol || k == .data then c else c.underFacts (binderFacts dm)

/-! ### Depth bounds for recursive child materialization

Shape helpers use these strict child-depth bounds. Same-position helper calls instead
decrease the second component of the lexicographic termination measure.
-/

theorem depth_restrictedTo (g : Predicate) (d : CompactTy) : depth (restrictedTo g d) = depth d := by
  rcases d with ⟨a, r, v, f, c, wd⟩
  rfl

mutual

theorem depth_conditioned (g : Predicate) : (t : CompactTy) → depth (conditioned g t) = depth t
  | .mk a r v f c wd => by
    simp only [conditioned, depth]
    rw [optRecDepth_conditionedRecord g r, optMapDepth_conditionedVariant g v,
      optFnDepth_conditionedFn g f]

theorem optRecDepth_conditionedRecord (g : Predicate) :
    (r : Option (List (FieldKey × CompactTy) × List (List Predicate))) →
      optRecDepth (conditionedRecord g r) = optRecDepth r
  | none => rfl
  | some (m, L) => by
    simp only [conditionedRecord, optRecDepth]
    exact mapDepth_conditionedFields g m

theorem optMapDepth_conditionedVariant (g : Predicate) :
    (v : Option (List (FieldKey × CompactTy))) →
      optMapDepth (conditionedVariant g v) = optMapDepth v
  | none => rfl
  | some m => by
    simp only [conditionedVariant, optMapDepth]
    exact mapDepth_conditionedArms g m

theorem mapDepth_conditionedFields (g : Predicate) :
    (m : List (FieldKey × CompactTy)) → mapDepth (conditionedFields g m) = mapDepth m
  | [] => rfl
  | (k, w) :: m => by
    simp only [conditionedFields, mapDepth]
    rw [depth_conditioned (g.weakenAt k) w, mapDepth_conditionedFields g m]

theorem mapDepth_conditionedArms (g : Predicate) :
    (m : List (FieldKey × CompactTy)) → mapDepth (conditionedArms g m) = mapDepth m
  | [] => rfl
  | (k, w) :: m => by
    simp only [conditionedArms, mapDepth]
    rw [depth_conditioned g w, mapDepth_conditionedArms g m]

theorem optFnDepth_conditionedFn (g : Predicate) :
    (f : Option (KindMerge × MergeTree (CompactTy × CompactTy))) →
      optFnDepth (conditionedFn g f) = optFnDepth f
  | none => rfl
  | some (k, t) => by
    simp only [conditionedFn, optFnDepth]
    exact opsDepth_conditionedOps g _ t

theorem opsDepth_conditionedOps (g : Predicate) (data : Bool) :
    (t : MergeTree (CompactTy × CompactTy)) → opsDepth (conditionedOps g data t) = opsDepth t
  | .leaf (d, c) => by
    simp only [conditionedOps, opsDepth]
    rw [depth_conditioned g.weaken c]
    split <;> simp [depth_restrictedTo]
  | .node l r => by
    simp only [conditionedOps, opsDepth]
    rw [opsDepth_conditionedOps g data l, opsDepth_conditionedOps g data r]

end

theorem depth_conditionedOperand (d c : CompactTy) :
    depth (conditionedOperand d c) = depth c := by
  unfold conditionedOperand
  split
  · rfl
  · exact depth_conditioned _ c

theorem depth_opsDomain_le (pol : Bool) :
    (t : MergeTree (CompactTy × CompactTy)) → depth (opsDomain pol t) ≤ opsDepth t
  | .leaf (d, c) => by simp only [opsDomain, opsDepth]; exact Nat.le_max_left _ _
  | .node l r => by
    simp only [opsDomain, opsDepth]
    have hl := depth_opsDomain_le pol l
    have hr := depth_opsDomain_le pol r
    exact Nat.le_trans (merge_depth_le pol (opsDomain pol l) (opsDomain pol r))
      (Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _), Nat.le_trans hr (Nat.le_max_right _ _)⟩)

theorem depth_opsCodomain_le (pol : Bool) (k : KindMerge) :
    (t : MergeTree (CompactTy × CompactTy)) → depth (opsCodomain pol k t) ≤ opsDepth t
  | .leaf (d, c) => by
    simp only [opsCodomain, opsDepth]
    split
    · exact Nat.le_max_right _ _
    · rw [depth_conditionedOperand]; exact Nat.le_max_right _ _
  | .node l r => by
    simp only [opsCodomain, opsDepth]
    have hl := depth_opsCodomain_le pol k l
    have hr := depth_opsCodomain_le pol k r
    exact Nat.le_trans (merge_depth_le pol (opsCodomain pol k l) (opsCodomain pol k r))
      (Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _), Nat.le_trans hr (Nat.le_max_right _ _)⟩)

theorem opsDepth_lt {a : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {c : Option (List Predicate)} {k : KindMerge} {t : MergeTree (CompactTy × CompactTy)} :
    opsDepth t < depth (CompactTy.mk a r v (some (k, t)) c wd) := by
  have h2 : optFnDepth (some (k, t))
      ≤ Nat.max (optRecDepth r) (Nat.max (optMapDepth v) (optFnDepth (some (k, t)))) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [depth]
  simp only [optFnDepth] at h2 ⊢
  omega

theorem depth_opsDomain_lt {a : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {c : Option (List Predicate)} {k : KindMerge} {t : MergeTree (CompactTy × CompactTy)}
    (pol : Bool) :
    depth (opsDomain pol t) < depth (CompactTy.mk a r v (some (k, t)) c wd) :=
  Nat.lt_of_le_of_lt (depth_opsDomain_le pol t) opsDepth_lt

theorem depth_opsCodomain_lt {a : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {c : Option (List Predicate)} {k : KindMerge} {t : MergeTree (CompactTy × CompactTy)}
    (pol : Bool) (k' : KindMerge) :
    depth (opsCodomain pol k' t) < depth (CompactTy.mk a r v (some (k, t)) c wd) :=
  Nat.lt_of_le_of_lt (depth_opsCodomain_le pol k' t) opsDepth_lt

theorem depth_recordPayload_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)}
    {v : Option (List (FieldKey × CompactTy))} {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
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
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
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
    {v : Option (List (FieldKey × CompactTy))} {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {c : Option (List Predicate)} (rp : {x : FieldKey × CompactTy // x ∈ m}) :
    depth rp.1.2 < depth (CompactTy.mk a (some (m, L)) v f c wd) :=
  depth_recordPayload_lt rp.2

theorem depth_variantAttach_lt {a : List Atom} {m : List (FieldKey × CompactTy)}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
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
Mirrors `denoted_domains` (`compact.rs`), including the shape it reads it on: atoms and nothing
else. A refinement beside the atoms makes them one domain that collided, as a record or a function
does; an empty refinement set refines nothing. -/
def denotesSeveralDomains : CompactTy → Bool
  | .mk atoms none none none none _ => atoms.eraseDups.length > 1
  | .mk atoms none none none (some []) _ => atoms.eraseDups.length > 1
  | _ => false

/-- Materialize the codomain, check the kind, then materialize the domain.
The domain is the operands' domains merged (`opsDomain`), and the codomain the operands' codomains
merged, each conditioned on its domain where the slot is a negative `compute` one (`opsCodomain`)
and then read under the merged domain's binder facts (`codomainUnder`). Data functions reject a
merged domain of several distinct bare atoms. Rust reads a disagreement off two operands' domains
before they merge, which this test does not; see `formal/design.md`, "The function slot keeps its
operands". -/
def funShapes (pol : Bool) : CompactTy → Except CoalesceError (Option Ty)
  | .mk _ _ _ none _ _ => pure none
  | .mk _ _ _ (some (k, t)) _ _ => do
    let c ← coalesce pol (opsCodomain pol k t)
    match k with
    | .conflict => .error .conflictedSlot
    | k =>
      if k == .data && denotesSeveralDomains (opsDomain (!pol) t) then
        .error .domainJoin
      else do
        let dt ← coalesce (!pol) (opsDomain (!pol) t)
        pure (funTy (if k == .data then .data else .compute) dt
          (c.map (codomainUnder pol k (opsDomain (!pol) t))))
termination_by t => (depth t, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    first
    | exact depth_opsCodomain_lt _ _
    | exact depth_opsDomain_lt _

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

/-! ## A negative function slot, materialized

`x > 0 ⇒ 0..5` met with `x > 0 ⇒ 0..3` is `x > 0 ⇒ 0..3`: the merged domain's fact discharges both
conditions, and their released bounds go back into the leaf. `x == 1 ⇒ r > 0` met with
`x == -1 ⇒ r < 0` keeps each codomain under its own domain. -/

private def gtZero : Predicate := .binop "gt" .elem (.litInt 0)
private def intWith (ps : List Predicate) : CompactTy := .mk [.prim .int] none none none (some ps) none
private def rangeWith (n : Nat) (ps : List Predicate) : CompactTy :=
  .mk [.uintRange n] none none none (some ps) none
private def computeFn (d c : CompactTy) : CompactTy :=
  .mk [] none none (some (.compute, .leaf (d, c))) (some []) none
private def materializes (t : CompactTy) (want : Ty) : Bool :=
  match coalesce false t with
  | .ok (some got) => got == want
  | _ => false

#guard materializes (merge false (computeFn (intWith [gtZero]) (rangeWith 5 []))
    (computeFn (intWith [gtZero]) (rangeWith 3 [])))
  (.fn none .compute (.refined (.base .int) [.binop "or" gtZero gtZero]) (.uintRange 3))
#guard materializes (computeFn (intWith [gtZero]) (rangeWith 5 [.binop "eq" .elem (.litInt 2)]))
  (.fn none .compute (.refined (.base .int) [gtZero])
    (.refined (.uintRange 5) [.binop "eq" .elem (.litInt 2)]))
#guard
  let eqTo (n : Int) : Predicate := .binop "eq" .elem (.litInt n)
  let cmp (op : String) : Predicate := .binop op .elem (.litInt 0)
  materializes (merge false (computeFn (intWith [eqTo 1]) (intWith [cmp "gt"]))
      (computeFn (intWith [eqTo (-1)]) (intWith [cmp "lt"])))
    (.fn none .compute (.refined (.base .int) [.binop "or" (eqTo 1) (eqTo (-1))])
      (.refined (.base .int)
        [Predicate.implies (eqTo 1).atBinder (cmp "gt"),
         Predicate.implies (eqTo (-1)).atBinder (cmp "lt")]))

/-! ## The comparison the differential uses

Refinements compare as propositions, `not` read as negation and every other atom as itself
(`classicalEquiv`): the Rust's refinement set is deduplicated and insertion-ordered, and the model
appends, so a positional comparison would report an order difference as a divergence. A conditioned
codomain's condition is a conjunction under `not` (`conditioned`), and the two sides may order its
conjuncts differently. A product's rows reach both sides as one disjunction,
which the comparison reads up to the order of its rows and conjuncts. A record's fields and a
variant's tags compare as keyed sets: the Rust keeps both in a `BTreeMap`, and the model's keyed
merge (`unionMap`) appends the keys only its second operand holds, which coalesce reaches when it
merges a function slot's operands (`opsCodomain`). Binders compare normally. The harness erases them
on its side, because `CompactTy` has no binder slot and the model can only ever emit `none`. -/

/-- `sizeOf` of a looked-up type is below the list's. -/
theorem lookup_sizeOf_ty {α : Type} [BEq α] [SizeOf α] {m : List (α × Ty)} {k : α} {w : Ty}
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

mutual

def tyEquiv : Ty → Ty → Bool
  | .base a, .base b => a == b
  | .uintRange a, .uintRange b => a == b
  | .dataSource a, .dataSource b => a == b
  | .txn, .txn => true
  | .fn n0 k0 d0 c0, .fn n1 k1 d1 c1 => n0 == n1 && k0 == k1 && tyEquiv d0 d1 && tyEquiv c0 c1
  | .tuple a, .tuple b => tyEquivSeq a b
  | .openTuple a, .openTuple b => tyEquivSeq a b
  | .record a, .record b => tyEquivRecIn a b && tyEquivRecIn b a
  | .variant a, .variant b => tyEquivVarIn a b && tyEquivVarIn b a
  | .refined b1 p1, .refined b2 p2 => tyEquiv b1 b2 && classicalEquiv p1 p2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

def tyEquivSeq : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => tyEquiv x y && tyEquivSeq xs ys
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b

/-- Whether each field of `a` is a field of `b` at an equivalent type. -/
def tyEquivRecIn : List (String × Ty) → List (String × Ty) → Bool
  | [], _ => true
  | (n, t) :: xs, b =>
      (match h : b.lookup n with
       | some u => tyEquiv t u
       | none => false) && tyEquivRecIn xs b
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  · have := lookup_sizeOf_ty h
    simp
    omega
  · simp
    omega

/-- Whether each tag of `a` is a tag of `b` with an equivalent payload. -/
def tyEquivVarIn : List (FieldKey × Ty) → List (FieldKey × Ty) → Bool
  | [], _ => true
  | (k, t) :: xs, b =>
      (match h : b.lookup k with
       | some u => tyEquiv t u
       | none => false) && tyEquivVarIn xs b
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  · have := lookup_sizeOf_ty h
    simp
    omega
  · simp
    omega

end

mutual

/-- Whether `q` reads one of the `𝑤` binders nearest it. -/
def predReadsWithin (w : Nat) : Predicate → Bool
  | .piBound k => k < w
  | .unop _ a => predReadsWithin w a
  | .binop _ a b => predReadsWithin w a || predReadsWithin w b
  | .proj a _ => predReadsWithin w a
  | .app f a => predReadsWithin w f || predReadsWithin w a
  | .lam b => predReadsWithin w b
  | .cast v rs => predReadsWithin w v || predReadsWithinSeq w rs
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => false

def predReadsWithinSeq (w : Nat) : List Predicate → Bool
  | [] => false
  | q :: qs => predReadsWithin w q || predReadsWithinSeq w qs

end

mutual

/-- Whether `t` reads one of the `𝑤` binders nearest it. A function's codomain sits under one
more binder, and a tuple's position `𝑘` under `𝑘` more, one for each earlier position. -/
def tyReadsWithin (w : Nat) : Ty → Bool
  | .fn _ _ d c => tyReadsWithin w d || tyReadsWithin (w + 1) c
  | .tuple ts => tyReadsWithinSeq w ts
  | .openTuple ts => tyReadsWithinSeq w ts
  | .record fs => tyReadsWithinFields w fs
  | .variant tags => tyReadsWithinTags w tags
  | .refined b ps => tyReadsWithin w b || predReadsWithinSeq w ps
  | .base _ | .uintRange _ | .dataSource _ | .txn => false
termination_by t => sizeOf t

/-- A tuple's positions, the first under `𝑤` binders and each later one under one more. -/
def tyReadsWithinSeq (w : Nat) : List Ty → Bool
  | [] => false
  | t :: ts => tyReadsWithin w t || tyReadsWithinSeq (w + 1) ts
termination_by ts => sizeOf ts

def tyReadsWithinFields (w : Nat) : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => tyReadsWithin w t || tyReadsWithinFields w fs
termination_by fs => sizeOf fs

def tyReadsWithinTags (w : Nat) : List (FieldKey × Ty) → Bool
  | [] => false
  | (_, t) :: tags => tyReadsWithin w t || tyReadsWithinTags w tags
termination_by tags => sizeOf tags

end

/-- Whether a position of `ts` reads an earlier one, the first sitting under `𝑘` earlier
positions. -/
def positionsReadEarlier (k : Nat) : List Ty → Bool
  | [] => false
  | t :: ts => tyReadsWithin k t || positionsReadEarlier (k + 1) ts

mutual

/-- Whether `t` holds an open tuple a position of which reads an earlier one. Rust's
`Type::OpenTuple` has no spelling for one, so its coalesce refuses one as `OpenDependentTuple`. -/
def holdsOpenDependentTuple : Ty → Bool
  | .fn _ _ d c => holdsOpenDependentTuple d || holdsOpenDependentTuple c
  | .tuple ts => holdsOpenDependentTupleSeq ts
  | .openTuple ts => positionsReadEarlier 0 ts || holdsOpenDependentTupleSeq ts
  | .record fs => holdsOpenDependentTupleFields fs
  | .variant tags => holdsOpenDependentTupleTags tags
  | .refined b _ => holdsOpenDependentTuple b
  | .base _ | .uintRange _ | .dataSource _ | .txn => false
termination_by t => sizeOf t

def holdsOpenDependentTupleSeq : List Ty → Bool
  | [] => false
  | t :: ts => holdsOpenDependentTuple t || holdsOpenDependentTupleSeq ts
termination_by ts => sizeOf ts

def holdsOpenDependentTupleFields : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => holdsOpenDependentTuple t || holdsOpenDependentTupleFields fs
termination_by fs => sizeOf fs

def holdsOpenDependentTupleTags : List (FieldKey × Ty) → Bool
  | [] => false
  | (_, t) :: tags => holdsOpenDependentTuple t || holdsOpenDependentTupleTags tags
termination_by tags => sizeOf tags

end

/-- The outcome the harness reports, and whether the model agrees with it. -/
inductive CoalesceOutcome where
  | ok (t : Ty)
  | unresolved
  | err (kind : String)

def coalesceAgrees (want : Except CoalesceError (Option Ty)) (got : CoalesceOutcome) : Bool :=
  match want, got with
  | .ok (some t), .ok u => tyEquiv t u
  | .ok (some t), .err kind => kind == "OpenDependentTuple" && holdsOpenDependentTuple t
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
